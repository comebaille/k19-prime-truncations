import PrimePowerRemoval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import NexusCert.LargePowerfulWindow

open Filter
open scoped BigOperators Topology
open NexusFormalisation.Jalon2

namespace NexusCert.Conj19

/-- All integers in the exact residue window, before filtering by primality. -/
def residueWindow (b i j a : ℕ) : Finset ℕ :=
  (Finset.Ico (b^j) (b^(j+1))).filter (fun n => n % b^(i+1) = a)

theorem thetaMass_residueWindow {b i j a : ℕ} (ha : a ∈ units b (i+1)) :
    thetaMass (residueWindow b i j a) =
      ∑ p ∈ primeCell b i j a, Real.log (p : ℝ) := by
  unfold thetaMass
  congr 1
  ext p
  rw [mem_primeCell ha]
  simp [residueWindow, and_assoc, and_left_comm, and_comm]

theorem residueWindow_le {b i j a n : ℕ} (hn : n ∈ residueWindow b i j a) :
    n ≤ b^(j+1) :=
  (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2.le

theorem psi_sub_theta_residueWindow_bounds {b i j a : ℕ} (ha : a ∈ units b (i+1)) :
    let x := b^(j+1)
    let diff := psiMass (residueWindow b i j a) -
      ∑ p ∈ primeCell b i j a, Real.log (p : ℝ)
    0 ≤ diff ∧ diff ≤
      ((x.sqrt + 1 : ℕ) : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log (x : ℝ) := by
  dsimp only
  rw [← thetaMass_residueWindow ha]
  exact ⟨psi_sub_theta_nonneg _, psi_sub_theta_le (fun _n hn => residueWindow_le hn)⟩

/-- rpow form of the exact square-root counting bound. -/
theorem sqrt_natCast_le_rpow_half (n : ℕ) :
    (n.sqrt : ℝ) ≤ (n : ℝ) ^ (1/2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have h : ((n.sqrt : ℕ) : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast n.sqrt_le'
  rw [Real.le_sqrt (by positivity) (by positivity)]
  simpa [pow_two] using h

theorem log_two_natCast_le {n : ℕ} (hn : 0 < n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hp : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 n) hp
  rw [Real.log_pow] at hl
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hl

/-- The window error from prime powers is eventually at most x^(15/16).
The use of a larger exponent here keeps the later analytic transfer uniform. -/
theorem primePower_cost_eventually_le :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, B ≤ (n : ℝ) →
    (((n.sqrt : ℕ) : ℝ) + 1) * ((Nat.log 2 n : ℝ) + 1) * Real.log (n : ℝ)
      ≤ (n : ℝ) ^ (15/16 : ℝ) := by
  have hev : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ (2 : ℝ)‖ ≤ (1 / (2 * (1 / Real.log 2 + 1))) * ‖x ^ (7/16 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 7/16)).bound (by positivity)
  have he := (Filter.eventually_atTop.mp hev)
  obtain ⟨B,hB⟩ := he
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ))
  refine ⟨max 1 (max B L), le_max_left _ _, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := (le_max_left _ _).trans hn
  have hp : (0:ℝ) < n := by linarith
  have hlog : 1 ≤ Real.log (n:ℝ) :=
    hL _ ((le_max_right B L).trans ((le_max_right _ _).trans hn))
  have hsqrt_ge : 1 ≤ (n:ℝ) ^ (1/2:ℝ) :=
    Real.one_le_rpow hn1 (by norm_num)
  let c := (2:ℝ) * (1 / Real.log 2 + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hpow := hB (n:ℝ) ((le_max_left B L).trans ((le_max_right _ _).trans hn))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.rpow_two] at hpow
  have hlog_sq : c * (Real.log (n:ℝ))^2 ≤ (n:ℝ) ^ (7/16:ℝ) := by
    apply (mul_le_mul_iff_right₀ hc).2 at hpow
    rw [← mul_assoc, mul_div_cancel₀ _ hc.ne', one_mul] at hpow
    exact hpow
  have ha : ((n.sqrt : ℕ):ℝ) + 1 ≤ 2 * (n:ℝ) ^ (1/2:ℝ) := by
    linarith [sqrt_natCast_le_rpow_half n]
  have hb : (Nat.log 2 n : ℝ) + 1 ≤ (1 / Real.log 2 + 1) * Real.log (n:ℝ) := by
    have H := log_two_natCast_le (n:=n) (by exact_mod_cast hp)
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    linarith
  calc
    _ ≤ (2 * (n:ℝ) ^ (1/2:ℝ)) * ((1 / Real.log 2 + 1) * Real.log (n:ℝ)) *
      Real.log (n:ℝ) := by gcongr
    _ = (n:ℝ) ^ (1/2:ℝ) * (c * (Real.log (n:ℝ)) ^ 2) := by dsimp [c]; ring
    _ ≤ (n:ℝ) ^ (1/2:ℝ) * (n:ℝ) ^ (7/16:ℝ) :=
      mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

/-- Uniform power gain 19/20−15/16 absorbs any fixed log power, and
one additional logarithm needed for the relative window error. -/
theorem analytic_gap_eventually (K : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, B ≤ x →
      1 ≤ Real.log x ∧ x ^ (15/16 : ℝ) * Real.log x ^ K
        ≤ x ^ (19/20 : ℝ) / Real.log x := by
  let k := K + 1
  have he := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0:ℝ) < 1/80)).bound (by norm_num : (0:ℝ) < 1)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp he
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ))
  refine ⟨max 1 (max B L), le_max_left _ _, ?_⟩
  intro x hx
  have hxp : 0 < x := by linarith [(le_max_left 1 (max B L)).trans hx]
  have hlog : 1 ≤ Real.log x :=
    hL x ((le_max_right B L).trans ((le_max_right _ _).trans hx))
  have h := hB x ((le_max_left B L).trans ((le_max_right _ _).trans hx))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), one_mul, Real.rpow_natCast] at h
  refine ⟨hlog, (le_div_iff₀ (by linarith)).mpr ?_⟩
  calc
    _ = x ^ (15/16:ℝ) * Real.log x ^ k := by rw [show k=K+1 by rfl, pow_succ, mul_assoc]
    _ ≤ x ^ (15/16:ℝ) * x ^ (1/80:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [← Real.rpow_add hxp]; norm_num

theorem q_cast_le_rpow_twentieth {q x : ℕ} (h : q^20 ≤ x) :
    (q:ℝ) ≤ (x:ℝ) ^ (1/20:ℝ) := by
  have h' : (q:ℝ)^20 ≤ (x:ℝ) := by exact_mod_cast h
  calc
    (q:ℝ) = ((q:ℝ)^20) ^ (1/20:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h' (by norm_num)

/-- A quantitative lower bound for the window's main term. -/
theorem progressionWindowMain_lower {b i j a : ℕ} (hb : 2 ≤ b)
    (hs : 20*(i+1) ≤ j+1) (ha : a ∈ units b (i+1)) :
    ((b:ℝ)^(j+1))^(19/20:ℝ) / 2 ≤ progressionWindowMain b i j := by
  let q := b^(i+1)
  let x := (b:ℝ)^(j+1)
  obtain ⟨hq,_,_,_,hpower,_,_⟩ := powerful_window_geometry b i j a hb hs ha
  have hx : 0 < x := by dsimp [x]; positivity
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hqle : (q : ℝ) ≤ x^(1/20:ℝ) := by
    have H := q_cast_le_rpow_twentieth hpower
    simpa [q,x] using H
  have hφle : (q.totient:ℝ) ≤ (q:ℝ) := by exact_mod_cast Nat.totient_le q
  have hhalf : x / 2 ≤ x - (b:ℝ)^j := by
    have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
    dsimp [x]
    rw [pow_succ]
    nlinarith [mul_nonneg (pow_nonneg (by positivity : 0 ≤ (b:ℝ)) j) (sub_nonneg.mpr hb')]
  change x^(19/20:ℝ) / 2 ≤ (x - (b:ℝ)^j) / (q.totient:ℝ)
  apply (le_div_iff₀ hφ).mpr
  calc
    _ ≤ (x^(19/20:ℝ) / 2) * x^(1/20:ℝ) :=
      mul_le_mul_of_nonneg_left (hφle.trans hqle) (by positivity)
    _ = x / 2 := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hx]
      norm_num
    _ ≤ _ := hhalf

/-- Exact-window mixed error for the sum of von Mangoldt. The relative
term pays for the unsmoothing bias and the absolute term has the exponent
expected from shifting the smoothed Perron integral to 15/16.
This input remains an explicit hypothesis, not a result of this module. -/
def LargePowerfulPsiMixedError : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ B K N : ℕ, ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ i j : ℕ,
    N ≤ j+1 → 20*(i+1) ≤ j+1 → B < b^(i+1) → ∀ a ∈ units b (i+1),
      let x : ℝ := (b:ℝ)^(j+1)
      |psiMass (residueWindow b i j a) - progressionWindowMain b i j| ≤
        (D / ((j:ℝ)+1)) * progressionWindowMain b i j +
          C * x ^ (15/16:ℝ) * Real.log x ^ K

theorem largePowerfulWindow_of_psiMixedError (H : LargePowerfulPsiMixedError) :
    LargePowerfulWindowRelative := by
  intro b hb
  obtain ⟨B,K,N,C,D,hC,hD,h⟩ := H b hb
  obtain ⟨T,_,hT⟩ := primePower_cost_eventually_le
  obtain ⟨U,_,hU⟩ := analytic_gap_eventually K
  obtain ⟨V,hV⟩ := exists_nat_ge (max T U)
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hlogb : 0 < Real.log (b:ℝ) := Real.log_pos (by linarith)
  refine ⟨B, D+2*(C+1)/Real.log (b:ℝ), by positivity, max N V, ?_⟩
  intro i j hJ hsep hB a ha
  let X := b^(j+1)
  let x := (b:ℝ)^(j+1)
  have hxX : (X:ℝ) = x := by simp [X,x]
  have hjx : j+1 ≤ X := by
    have H : ∀ k : ℕ, k ≤ b^k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        have h1 : 0 < b^k := by positivity
        have h2 := Nat.mul_le_mul_left (b^k) hb
        omega
    exact H _
  have hxV : (V:ℝ) ≤ x := by
    rw [← hxX]
    exact_mod_cast ((le_max_right N V).trans hJ).trans hjx
  have hxJ : 0 < (j:ℝ)+1 := by positivity
  have hlogx : Real.log x = ((j:ℝ)+1)*Real.log (b:ℝ) := by
    dsimp [x]
    rw [Real.log_pow]
    push_cast
    ring
  have hT' := hT X ((le_max_left T U).trans (hV.trans (by simpa [hxX] using hxV)))
  have hU' := hU x ((le_max_right T U).trans (hV.trans hxV))
  have hpow1 : 1 ≤ Real.log x ^ K := one_le_pow₀ hU'.1
  have hpsi := h i j ((le_max_left N V).trans hJ) hsep hB a ha
  change |psiMass (residueWindow b i j a) - progressionWindowMain b i j| ≤
    (D / ((j:ℝ)+1)) * progressionWindowMain b i j +
      C * x ^ (15/16:ℝ) * Real.log x ^ K at hpsi
  have hdiff := psi_sub_theta_residueWindow_bounds (j:=j) ha
  change 0 ≤ psiMass (residueWindow b i j a) - _ ∧
    psiMass (residueWindow b i j a) - _ ≤
      ((X.sqrt + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * Real.log (X:ℝ) at hdiff
  have hc : |(∑ p ∈ primeCell b i j a, Real.log (p : ℝ)) -
      psiMass (residueWindow b i j a)| ≤ x^(15/16:ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg hdiff.1]
    exact hdiff.2.trans (by simpa [hxX] using hT')
  have hlo : x^(19/20:ℝ) / 2 ≤ progressionWindowMain b i j :=
    progressionWindowMain_lower hb hsep ha
  have hp : x^(19/20:ℝ) ≤ 2*progressionWindowMain b i j := by linarith
  calc
    _ ≤ |(∑ p ∈ primeCell b i j a, Real.log (p : ℝ)) -
        psiMass (residueWindow b i j a)| +
        |psiMass (residueWindow b i j a) - progressionWindowMain b i j| :=
      abs_sub_le _ _ _
    _ ≤ x^(15/16:ℝ) + ((D / ((j:ℝ)+1)) * progressionWindowMain b i j +
        C * x^(15/16:ℝ) * Real.log x ^ K) := add_le_add hc hpsi
    _ = (D / ((j:ℝ)+1)) * progressionWindowMain b i j +
        (x^(15/16:ℝ) + C * x^(15/16:ℝ) * Real.log x ^ K) := by ring
    _ ≤ (D / ((j:ℝ)+1)) * progressionWindowMain b i j +
        (C+1) * (x^(15/16:ℝ) * Real.log x ^ K) := by
      apply add_le_add_right
      have hh : x^(15/16:ℝ) * 1 ≤ x^(15/16:ℝ) * Real.log x ^ K :=
        mul_le_mul_of_nonneg_left hpow1 (Real.rpow_nonneg (by positivity) (15/16:ℝ))
      rw [mul_one] at hh
      nlinarith only [hh]
    _ ≤ (D / ((j:ℝ)+1)) * progressionWindowMain b i j +
        (C+1) * (x^(19/20:ℝ) / Real.log x) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hU'.2 (by positivity)) _
    _ ≤ (D / ((j:ℝ)+1)) * progressionWindowMain b i j +
        (C+1) * ((2*progressionWindowMain b i j) / Real.log x) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hp (by linarith [hU'.1])) (by positivity)) _
    _ = _ := by rw [hlogx]; field_simp

#print axioms thetaMass_residueWindow
#print axioms psi_sub_theta_residueWindow_bounds
#print axioms primePower_cost_eventually_le
#print axioms analytic_gap_eventually
#print axioms progressionWindowMain_lower
#print axioms largePowerfulWindow_of_psiMixedError

end NexusCert.Conj19

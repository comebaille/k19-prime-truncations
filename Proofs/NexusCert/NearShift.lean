import NexusCert.PrimeCells
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/- Décomposition exacte des paires et branchement du crible. -/

namespace NexusCert.Conj19

open scoped BigOperators

/-- Smaller member of a pair of genuine primes at positive additive shift h. -/
def shiftedPrimes (X h : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun r => Nat.Prime r ∧ Nat.Prime (r+h))

/-- The uniform two-linear-form sieve input; not claimed by this file. -/
def ShiftSieveEstimate : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ X h : ℕ, 2 ≤ X → 0 < h →
    ((shiftedPrimes X h).card : ℝ) ≤
      K * (X : ℝ) / (Real.log (2 * (X : ℝ)))^2 * ((h : ℝ) / h.totient)

theorem pair_count_le_shift_sum (b i j : ℕ) (hb : 0 < b) (hij : i < j) :
    (primeSuffixPairs b i j).card ≤
      ∑ t ∈ Finset.Ico 1 (b^(j-i)), (shiftedPrimes (b^(i+1)) (b^(i+1)*t)).card := by
  let X := b^(i+1)
  let Y := b^(j-i)
  have hX : 0 < X := Nat.pow_pos hb
  have hlog : X*Y = b^(j+1) := by dsimp [X,Y]; rw [← Nat.pow_add]; congr 1; omega
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => (⟨p/X,p%X⟩ : Σ _t : ℕ, ℕ)) ?_ ?_
  · intro p hp
    have hu := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
    have hshort := (Finset.mem_filter.mp hp).2
    have hu' := Finset.mem_filter.mp hu.1
    have hhi : p < b^(j+1) := Finset.mem_range.mp hu'.1
    have hlarge := hu.2
    unfold Event at hlarge hshort
    rw [Nat.mod_eq_of_lt hhi] at hlarge
    have hlo : X ≤ p := (Nat.pow_le_pow_right hb (by omega : i+1 ≤ j)).trans hlarge.1
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Ico.mpr ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hX), hshort.2, ?_⟩⟩
    · exact ⟨(Nat.le_div_iff_mul_le hX).mpr (by simpa using hlo),
        (Nat.div_lt_iff_lt_mul hX).mpr (by rwa [Nat.mul_comm Y X, hlog])⟩
    · rw [Nat.mod_add_div]
      exact hlarge.2
  · intro p _ q _ h
    have hdiv : p/X = q/X := congrArg (fun z : Σ _t : ℕ, ℕ => z.1) h
    have hmod : p%X = q%X := congrArg (fun z : Σ _t : ℕ, ℕ => z.2) h
    calc
      p = p%X + X*(p/X) := (Nat.mod_add_div _ _).symm
      _ = q%X + X*(q/X) := by rw [hdiv,hmod]
      _ = q := Nat.mod_add_div _ _

/-- Elementary arithmetic mean bound needed for the sieve singular factor. -/
def ShiftFactorAverage : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ A : ℝ, 0 ≤ A ∧ ∀ i Y : ℕ,
    (∑ t ∈ Finset.Ico 1 Y, ((b^(i+1)*t : ℕ) : ℝ) / (b^(i+1)*t).totient) ≤ A * (Y : ℝ)

theorem near_pairs_of_shift_sieve (hs : ShiftSieveEstimate) (ha : ShiftFactorAverage) :
    NearPairCountEstimate := by
  obtain ⟨K,hK,hs⟩ := hs
  intro b hb
  obtain ⟨A,hA,ha⟩ := ha b hb
  let a : ℝ := (b.totient : ℝ)/b
  have ha0 : 0 < a := by
    have htp : 0 < b.totient := Nat.totient_pos.mpr (by omega)
    dsimp [a]
    positivity
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  let C := K*A/((Real.log (b : ℝ))^2*a)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro i j hij _hn
  let X := b^(i+1)
  let Y := b^(j-i)
  let l := (i : ℝ)+1
  have hX : 2 ≤ X := by
    have h : b ≤ b^(i+1) := by
      nth_rw 1 [← pow_one b]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact hb.trans h
  have hX0 : 0 < X := by omega
  have hq : X*Y = b^(j+1) := by dsimp [X,Y]; rw [← Nat.pow_add]; congr 1; omega
  have hqR : (X : ℝ)*(Y : ℝ) = (b : ℝ)^(j+1) := by exact_mod_cast hq
  have hden : ((units b (j+1)).card : ℝ) = a * ((X : ℝ)*(Y : ℝ)) := by
    have h := units_prob b (j+1) (by omega) (by omega)
    simp only [population, Finset.card_range, Nat.cast_pow] at h
    rw [hqR]
    exact (div_eq_iff (by positivity : (b : ℝ)^(j+1) ≠ 0)).mp h
  have hcast : 0 < l := by dsimp [l]; positivity
  have hlX : Real.log (X : ℝ) = l * Real.log (b : ℝ) := by
    simp [X, l, Real.log_pow]
  have hlogs : (l * Real.log (b : ℝ))^2 ≤ (Real.log (2*(X : ℝ)))^2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [← hlX]
    exact Real.log_le_log (by positivity) (by linarith : (X : ℝ) ≤ 2*(X : ℝ))
  have hterm : K*(X : ℝ)/(Real.log (2*(X : ℝ)))^2 ≤
      K*(X : ℝ)/(l * Real.log (b : ℝ))^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hlogs
  have hprod : ∀ t ∈ Finset.Ico 1 Y, 0 < X*t :=
    fun t ht => Nat.mul_pos hX0 (by have := (Finset.mem_Ico.mp ht).1; omega)
  calc
    ((primeSuffixPairs b i j).card : ℝ)
      ≤ (∑ t ∈ Finset.Ico 1 Y, ((shiftedPrimes X (X*t)).card : ℝ)) := by
        exact_mod_cast pair_count_le_shift_sum b i j (by omega) hij
    _ ≤ ∑ t ∈ Finset.Ico 1 Y, (K*(X : ℝ)/(l*Real.log (b : ℝ))^2) *
          (((X*t : ℕ) : ℝ) / (X*t).totient) := by
        exact Finset.sum_le_sum (fun t ht =>
          (hs X (X*t) hX (hprod t ht)).trans (mul_le_mul_of_nonneg_right hterm (by positivity)))
    _ ≤ (K*(X : ℝ)/(l*Real.log (b : ℝ))^2) * (A*(Y : ℝ)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ha i Y) (by positivity)
    _ = _ := by
        rw [hden]
        change K*(X : ℝ)/(l*Real.log (b : ℝ))^2 * (A*(Y : ℝ)) =
          a*((X : ℝ)*(Y : ℝ)) * (C/l^2)
        dsimp only [C]
        field_simp [ha0.ne', hlogb.ne', hcast.ne']

#print axioms pair_count_le_shift_sum
#print axioms near_pairs_of_shift_sieve

end NexusCert.Conj19

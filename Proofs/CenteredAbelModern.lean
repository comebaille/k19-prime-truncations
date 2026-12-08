import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Nat.Periodic
import Mathlib.MeasureTheory.Function.Floor

/-!
# K19: centered periodic Abel integral for arbitrary Dirichlet characters

On the historical pin only. Center characters by the exact average on
one period. The remainder on the real axis also accounts for the
fractional part, so the subtracted growth is precisely the linear
function of the real argument, not its integer floor.

The Mellin continuation argument adapts the method in the public
modulus-five Abel files at OpenAI/math commit 231fff3d84657fd4e36282e32c099d048bbe6b68
(Apache-2.0; see THIRD-PARTY-NOTICES.md), with arbitrary moduli,
period means and the actual principal regularization.
-/

namespace NexusFormalisation.N01.Jalon5.Growth

open Finset Filter MeasureTheory Asymptotics Complex Set
open scoped BigOperators Topology Classical

noncomputable section

variable {q : ℕ}

/-- The exact mean over the q terms 1,...,q, including the zero residue. -/
def mean (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ Finset.Icc 1 q, χ (n : ZMod q)) / (q : ℂ)

/-- Coefficient with its mean removed. -/
def centeredCoeff (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) - mean χ

def centeredNat (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, centeredCoeff χ n

def centeredSum (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  centeredNat χ ⌊u⌋₊

def remainder (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  centeredSum χ u - mean χ * ((Int.fract u : ℝ) : ℂ)

theorem norm_mean_le_one [NeZero q] (χ : DirichletCharacter ℂ q) : ‖mean χ‖ ≤ 1 := by
  rw [mean, norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr (NeZero.pos q))]
  exact (norm_sum_le _ _).trans (by
    calc
      _ ≤ ∑ _n ∈ Finset.Icc 1 q, (1 : ℝ) := sum_le_sum (fun n _ => χ.norm_le_one _)
      _ = _ := by simp [Nat.card_Icc])

theorem centeredNat_at_period [NeZero q] (χ : DirichletCharacter ℂ q) : centeredNat χ q = 0 := by
  simp only [centeredNat, centeredCoeff, sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mean]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp
  simp

private theorem sum_Icc_one_eq_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) = ∑ n ∈ Finset.range N, f (n + 1) := by
  let e : ℕ ↪ ℕ := ⟨fun n => n + 1, fun a b h => Nat.succ.inj h⟩
  have hs : (Finset.range N).map e = Finset.Icc 1 N := by
    ext n
    rw [Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, hkn⟩
      have hk' := Finset.mem_range.mp hk
      have hkn' : k + 1 = n := hkn
      omega
    · intro hn
      refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
      change n - 1 + 1 = n
      omega
  rw [← hs, Finset.sum_map]
  rfl

theorem centeredCoeff_periodic (χ : DirichletCharacter ℂ q) :
    Function.Periodic (centeredCoeff χ) q := by
  intro n
  simp [centeredCoeff, Nat.cast_add]

/-- Every period contributes exactly zero, also for the principal character. -/
theorem centeredNat_periodic [NeZero q] (χ : DirichletCharacter ℂ q) :
    Function.Periodic (centeredNat χ) q := by
  intro N
  unfold centeredNat
  simp only [sum_Icc_one_eq_range]
  rw [Nat.add_comm N q, sum_range_add]
  have h0 := centeredNat_at_period χ
  rw [centeredNat, sum_Icc_one_eq_range] at h0
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro n hn
  have h : q + n + 1 = n + 1 + q := by omega
  rw [h]
  exact centeredCoeff_periodic χ (n + 1)

theorem centeredNat_remainder [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) :
    centeredNat χ N = centeredNat χ (N % q) :=
  ((centeredNat_periodic χ).map_mod_nat N).symm

theorem norm_centeredCoeff_le_two [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖centeredCoeff χ n‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n : ZMod q), norm_mean_le_one χ])

theorem norm_centeredSum_le [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖centeredSum χ u‖ ≤ 2 * (q : ℝ) := by
  rw [centeredSum, centeredNat_remainder χ ⌊u⌋₊, centeredNat]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 (⌊u⌋₊ % q), ‖centeredCoeff χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 (⌊u⌋₊ % q), (2 : ℝ) :=
      sum_le_sum (fun n _ => norm_centeredCoeff_le_two χ n)
    _ = (⌊u⌋₊ % q : ℕ) * 2 := by simp [Nat.card_Icc]
    _ ≤ _ := by
      have h : ((⌊u⌋₊ % q : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt _ (NeZero.pos q)).le
      linarith

theorem centeredSum_measurable (χ : DirichletCharacter ℂ q) :
    Measurable (centeredSum χ) :=
  (measurable_from_nat (f := centeredNat χ)).comp Nat.measurable_floor

theorem remainder_measurable (χ : DirichletCharacter ℂ q) :
    Measurable (remainder χ) := by
  exact (centeredSum_measurable χ).sub
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fract))

theorem norm_remainder_le [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖remainder χ u‖ ≤ 2 * (q : ℝ) + 1 := by
  have hf : ‖((Int.fract u : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg u)]
    exact (Int.fract_lt_one u).le
  exact (norm_sub_le _ _).trans
    (add_le_add (norm_centeredSum_le χ u) (by
      rw [norm_mul]
      exact (mul_le_mul (norm_mean_le_one χ) hf (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))

/-- The actual summatory character is mean times the real argument plus
a bounded remainder, rather than mean times a rounded argument. -/
theorem summatory_eq_mean_add_remainder (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 ≤ u) :
    (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ (n : ZMod q)) = mean χ * (u : ℂ) + remainder χ u := by
  have hf : (↑⌊u⌋₊ : ℂ) = (u : ℂ) - ((Int.fract u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, natCast_floor_eq_intCast_floor hu, Int.fract]
    ring_nf
  simp only [remainder, centeredSum, centeredNat, centeredCoeff, sum_sub_distrib, sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hf]
  ring

/-- Actual Abel integrand, after separating off the pole. -/
def abelKernel (χ : DirichletCharacter ℂ q) (s : ℂ) (u : ℝ) : ℂ :=
  remainder χ u * (u : ℂ) ^ (-(s + 1))

/-- Holomorphic part after removing the explicitly computed linear mean. -/
def abelIntegral (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  s * ∫ u in Set.Ioi (1 : ℝ), abelKernel χ s u

theorem norm_abelKernel_le [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) {u : ℝ} (hu : 1 < u) :
    ‖abelKernel χ s u‖ ≤ (2 * (q : ℝ) + 1) * u ^ (-(s.re + 1)) := by
  rw [abelKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu),
    Complex.neg_re, Complex.add_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (norm_remainder_le χ u) (Real.rpow_nonneg (by positivity) _)

theorem abelKernel_integrable [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (abelKernel χ s) (Set.Ioi (1 : ℝ)) := by
  have hc : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    intro u hu
    exact (Complex.continuousAt_ofReal_cpow_const _ _
      (Or.inr (zero_lt_one.trans hu).ne')).continuousWithinAt
  have hm : IntegrableOn (fun u : ℝ => (2 * (q : ℝ) + 1) * u ^ (-(s.re + 1)))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).const_mul _
  refine hm.mono' ((remainder_measurable χ).aestronglyMeasurable.mul
    (hc.aestronglyMeasurable measurableSet_Ioi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_abelKernel_le χ s hu

theorem norm_abelIntegral_le [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    ‖abelIntegral χ s‖ ≤ (2 * (q : ℝ) + 1) * ‖s‖ / s.re := by
  have hp : -(s.re + 1) < -1 := by linarith
  have he : ‖∫ u in Set.Ioi (1 : ℝ), abelKernel χ s u‖ ≤ (2 * (q : ℝ) + 1) / s.re := by
    calc
      _ ≤ ∫ u in Set.Ioi (1 : ℝ), (2 * (q : ℝ) + 1) * u ^ (-(s.re + 1)) := by
        apply norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt hp zero_lt_one).const_mul _)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact norm_abelKernel_le χ s hu
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow]
        ring
  rw [abelIntegral, norm_mul]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg s)).trans_eq (by ring)

private theorem norm_sums_le [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q)‖) ≤ N := by
  exact (sum_le_sum (g := fun _ => (1 : ℝ)) (fun n _ => χ.norm_le_one _)).trans_eq
    (by simp [Nat.card_Icc])

theorem LFunction_eq_pole_add_abel [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = mean χ / (s - 1) + mean χ + abelIntegral χ s := by
  have hO : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q)‖) =O[atTop]
      (fun N : ℕ => (N : ℝ) ^ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun N => ?_)
    have hn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q)‖ := sum_nonneg (fun _ _ => norm_nonneg _)
    simpa only [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N),
      one_mul] using norm_sums_le χ N
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    LSeries_eq_mul_integral' _ (by norm_num : (0 : ℝ) ≤ 1) hs hO]
  have hneg : (-s).re < -1 := by simpa only [Complex.neg_re, neg_lt_neg_iff] using hs
  have hp : IntegrableOn (fun u : ℝ => mean χ * (u : ℂ) ^ (-s)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_cpow_of_lt hneg zero_lt_one).const_mul _
  have hne : s - 1 ≠ 0 := by
    intro he
    have hr := congrArg Complex.re (sub_eq_zero.mp he)
    simp at hr
    linarith
  have hsplit :
      (∫ u in Ioi (1 : ℝ), (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ (n : ZMod q)) * (u : ℂ) ^ (-(s + 1))) =
        ∫ u in Ioi (1 : ℝ), mean χ * (u : ℂ) ^ (-s) + abelKernel χ s u := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := zero_lt_one.trans hu
    have hpow : (u : ℂ) * (u : ℂ) ^ (-(s + 1)) = (u : ℂ) ^ (-s) := by
      have hExp : (1 : ℂ) + -(s + 1) = -s := by ring
      calc
        _ = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (-(s + 1)) := by rw [Complex.cpow_one]
        _ = _ := by rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne'), hExp]
    rw [summatory_eq_mean_add_remainder χ hu0.le, add_mul, mul_assoc, hpow, abelKernel]
  rw [hsplit, integral_add hp (abelKernel_integrable χ (zero_lt_one.trans hs)),
    integral_const_mul, integral_Ioi_cpow_of_lt hneg zero_lt_one, Complex.ofReal_one,
    Complex.one_cpow, abelIntegral]
  have hk : -s + 1 ≠ 0 := by rw [show -s + 1 = -(s - 1) by ring]; exact neg_ne_zero.mpr hne
  field_simp [hne, hk]
  ring

theorem centeredSum_add_period [NeZero q] (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 ≤ u) :
    centeredSum χ (u + (q : ℝ)) = centeredSum χ u := by
  simpa only [centeredSum, Nat.floor_add_natCast hu] using (centeredNat_periodic χ) ⌊u⌋₊

theorem remainder_add_period [NeZero q] (χ : DirichletCharacter ℂ q) {u : ℝ} (hu : 0 ≤ u) :
    remainder χ (u + (q : ℝ)) = remainder χ u := by
  simp only [remainder, centeredSum_add_period χ hu, Int.fract_add_natCast]

private theorem period_sum_eq_univ [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Icc 1 q, χ (n : ZMod q)) = ∑ a : ZMod q, χ a := by
  rw [sum_Icc_one_eq_range, ← Fin.sum_univ_eq_sum_range]
  let e : Fin q ≃ ZMod q :=
    ⟨fun i => (i.val : ZMod q), fun r => ⟨r.val, ZMod.val_lt r⟩,
      (fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)), ZMod.natCast_zmod_val⟩
  let e' := e.trans (Equiv.addRight (1 : ZMod q))
  refine Fintype.sum_equiv e' _ _ (fun i => ?_)
  change χ ((i.val + 1 : ℕ) : ZMod q) = χ ((i.val : ZMod q) + 1)
  simp only [Nat.cast_add, Nat.cast_one]

theorem mean_eq_zero_of_ne_one [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    mean χ = 0 := by
  rw [mean, period_sum_eq_univ, χ.sum_eq_zero_of_ne_one hχ, zero_div]

theorem mean_one [NeZero q] :
    mean (1 : DirichletCharacter ℂ q) = (q.totient : ℂ) / (q : ℂ) := by
  rw [mean, period_sum_eq_univ, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]

/-- View the Abel input on all positive reals, extending by zero below 1. -/
def cutoffInput (χ : DirichletCharacter ℂ q) : ℝ → ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (remainder χ)

private theorem norm_cutoffInput_le [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ) :
    ‖cutoffInput χ u‖ ≤ 2 * (q : ℝ) + 1 := by
  by_cases hu : u ∈ Ioi (1 : ℝ)
  · simpa only [cutoffInput, indicator_of_mem hu] using norm_remainder_le χ u
  · rw [cutoffInput, indicator_of_notMem hu, norm_zero]
    positivity

private theorem cutoffInput_locallyIntegrable [NeZero q] (χ : DirichletCharacter ℂ q) :
    LocallyIntegrableOn (cutoffInput χ) (Ioi (0 : ℝ)) := by
  refine (locallyIntegrableOn_const (s := Ioi (0 : ℝ)) (2 * (q : ℝ) + 1)).mono
    (((remainder_measurable χ).indicator measurableSet_Ioi).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun u => by
    simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * (q : ℝ) + 1)]
      using norm_cutoffInput_le χ u

private theorem cutoffInput_bigO_infty [NeZero q] (χ : DirichletCharacter ℂ q) :
    cutoffInput χ =O[atTop] (fun u : ℝ => u ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound (2 * (q : ℝ) + 1) (Eventually.of_forall fun u => ?_)
  simpa only [neg_zero, Real.rpow_zero, norm_one, mul_one] using norm_cutoffInput_le χ u

private theorem cutoffInput_bigO_zero (χ : DirichletCharacter ℂ q) (r : ℝ) :
    cutoffInput χ =O[𝓝[>] (0 : ℝ)] (fun u : ℝ => u ^ (-r)) := by
  refine IsBigO.of_bound 0 ?_
  filter_upwards [(eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with u hu
  have hn : u ∉ Ioi (1 : ℝ) := fun hz => (not_lt_of_ge hu.le) hz
  simp only [cutoffInput, indicator_of_notMem hn, norm_zero, zero_mul, le_refl]

private theorem abelIntegral_eq_mellin (χ : DirichletCharacter ℂ q) (s : ℂ) :
    abelIntegral χ s = s * mellin (cutoffInput χ) (-s) := by
  have heq : (fun u : ℝ => ((u : ℂ) ^ (-s - 1)) • cutoffInput χ u) =
      (Ioi (1 : ℝ)).indicator (abelKernel χ s) := by
    funext u
    by_cases hu : u ∈ Ioi (1 : ℝ)
    · simp only [cutoffInput, indicator_of_mem hu, smul_eq_mul, abelKernel]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · simp only [cutoffInput, indicator_of_notMem hu, smul_zero]
  unfold abelIntegral mellin
  rw [heq, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]

theorem abelIntegral_differentiableAt [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (abelIntegral χ) s := by
  have hm : DifferentiableAt ℂ (mellin (cutoffInput χ)) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow
      (cutoffInput_locallyIntegrable χ) (cutoffInput_bigO_infty χ) (b := -s.re - 1)
    · simpa only [Complex.neg_re] using neg_neg_of_pos hs
    · exact cutoffInput_bigO_zero χ _
    · simp only [Complex.neg_re]
      linarith
  rw [show abelIntegral χ = fun z => z * mellin (cutoffInput χ) (-z) from
    funext (abelIntegral_eq_mellin χ)]
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

/-- Multiply away the pole only for the principal character. At s=1 use
Mathlib's entire extension, not the value of the unrepaired product. -/
def regularizedL [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else DirichletCharacter.LFunction χ

theorem regularizedL_differentiable [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regularizedL χ) := by
  by_cases hχ : χ = 1
  · simpa only [regularizedL, ite_eq_left hχ] using DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · simpa only [regularizedL, ite_eq_right hχ] using DirichletCharacter.differentiable_LFunction hχ

theorem regularizedL_eq_principal [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ = 1) {s : ℂ} (hs : s ≠ 1) :
    regularizedL χ s = (s - 1) * DirichletCharacter.LFunction χ s := by
  rw [regularizedL, ite_eq_left hχ, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar, hχ]

theorem regularizedL_eq_nonprincipal [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (s : ℂ) : regularizedL χ s = DirichletCharacter.LFunction χ s := by
  simp only [regularizedL, ite_eq_right hχ]

/-- Transport a nonvanishing hypothesis for L into a nonvanishing result
for the entire regularization. The missing principal point is supplied
by Mathlib's verified nonzero residue, not by the hypothesis. -/
theorem regularizedL_ne_zero_of_L_ne_zero [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (h : ¬ (χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0) : regularizedL χ s ≠ 0 := by
  by_cases hχ : χ = 1
  · by_cases hs : s = 1
    · simpa only [regularizedL, ite_eq_left hχ, hs] using DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [regularizedL_eq_principal hχ hs]
      exact mul_ne_zero (sub_ne_zero.mpr hs) (h (fun he => hs he.2))
  · rw [regularizedL_eq_nonprincipal hχ]
    exact h (fun he => hχ he.1)

def regularizedModel [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 then mean χ * s + (s - 1) * abelIntegral χ s else abelIntegral χ s

theorem regularizedL_eq_model [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    regularizedL χ s = regularizedModel χ s := by
  let U : Set ℂ := {z | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hF : AnalyticOnNhd ℂ (regularizedL χ) U :=
    (regularizedL_differentiable χ).differentiableOn.analyticOnNhd ho
  have hM : AnalyticOnNhd ℂ (regularizedModel χ) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hA := abelIntegral_differentiableAt χ (s := z) hz
    by_cases hχ : χ = 1
    · rw [show regularizedModel χ = (fun w : ℂ => mean χ * w + (w - 1) * abelIntegral χ w) from
        funext (fun w => by rw [regularizedModel, ite_eq_left hχ])]
      exact ((differentiableAt_id.const_mul _).add
        ((differentiableAt_id.sub_const _).mul hA)).differentiableWithinAt
    · rw [show regularizedModel χ = abelIntegral χ from
        funext (fun w => by rw [regularizedModel, ite_eq_right hχ])]
      exact hA.differentiableWithinAt
  have heq : regularizedL χ =ᶠ[𝓝 (2 : ℂ)] regularizedModel χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hn : z - 1 ≠ 0 := by
      intro he
      have hr := congrArg Complex.re (sub_eq_zero.mp he)
      simp at hr
      linarith
    by_cases hχ : χ = 1
    · rw [regularizedL_eq_principal hχ (sub_ne_zero.mp hn), LFunction_eq_pole_add_abel χ hz,
        regularizedModel, ite_eq_left hχ]
      field_simp
      ring
    · rw [regularizedL_eq_nonprincipal hχ, LFunction_eq_pole_add_abel χ hz,
        regularizedModel, ite_eq_right hχ, mean_eq_zero_of_ne_one χ hχ, zero_div, zero_add, zero_add]
  exact hF.eqOn_of_preconnected_of_eventuallyEq hM hc.isPreconnected
    (show (2 : ℂ) ∈ U by change 0 < (2 : ℂ).re; norm_num) heq hs

/-- Uniform growth in the adjusted entire function on the half-plane
needed for the fixed-width contour shift. -/
theorem norm_regularizedL_le [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    ‖regularizedL χ s‖ ≤ ‖s‖ + (‖s‖ + 1) * ((2 * (q : ℝ) + 1) * ‖s‖ / s.re) := by
  have hb : 0 ≤ (2 * (q : ℝ) + 1) * ‖s‖ / s.re := by positivity
  have hA := norm_abelIntegral_le χ hs
  rw [regularizedL_eq_model χ hs]
  by_cases hχ : χ = 1
  · rw [regularizedModel, ite_eq_left hχ]
    calc
      _ ≤ ‖mean χ * s‖ + ‖(s - 1) * abelIntegral χ s‖ := norm_add_le _ _
      _ ≤ _ := by
        simp only [norm_mul]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (norm_mean_le_one χ))
          (mul_le_mul (by simpa using norm_sub_le s (1 : ℂ)) hA (norm_nonneg _) (by positivity))
  · rw [regularizedModel, ite_eq_right hχ]
    exact hA.trans (by
      calc
        _ ≤ ‖s‖ + ((2 * (q : ℝ) + 1) * ‖s‖ / s.re) := by linarith [norm_nonneg s]
        _ ≤ _ := by
          apply add_le_add (le_refl ‖s‖)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show (1 : ℝ) ≤ ‖s‖ + 1 by linarith [norm_nonneg s]) hb)

theorem norm_regularizedL_le_halfPlane [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (1 / 2 : ℝ) ≤ s.re) : ‖regularizedL χ s‖ ≤ 7 * (q : ℝ) * (1 + ‖s‖)^2 := by
  have hs0 : 0 < s.re := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hB : (2 * (q : ℝ) + 1) * ‖s‖ / s.re ≤ 6 * (q : ℝ) * ‖s‖ := by
    calc
      _ ≤ (2 * (q : ℝ) + 1) * ‖s‖ / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hq) (norm_nonneg s)]
  calc
    _ ≤ ‖s‖ + (‖s‖ + 1) * ((2 * (q : ℝ) + 1) * ‖s‖ / s.re) :=
      norm_regularizedL_le χ hs0
    _ ≤ ‖s‖ + (‖s‖ + 1) * (6 * (q : ℝ) * ‖s‖) :=
      add_le_add (le_refl ‖s‖) (mul_le_mul_of_nonneg_left hB (by positivity))
    _ ≤ _ := by
      have h1q : 0 ≤ (q : ℝ) - 1 := sub_nonneg.mpr hq
      have h0q : 0 ≤ (q : ℝ) := by positivity
      have hn : 0 ≤ ‖s‖ := norm_nonneg s
      nlinarith [mul_nonneg h1q hn, mul_nonneg h0q (sq_nonneg ‖s‖), mul_nonneg h0q hn]

#print axioms centeredNat_periodic
#print axioms norm_centeredSum_le
#print axioms summatory_eq_mean_add_remainder
#print axioms abelKernel_integrable
#print axioms norm_abelIntegral_le
#print axioms LFunction_eq_pole_add_abel
#print axioms mean_one
#print axioms abelIntegral_differentiableAt
#print axioms regularizedL_ne_zero_of_L_ne_zero
#print axioms regularizedL_eq_model
#print axioms norm_regularizedL_le_halfPlane

end

end NexusFormalisation.N01.Jalon5.Growth

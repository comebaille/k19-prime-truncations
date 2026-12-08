import CenteredAbelModern
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Uniform anchoring in the absolutely convergent half-plane

The reciprocal Dirichlet series is obtained from the Möbius inverse,
so the lower bound is uniform before choosing the modulus, character,
or height. Together with CenteredAbel this yields a fixed-radius
normalized disk bound, still without assuming anything about zeros to
the left of Re(s)=1. The Möbius anchor adapts the method in the public
modulus-five center estimate (see THIRD-PARTY-NOTICES.md).
-/

namespace NexusFormalisation.N01.Jalon5.Growth

open Complex

noncomputable section

variable {q : ℕ}

private def inverseCoeff (χ : DirichletCharacter ℂ q) : ℕ → ℂ :=
  (fun n : ℕ => χ (n : ZMod q)) * (fun n => (ArithmeticFunction.moebius n : ℂ))

private theorem norm_inverseCoeff_le (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖inverseCoeff χ n‖ ≤ 1 := by
  have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  simp only [inverseCoeff, Pi.mul_apply, norm_mul]
  exact (mul_le_mul (χ.norm_le_one _) hm (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem norm_inverseSeries_le_two (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re = 2) : ‖LSeries (inverseCoeff χ) s‖ ≤ 2 := by
  have hs1 : 1 < s.re := hs.symm ▸ one_lt_two
  have ha : LSeriesSummable (inverseCoeff χ) s :=
    χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs1)
  have he (n : ℕ) : ‖LSeries.term (inverseCoeff χ) s n‖ ≤ (1 : ℝ) / (n : ℝ)^2 := by
    rw [LSeries.norm_term_eq, hs, Real.rpow_two]
    split_ifs with h
    · simp [h]
    · exact div_le_div_of_nonneg_right (norm_inverseCoeff_le χ n) (sq_nonneg _)
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos,
      mul_nonneg (sub_nonneg.mpr Real.pi_lt_d2.le) Real.pi_nonneg]
  calc
    _ ≤ ∑' n, ‖LSeries.term (inverseCoeff χ) s n‖ := norm_tsum_le_tsum_norm ha.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ)^2 :=
      ha.norm.tsum_le_tsum he hasSum_zeta_two.summable
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ _ := hpi

/-- At Re(s)=2 the modulus of the ordinary L-function is at least 1/2,
simultaneously for all positive moduli, all characters and all heights. -/
theorem norm_LFunction_at_re_two_ge [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re = 2) : (1 / 2 : ℝ) ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := hs.symm ▸ one_lt_two
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs1
  change LSeries (fun n => χ (n : ZMod q)) s * LSeries (inverseCoeff χ) s = 1 at h
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs1] at h
  have hn : ‖DirichletCharacter.LFunction χ s‖ * ‖LSeries (inverseCoeff χ) s‖ = 1 := by
    simpa only [norm_mul, norm_one] using congrArg norm h
  have hn2 := mul_le_mul_of_nonneg_left (norm_inverseSeries_le_two χ hs) (norm_nonneg (DirichletCharacter.LFunction χ s))
  linarith

theorem norm_regularizedL_at_re_two_ge [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : s.re = 2) : (1 / 2 : ℝ) ≤ ‖regularizedL χ s‖ := by
  have hL := norm_LFunction_at_re_two_ge χ hs
  by_cases hχ : χ = 1
  · have hs1 : s ≠ 1 := by
      intro h; rw [h] at hs; norm_num at hs
    have hu : 1 ≤ ‖s - 1‖ := by
      have h := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, Complex.one_re, hs] at h
      norm_num at h
      exact h
    rw [regularizedL_eq_principal hχ hs1, norm_mul]
    exact hL.trans (le_mul_of_one_le_left (norm_nonneg _) hu)
  · simpa only [regularizedL_eq_nonprincipal hχ] using hL

/-- The center 2+it used in the fixed-width logarithm disk. -/
def twoCenter (t : ℝ) : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem twoCenter_re (t : ℝ) : (twoCenter t).re = 2 := by norm_num [twoCenter]

private theorem norm_twoCenter_le (t : ℝ) : ‖twoCenter t‖ ≤ 2 + |t| := by
  unfold twoCenter
  simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_ofNat] using norm_add_le (2 : ℂ) ((t : ℂ) * Complex.I)

/-- Explicit absolute bound on the disk of radius 35/32 around 2+it. -/
theorem norm_regularizedL_le_twoDisk [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : ‖s - twoCenter t‖ ≤ (35 / 32 : ℝ)) :
    ‖regularizedL χ s‖ ≤ 63 * (q : ℝ) * (2 + |t|)^2 := by
  have hr := (Complex.abs_re_le_norm (s - twoCenter t)).trans hs
  rw [Complex.sub_re, twoCenter_re] at hr
  have hsre : (1 / 2 : ℝ) ≤ s.re := by
    linarith [(abs_le.mp hr).1]
  have hnorm : ‖s‖ ≤ (4 : ℝ) + |t| := by
    have hb := (norm_add_le (s - twoCenter t) (twoCenter t)).trans
      (add_le_add hs (norm_twoCenter_le t))
    rw [sub_add_cancel] at hb
    linarith
  have hsq : (1 + ‖s‖)^2 ≤ (3 * (2 + |t|))^2 := by
    have hi : 1 + ‖s‖ ≤ 3 * (2 + |t|) := by linarith [abs_nonneg t]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hi
  refine (norm_regularizedL_le_halfPlane χ hsre).trans ?_
  exact (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 7 * (q : ℝ))).trans_eq (by ring)

/-- Divide by the nonzero central value, not by a q-dependent proxy. -/
def normalizedAtTwo [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  regularizedL χ s / regularizedL χ (twoCenter t)

theorem normalizedAtTwo_center [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    normalizedAtTwo χ t (twoCenter t) = 1 := by
  have hn := norm_regularizedL_at_re_two_ge χ (twoCenter_re t)
  exact div_self (norm_pos_iff.mp (by linarith : 0 < ‖regularizedL χ (twoCenter t)‖))

theorem norm_normalizedAtTwo_le [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : ‖s - twoCenter t‖ ≤ (35 / 32 : ℝ)) :
    ‖normalizedAtTwo χ t s‖ ≤ 126 * (q : ℝ) * (2 + |t|)^2 := by
  have hn := norm_regularizedL_at_re_two_ge χ (twoCenter_re t)
  rw [normalizedAtTwo, norm_div]
  refine (div_le_iff₀ (show 0 < ‖regularizedL χ (twoCenter t)‖ by linarith)).mpr ?_
  calc
    _ ≤ 63 * (q : ℝ) * (2 + |t|)^2 := norm_regularizedL_le_twoDisk χ t hs
    _ = (126 * (q : ℝ) * (2 + |t|)^2) * (1 / 2 : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

#print axioms norm_LFunction_at_re_two_ge
#print axioms norm_regularizedL_at_re_two_ge
#print axioms norm_regularizedL_le_twoDisk
#print axioms normalizedAtTwo_center
#print axioms norm_normalizedAtTwo_le

end

end NexusFormalisation.N01.Jalon5.Growth

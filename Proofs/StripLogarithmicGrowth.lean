import RegularizedStrip
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
Quantitative budget for the K19 contour, after one has an absolute growth
bound and lower bound on the center. This module owns only the loss from
polynomial growth to logarithmic growth; it does not assert those two
numeric inputs for any Dirichlet L-function by itself.
-/
namespace NexusFormalisation.N00.StripLogarithmicGrowth

open Metric Set NexusFormalisation.N00.RegularizedStrip

theorem regular_logDeriv_bound_from_absolute
    {q : ℕ} [NeZero q] (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) {σ t C a : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (hcenter : a ≤ ‖regularized χ (stripPoint 2 t)‖)
    (hg : ∀ z ∈ ball (stripPoint 2 t) (35/32),
      ‖regularized χ z‖ ≤ C*(q:ℝ)*(3+|t|)^2) :
    ‖deriv (regularized χ) (stripPoint σ t) / regularized χ (stripPoint σ t)‖ ≤
      8832*(Real.log (1+C/a) + Real.log (q:ℝ) + 2*Real.log (3+|t|)) := by
  let B : ℝ := (1+C/a)*(q:ℝ)*(3+|t|)^2
  have hqa : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hq : (0:ℝ) < (q:ℝ) := by linarith
  have ht1 : (1:ℝ) ≤ 3+|t| := by linarith [abs_nonneg t]
  have htp : 0 < 3+|t| := by linarith
  have ht2 : (1:ℝ) ≤ (3+|t|)^2 := by nlinarith
  have hfirst : 1 < 1+C/a := by linarith [div_pos hC ha]
  have hfirstp : 0 < 1+C/a := by linarith
  have hB1 : 1 < B := by
    calc
      1 < 1+C/a := hfirst
      _ = (1+C/a)*(1:ℝ)*1 := by rw [mul_one,mul_one]
      _ ≤ B := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqa hfirstp.le) (by norm_num) |>.trans
            (mul_le_mul_of_nonneg_left ht2 (mul_nonneg hfirstp.le hq.le))
  have hBp : 0 < B := by linarith
  have hbudget : C*(q:ℝ)*(3+|t|)^2 < B*a := by
    have H : (1+C/a)*a = a+C := by rw [add_mul, one_mul, div_mul_cancel₀ C ha.ne']
    have HB : B*a = (a+C)*(q:ℝ)*(3+|t|)^2 := by
      rw [← H]
      dsimp [B]
      ring
    rw [HB]
    apply mul_lt_mul_of_pos_right _ (pow_pos htp _)
    apply mul_lt_mul_of_pos_right _ hq
    linarith
  have hrelative (z : ℂ) (hz : z ∈ ball (stripPoint 2 t) (35/32)) :
      ‖regularized χ z‖ < Real.exp (Real.log B) * ‖regularized χ (stripPoint 2 t)‖ := by
    rw [Real.exp_log hBp]
    exact ((hg z hz).trans_lt hbudget).trans_le (mul_le_mul_of_nonneg_left hcenter hBp.le)
  have hc := regular_logDeriv_strip_bound hzero χ (Real.log_pos hB1) hσ₀ hσ₁ hrelative
  have hlog : Real.log B = Real.log (1+C/a) + Real.log (q:ℝ) + 2*Real.log (3+|t|) := by
    dsimp [B]
    rw [Real.log_mul (mul_ne_zero hfirstp.ne' hq.ne') (pow_ne_zero _ htp.ne'),
      Real.log_mul hfirstp.ne' hq.ne', Real.log_pow]
    norm_num
  simpa only [hlog] using hc

#check regular_logDeriv_bound_from_absolute
#print axioms regular_logDeriv_bound_from_absolute

end NexusFormalisation.N00.StripLogarithmicGrowth

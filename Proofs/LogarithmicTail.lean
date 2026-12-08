import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
A quantitative, integrable envelope for the K19 contour tails.
No L-function or contour theorem is assumed here.
-/
namespace NexusFormalisation.N00.LogarithmicTail

open Filter MeasureTheory
open scoped Topology

noncomputable def logEnvelope (B t : ℝ) : ℝ :=
  (B + 2 * Real.log (3 + |t|)) / (1 + t^2)

theorem logEnvelope_nonneg {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    0 ≤ logEnvelope B t := by
  have h : (1:ℝ) ≤ 3+|t| := by linarith [abs_nonneg t]
  unfold logEnvelope
  exact div_nonneg (add_nonneg hB (mul_nonneg (by norm_num) (Real.log_nonneg h))) (by positivity)

theorem logEnvelope_le_rpow {B : ℝ} (hB : 0 ≤ B) (t : ℝ) :
    logEnvelope B t ≤ (2*(B + 2*Real.log 3+4))*(1+|t|)^(-(3/2):ℝ) := by
  let R : ℝ := 1+|t|
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg t]
  have hR : 0 < R := by linarith
  have hroot : 1 ≤ R^(1/2 : ℝ) := Real.one_le_rpow hR1 (by norm_num)
  have hC : 0 ≤ B+2*Real.log 3 := by
    exact add_nonneg hB (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have htpos : (0:ℝ) < 3+|t| := by linarith [abs_nonneg t]
  have hlog : Real.log (3+|t|) ≤ Real.log 3 + Real.log R := by
    rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hR.ne']
    apply Real.log_le_log htpos
    dsimp [R]
    linarith [abs_nonneg t]
  have hpow : Real.log R ≤ 2*R^(1/2:ℝ) := by
    have H := Real.log_le_rpow_div hR.le (by norm_num : (0:ℝ) < 1/2)
    linarith
  have hnum : B+2*Real.log (3+|t|) ≤ (B+2*Real.log 3+4)*R^(1/2:ℝ) := by
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hroot)]
  have hnum0 : 0 ≤ B+2*Real.log (3+|t|) := by
    have h : (1:ℝ) ≤ 3+|t| := by linarith [abs_nonneg t]
    exact add_nonneg hB (mul_nonneg (by norm_num) (Real.log_nonneg h))
  have hsquare : R^2 / 2 ≤ 1+t^2 := by
    dsimp [R]
    nlinarith [sq_abs t, sq_nonneg (|t|-1)]
  have hD : 0 < R^2/2 := by positivity
  have hdiv : R^(1/2:ℝ) / R^2 = R^(-(3/2):ℝ) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_sub hR]
    norm_num
  calc
    logEnvelope B t ≤ (B+2*Real.log (3+|t|))/(R^2/2) :=
      div_le_div_of_nonneg_left hnum0 hD hsquare
    _ ≤ ((B+2*Real.log 3+4)*R^(1/2:ℝ))/(R^2/2) :=
      div_le_div_of_nonneg_right hnum hD.le
    _ = _ := by
      change ((B+2*Real.log 3+4)*R^(1/2:ℝ))/(R^2/2) =
        (2*(B+2*Real.log 3+4))*R^(-(3/2):ℝ)
      rw [← hdiv]
      ring_nf

theorem continuous_logEnvelope (B : ℝ) : Continuous (logEnvelope B) := by
  have hlog : Continuous (fun t : ℝ => Real.log (3+|t|)) := by
    apply (show Continuous (fun t : ℝ => 3 + |t|) from continuous_const.add continuous_abs).log
    intro t
    linarith [abs_nonneg t]
  exact (continuous_const.add (continuous_const.mul hlog)).div
    (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)

theorem integrable_logEnvelope {B : ℝ} (hB : 0 ≤ B) :
    Integrable (logEnvelope B) := by
  have hj : Integrable (fun x : ℝ => (1+‖x‖)^(-(3/2):ℝ)) :=
    integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 3/2)
  have H := hj.const_mul (2*(B+2*Real.log 3+4))
  apply H.mono' (continuous_logEnvelope B).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (logEnvelope_nonneg hB t), Real.norm_eq_abs]
  exact logEnvelope_le_rpow hB t

theorem tendsto_logEnvelope_atTop {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (logEnvelope B) atTop (𝓝 0) := by
  have hr : Tendsto (fun t : ℝ => 1+|t|) atTop atTop := by
    have H : Tendsto (fun t : ℝ => 1+t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    rw [abs_of_nonneg ht]
  have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2)).comp hr
  have hmaj : Tendsto (fun t : ℝ => (2*(B+2*Real.log 3+4))*(1+|t|)^(-(3/2):ℝ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using tendsto_const_nhds.mul hpow
  exact squeeze_zero (logEnvelope_nonneg hB) (logEnvelope_le_rpow hB) hmaj

#check integrable_logEnvelope
#check tendsto_logEnvelope_atTop
#print axioms logEnvelope_le_rpow
#print axioms integrable_logEnvelope
#print axioms tendsto_logEnvelope_atTop

end NexusFormalisation.N00.LogarithmicTail

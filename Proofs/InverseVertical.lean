import RectangleLimits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace NexusFormalisation.Jalon3

open NexusCert.Conj19.K19Perron
noncomputable section

private theorem inv_vertical_ne_zero {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    verticalPoint d t ≠ 0 := by
  intro h
  have H := congrArg Complex.re h
  simpa [verticalPoint_re] using hd (by simpa using H)

theorem inv_vertical_continuous {d : ℝ} (hd : d ≠ 0) :
    Continuous (fun t : ℝ => (verticalPoint d t)⁻¹) := by
  apply Continuous.inv₀
  · unfold verticalPoint
    fun_prop
  · exact inv_vertical_ne_zero hd

theorem inverse_vertical_integral {d : ℝ} (hd : d ≠ 0) (T : ℝ) :
    verticalSegment (fun s => s⁻¹) d T =
      ((2 * Real.arctan (T/d) : ℝ) : ℂ) := by
  unfold verticalSegment
  have hi : IntervalIntegrable (fun t : ℝ => (verticalPoint d t)⁻¹) volume (-T) T :=
    (inv_vertical_continuous hd).intervalIntegrable (-T) T
  have hnorm (t : ℝ) : normSq (verticalPoint d t) = d^2+t^2 := by
    simp [normSq_apply, pow_two]
  have hdn (t : ℝ) : d^2+t^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hd, sq_nonneg t]
  have hre (t : ℝ) : ((verticalPoint d t)⁻¹).re = d/(d^2+t^2) := by
    rw [inv_re,hnorm,verticalPoint_re]
  have him (t : ℝ) : ((verticalPoint d t)⁻¹).im = -t/(d^2+t^2) := by
    rw [inv_im,hnorm,verticalPoint_im]
  apply Complex.ext
  · change reCLM (∫ t in -T..T, (verticalPoint d t)⁻¹) = _
    rw [← reCLM.intervalIntegral_comp_comm hi]
    simp only [reCLM_apply, hre, ofReal_re]
    have hder (t : ℝ) : HasDerivAt (fun x : ℝ => Real.arctan (x/d)) (d/(d^2+t^2)) t := by
      have H := (Real.hasDerivAt_arctan (t/d)).comp t ((hasDerivAt_id t).div_const d)
      change HasDerivAt (fun x : ℝ => Real.arctan (x/d))
        ((1/(1+(t/d)^2))*(1/d)) t at H
      have E : (1/(1+(t/d)^2))*(1/d) = d/(d^2+t^2) := by
        field_simp [hd, hdn t] <;> ring
      rw [E] at H
      exact H
    have hc : Continuous (fun t : ℝ => d/(d^2+t^2)) := by
      apply Continuous.div
      · exact continuous_const
      · fun_prop
      · exact hdn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hc.intervalIntegrable _ _), neg_div, Real.arctan_neg]
    ring
  · change imCLM (∫ t in -T..T, (verticalPoint d t)⁻¹) = _
    rw [← imCLM.intervalIntegral_comp_comm hi]
    simp only [imCLM_apply, him, ofReal_im]
    let f : ℝ → ℝ := fun t => -t/(d^2+t^2)
    have hodd (t : ℝ) : f (-t) = -f t := by simp [f, neg_div, neg_sq]
    have H := intervalIntegral.integral_comp_neg (f:=f) (a:=-T) (b:=T)
    simp only [hodd, neg_neg, intervalIntegral.integral_neg] at H
    change ∫ t in -T..T, f t = 0
    linarith only [H]

theorem inverse_vertical_right_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (verticalSegment (fun s => s⁻¹) d) atTop (𝓝 (Real.pi : ℂ)) := by
  have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    ((tendsto_div_const_atTop_of_pos hd).2 (tendsto_id (x:=atTop)))
  have ht := continuous_ofReal.continuousAt.tendsto.comp (h.const_mul (2:ℝ))
  have hl : (2:ℝ)*(Real.pi/2)=Real.pi := by ring
  rw [hl] at ht
  exact ht.congr (fun T => (inverse_vertical_integral hd.ne' T).symm)

theorem inverse_vertical_left_limit {d : ℝ} (hd : d < 0) :
    Tendsto (verticalSegment (fun s => s⁻¹) d) atTop (𝓝 (-(Real.pi : ℂ))) := by
  have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
    ((tendsto_div_const_atBot_of_neg hd).2 (tendsto_id (x:=atTop)))
  have ht := continuous_ofReal.continuousAt.tendsto.comp (h.const_mul (2:ℝ))
  have hl : (2:ℝ)*(-(Real.pi/2))= -Real.pi := by ring
  rw [hl, Complex.ofReal_neg] at ht
  exact ht.congr (fun T => (inverse_vertical_integral hd.ne T).symm)

#print axioms inverse_vertical_integral
#print axioms inverse_vertical_right_limit
#print axioms inverse_vertical_left_limit
end
end NexusFormalisation.Jalon3

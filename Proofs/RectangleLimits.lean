import PerronTriangleModern
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace NexusFormalisation.Jalon3

open NexusCert.Conj19.K19Perron

noncomputable section

def verticalSegment (F : ℂ → ℂ) (σ T : ℝ) : ℂ :=
  ∫ t : ℝ in -T..T, F (verticalPoint σ t)

def horizontalSegment (F : ℂ → ℂ) (l r t : ℝ) : ℂ :=
  ∫ s : ℝ in l..r, F (verticalPoint s t)

/-- Cauchy-Goursat, with the orientations used by Perron. -/
theorem rectangle_boundary {F : ℂ → ℂ} {l r T : ℝ} (hlr : l ≤ r)
    (hF : DifferentiableOn ℂ F {z : ℂ | l ≤ z.re ∧ z.re ≤ r}) :
    horizontalSegment F l r (-T) - horizontalSegment F l r T +
      I * verticalSegment F r T - I * verticalSegment F l T = 0 := by
  let z := verticalPoint l (-T)
  let w := verticalPoint r T
  have H : DifferentiableOn ℂ F ([[z.re,w.re]] ×ℂ [[z.im,w.im]]) := by
    apply hF.mono
    intro v hv
    have H := (mem_reProdIm.mp hv).1
    simpa [z,w,uIcc_of_le hlr] using H
  simpa [horizontalSegment,verticalSegment,verticalPoint,z,w,smul_eq_mul] using
    integral_boundary_rect_eq_zero_of_differentiableOn F z w H

theorem verticalSegment_tendsto {F : ℂ → ℂ} {σ : ℝ}
    (hF : Integrable (fun t : ℝ => F (verticalPoint σ t))) :
    Tendsto (verticalSegment F σ) atTop (𝓝 (∫ t : ℝ, F (verticalPoint σ t))) := by
  change Tendsto (fun u : ℝ => ∫ t : ℝ in -u..u, F (verticalPoint σ t)) atTop _
  exact
    intervalIntegral_tendsto_integral hF tendsto_neg_atTop_atBot tendsto_id

/-- Uniform vanishing on a horizontal side suffices for its integral to vanish. -/
theorem horizontalSegment_tendsto_zero {F : ℂ → ℂ} {l r : ℝ} (hlr : l ≤ r)
    {height err : ℝ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ T : ℝ in atTop, ∀ s ∈ Icc l r, ‖F (verticalPoint s (height T))‖ ≤ err T) :
    Tendsto (fun T => horizontalSegment F l r (height T)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (by simpa using he.mul_const (r-l))
  filter_upwards [h] with T ht
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s : ℝ => F (verticalPoint s (height T))) (a := l) (b := r)
      (fun s hs => ht s (by
        have hI : s ∈ Ioc l r := by simpa [Set.uIoc_of_le hlr] using hs
        exact Ioc_subset_Icc_self hI))
  simpa [horizontalSegment, abs_of_nonneg (sub_nonneg.mpr hlr), mul_comm] using H

/-- The non-polar rectangle shift, still valid for conditionally
convergent symmetric vertical integrals. -/
theorem rectangle_shift_of_limits {F : ℂ → ℂ} {l r : ℝ} (hlr : l ≤ r)
    (hF : DifferentiableOn ℂ F {z : ℂ | l ≤ z.re ∧ z.re ≤ r})
    {L R : ℂ}
    (hl : Tendsto (verticalSegment F l) atTop (𝓝 L))
    (hr : Tendsto (verticalSegment F r) atTop (𝓝 R))
    (htop : Tendsto (horizontalSegment F l r) atTop (𝓝 0))
    (hbot : Tendsto (fun T => horizontalSegment F l r (-T)) atTop (𝓝 0)) :
    R = L := by
  have lim : Tendsto (fun T : ℝ =>
      horizontalSegment F l r (-T) - horizontalSegment F l r T +
      I * verticalSegment F r T - I * verticalSegment F l T) atTop (𝓝 (I*R-I*L)) := by
    simpa using ((hbot.sub htop).add (hr.const_mul I)).sub (hl.const_mul I)
  have he : (fun T : ℝ => horizontalSegment F l r (-T) - horizontalSegment F l r T +
      I * verticalSegment F r T - I * verticalSegment F l T) =ᶠ[atTop] fun _ => 0 :=
    Filter.Eventually.of_forall fun _ => rectangle_boundary hlr hF
  have H : I*R-I*L=0 := tendsto_nhds_unique lim (tendsto_const_nhds.congr' he.symm)
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp H)

#print axioms rectangle_boundary
#print axioms verticalSegment_tendsto
#print axioms horizontalSegment_tendsto_zero
#print axioms rectangle_shift_of_limits
end
end NexusFormalisation.Jalon3

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# K19: normalized holomorphic logarithm on an open disk

We construct a primitive by integrating along radii of the disk.
For h holomorphic, differentiating this integral in the endpoint
has integrand h(c+t(z−c))+(z−c)t h'(c+t(z−c)); this is the real
t-derivative of t*h(c+t(z−c)). The real FTC then gives h(z).
Apply the result to f'/f, excluding the principal complex log and its slit.
-/

namespace NexusFormalisation.N01.Jalon5.NormalizedLog

open Metric Set Filter MeasureTheory
open scoped Topology Interval

private def segmentPoint (c z : ℂ) (t : ℝ) : ℂ := c + (t : ℂ) * (z-c)

private theorem segment_norm_le (c z : ℂ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    dist (segmentPoint c z t) c ≤ dist z c := by
  rw [dist_eq_norm, dist_eq_norm, segmentPoint, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

private theorem segment_continuous (c z : ℂ) : Continuous (segmentPoint c z) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private def radialIntegrand (h : ℂ → ℂ) (c z : ℂ) (t : ℝ) : ℂ :=
  (z-c) * h (segmentPoint c z t)

private noncomputable def radialSlope (h : ℂ → ℂ) (c z : ℂ) (t : ℝ) : ℂ :=
  h (segmentPoint c z t) + (z-c) * (t : ℂ) * deriv h (segmentPoint c z t)

private theorem radialIntegrand_hasDerivAt {h : ℂ → ℂ} {c z : ℂ} {t : ℝ}
    (hh : DifferentiableAt ℂ h (segmentPoint c z t)) :
    HasDerivAt (fun w : ℂ => radialIntegrand h c w t) (radialSlope h c z t) z := by
  have ha : HasDerivAt (fun w : ℂ => w-c) 1 z := (hasDerivAt_id z).sub_const c
  have hb : HasDerivAt (fun w : ℂ => segmentPoint c w t) (t : ℂ) z := by
    simpa only [segmentPoint, mul_one] using (ha.const_mul (t : ℂ)).const_add c
  have hc := ha.mul (hh.hasDerivAt.comp z hb)
  change HasDerivAt (fun w : ℂ => radialIntegrand h c w t)
    (1 * h (segmentPoint c z t) + (z-c) * (deriv h (segmentPoint c z t) * (t : ℂ))) z at hc
  convert hc using 1
  unfold radialSlope
  ring

private theorem radialSlope_is_realDerivative {h : ℂ → ℂ} {c z : ℂ} {t : ℝ}
    (hh : DifferentiableAt ℂ h (segmentPoint c z t)) :
    HasDerivAt (fun r : ℝ => (r : ℂ) * h (segmentPoint c z r)) (radialSlope h c z t) t := by
  have ha : HasDerivAt (fun w : ℂ => c+w*(z-c)) (z-c) (t : ℂ) := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (t : ℂ)).mul_const (z-c)).const_add c
  have hb := (hasDerivAt_id (t : ℂ)).mul (hh.hasDerivAt.comp (t : ℂ) ha)
  have hc := hb.comp_ofReal
  change HasDerivAt (fun r : ℝ => (r : ℂ) * h (segmentPoint c z r))
    (1 * h (segmentPoint c z t) + (t : ℂ) * (deriv h (segmentPoint c z t) * (z-c))) t at hc
  convert hc using 1
  unfold radialSlope
  ring

/-- The radial integral of a holomorphic function on a disk, with lower
endpoint at its center. Its value outside the disk is irrelevant. -/
noncomputable def radialPrimitive (h : ℂ → ℂ) (c z : ℂ) : ℂ :=
  intervalIntegral (radialIntegrand h c z) 0 1 volume

@[simp] theorem radialPrimitive_center (h : ℂ → ℂ) (c : ℂ) :
    radialPrimitive h c c = 0 := by
  simp [radialPrimitive, intervalIntegral, radialIntegrand]

theorem hasDerivAt_radialPrimitive {h : ℂ → ℂ} {c z : ℂ} {R : ℝ}
    (hh : DifferentiableOn ℂ h (ball c R)) (hz : z ∈ ball c R) :
    HasDerivAt (radialPrimitive h c) (h z) z := by
  let r : ℝ := (dist z c + R)/2
  let ε : ℝ := r - dist z c
  have hzR : dist z c < R := hz
  have hrR : r < R := by dsimp [r]; linarith
  have hε : 0 < ε := by dsimp [ε,r]; linarith
  have hK : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hW {w : ℂ} (hw : w ∈ ball z ε) : dist w c ≤ r := by
    have H := dist_triangle w z c
    have Hw : dist w z < ε := hw
    dsimp [ε] at Hw
    linarith
  have hS {w : ℂ} (hw : w ∈ ball z ε) :
      MapsTo (segmentPoint c w) (uIcc (0:ℝ) 1) (closedBall c r) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact (segment_norm_le c w ht).trans (hW hw)
  have hc₀ : ContinuousOn h (closedBall c r) := hh.continuousOn.mono hK
  have hc₁ : ContinuousOn (deriv h) (closedBall c r) := (hh.deriv isOpen_ball).continuousOn.mono hK
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hc₀
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hc₁
  have hzε : z ∈ ball z ε := mem_ball_self hε
  have hInit {w : ℂ} (hw : w ∈ ball z ε) :
      IntervalIntegrable (radialIntegrand h c w) volume 0 1 :=
    ((continuousOn_const).mul (hc₀.comp (segment_continuous c w).continuousOn (hS hw))).intervalIntegrable
  have hSlope : IntervalIntegrable (radialSlope h c z) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact (hc₀.comp (segment_continuous c z).continuousOn (hS hzε)).add
      ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
        (hc₁.comp (segment_continuous c z).continuousOn (hS hzε)))
  have hbound {w : ℂ} (hw : w ∈ ball z ε) {t : ℝ} (ht' : t ∈ uIoc (0:ℝ) 1) :
      ‖radialSlope h c w t‖ ≤ C₀+r*max C₁ 0 := by
    have ht : t ∈ Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht'
    have hpt := hS hw (uIoc_subset_uIcc ht')
    have hw' : ‖w-c‖ ≤ r := by rw [← dist_eq_norm]; exact hW hw
    calc
      _ ≤ ‖h (segmentPoint c w t)‖ + ‖(w-c)*(t : ℂ)*deriv h (segmentPoint c w t)‖ :=
        norm_add_le _ _
      _ ≤ C₀ + r*max C₁ 0 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hwt : ‖w-c‖*t ≤ r :=
          (mul_le_of_le_one_right (norm_nonneg _) ht.2).trans hw'
        exact add_le_add (hC₀ _ hpt)
          (mul_le_mul hwt ((hC₁ _ hpt).trans (le_max_left _ _)) (norm_nonneg _) ((norm_nonneg (w-c)).trans hw'))
  have hMeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (radialIntegrand h c w)
      (volume.restrict (uIoc (0:ℝ) 1)) := by
    filter_upwards [isOpen_ball.mem_nhds hzε] with w hw
    exact (intervalIntegrable_iff.mp (hInit hw)).aestronglyMeasurable
  have hdiff := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := radialIntegrand h c) (F' := radialSlope h c)
    (bound := fun _ => C₀+r*max C₁ 0)
    (Metric.ball_mem_nhds z hε) hMeas (hInit hzε) (intervalIntegrable_iff.mp hSlope).aestronglyMeasurable
    (Eventually.of_forall fun _ ht _ hw => hbound hw ht)
    (intervalIntegrable_const)
    (Eventually.of_forall fun t ht w hw =>
      radialIntegrand_hasDerivAt (hh.differentiableAt (isOpen_ball.mem_nhds (hK (hS hw (uIoc_subset_uIcc ht))))))).2
  have hFTC : intervalIntegral (radialSlope h c z) 0 1 volume = h z := by
    have hh' : ∀ t ∈ uIcc (0:ℝ) 1,
        HasDerivAt (fun w : ℝ => (w : ℂ) * h (segmentPoint c z w)) (radialSlope h c z t) t :=
      fun t ht => radialSlope_is_realDerivative (hh.differentiableAt (isOpen_ball.mem_nhds (hK (hS hzε ht))))
    simpa [segmentPoint] using intervalIntegral.integral_eq_sub_of_hasDerivAt hh' hSlope
  rw [hFTC] at hdiff
  change HasDerivAt (radialPrimitive h c) (h z) z at hdiff
  exact hdiff

/-- A nonvanishing holomorphic function on a disk admits a holomorphic
logarithm normalized by u(c)=0 and exp(u)=f/f(c) on the disk. -/
theorem exists_normalized_holomorphic_log {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball c R))
    (hne : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (ball c R) ∧ u c = 0 ∧
      ∀ z ∈ ball c R, Complex.exp (u z) = f z / f c := by
  let h (z : ℂ) := deriv f z / f z
  let u := radialPrimitive h c
  have hh : DifferentiableOn ℂ h (ball c R) := (hf.deriv isOpen_ball).div hf hne
  have hdu {z : ℂ} (hz : z ∈ ball c R) : HasDerivAt u (h z) z :=
    hasDerivAt_radialPrimitive hh hz
  have huc : u c = 0 := radialPrimitive_center h c
  let v (z : ℂ) := f z * Complex.exp (-u z)
  have hdv {z : ℂ} (hz : z ∈ ball c R) : HasDerivAt v 0 z := by
    have H := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      ((Complex.hasDerivAt_exp (-u z)).comp z (hdu hz).neg)
    change HasDerivAt v
      (deriv f z * Complex.exp (-u z) + f z * (Complex.exp (-u z) * (-(h z)))) z at H
    convert H using 1
    dsimp [h]
    field_simp [hne z hz]
    ring
  refine ⟨u, fun z hz => (hdu hz).differentiableAt.differentiableWithinAt, huc, ?_⟩
  intro z hz
  have hcc : c ∈ ball c R := mem_ball_self hR
  have hcne : f c ≠ 0 := hne c hcc
  have hv := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (fun z hz => (hdv hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hdv hz).deriv) hz hcc
  change f z * Complex.exp (-u z) = f c * Complex.exp (-u c) at hv
  rw [huc, neg_zero, Complex.exp_zero, mul_one, Complex.exp_neg, ← div_eq_mul_inv] at hv
  apply (eq_div_iff hcne).2
  rw [mul_comm]
  exact ((div_eq_iff (Complex.exp_ne_zero _)).1 hv).symm

#check exists_normalized_holomorphic_log
#print axioms radialPrimitive_center
#print axioms hasDerivAt_radialPrimitive
#print axioms exists_normalized_holomorphic_log

end NexusFormalisation.N01.Jalon5.NormalizedLog

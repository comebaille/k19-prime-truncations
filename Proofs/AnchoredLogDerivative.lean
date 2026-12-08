import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# K19: the anchored disk estimate needed after a fixed zero-free strip

A fixed zero-free region does not on its own provide a uniform bound on
`L'/L`. This module proves the complex-analysis step from a normalized
holomorphic logarithm and a size ratio bound. The numerical radii are
chosen for the disk centered at `2 + it` with radius 35/32, still within
`Re(s) > 7/8`; the inner radius 17/16 reaches `Re(s) = 15/16`.
The actual Dirichlet L-function and the existence of its logarithm on
the selected disk are not axioms, nor conclusions, of these lemmas.
-/

namespace NexusFormalisation.N00.AnchoredLogDerivative

open Complex Metric Set Filter
open scoped Topology

private theorem cayley_den_ne_zero {A : ℝ} (hA : 0 < A) {z : ℂ} (hz : z.re < A) :
    ((2*A : ℝ) : ℂ) - z ≠ 0 := by
  intro hc
  have hr := congrArg Complex.re (sub_eq_zero.mp hc)
  simp only [Complex.ofReal_re] at hr
  linarith

private theorem norm_cayley_lt_one {A : ℝ} (hA : 0 < A) {z : ℂ} (hz : z.re < A) :
    ‖z / (((2*A : ℝ) : ℂ) - z)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (cayley_den_ne_zero hA hz))]
  have hh : ‖z‖^2 < ‖((2*A : ℝ) : ℂ) - z‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_sub]
    nlinarith [mul_pos hA (sub_pos.mpr hz)]
  by_contra! h
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg
    (norm_nonneg z) (norm_nonneg (((2*A : ℝ) : ℂ) - z)))]

private theorem norm_of_small_cayley {A : ℝ} (hA : 0 < A) {z : ℂ}
    (hz : z.re < A) (hq : ‖z / (((2*A : ℝ) : ℂ) - z)‖ ≤ 69/70) :
    ‖z‖ ≤ 138*A := by
  let d : ℂ := ((2*A : ℝ) : ℂ) - z
  have hd : d ≠ 0 := cayley_den_ne_zero hA hz
  have hd_bound : ‖d‖ ≤ 2*A+‖z‖ := by
    dsimp [d]
    exact (norm_sub_le _ _).trans_eq (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
  have h : ‖z‖ ≤ (69/70 : ℝ)*(2*A+‖z‖) := by
    calc
      ‖z‖ = ‖(z/d)*d‖ := by rw [div_mul_cancel₀ _ hd]
      _ = ‖z/d‖*‖d‖ := norm_mul _ _
      _ ≤ (69/70 : ℝ)*(2*A+‖z‖) :=
        mul_le_mul hq hd_bound (norm_nonneg _) (by norm_num)
  linarith

/-- Borel–Carathéodory at fixed radii, followed by Cauchy's derivative estimate.
The constant is not optimized; it is absolute, independent of the disk's center. -/
theorem norm_deriv_le_of_anchored_real_bound {f : ℂ → ℂ} {c s : ℂ} {A : ℝ}
    (hA : 0 < A) (hf : DifferentiableOn ℂ f (ball c (35/32))) (hfc : f c = 0)
    (hRe : ∀ z ∈ ball c (35/32), (f z).re < A) (hs : dist s c ≤ 17/16) :
    ‖deriv f s‖ ≤ 8832*A := by
  let Q : ℂ → ℂ := fun z => f z / (((2*A : ℝ) : ℂ) - f z)
  have hQ : DifferentiableOn ℂ Q (ball c (35/32)) :=
    hf.div ((differentiableOn_const _).sub hf) (fun z hz => cayley_den_ne_zero hA (hRe z hz))
  have hQc : Q c = 0 := by simp [Q,hfc]
  have hmap : MapsTo Q (ball c (35/32)) (closedBall (Q c) 1) := by
    intro z hz
    rw [hQc, mem_closedBall, dist_zero_right]
    exact (norm_cayley_lt_one hA (hRe z hz)).le
  have hsmall : closedBall s (1/64) ⊆ ball c (35/32) := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball]
    have := dist_triangle z s c
    linarith
  have hdcont : DiffContOnCl ℂ f (ball s (1/64)) :=
    hf.diffContOnCl_ball hsmall
  have hbound : ∀ z ∈ sphere s (1/64), ‖f z‖ ≤ 138*A := by
    intro z hz
    have hz' : z ∈ closedBall s (1/64) := sphere_subset_closedBall hz
    have hzb : z ∈ ball c (35/32) := hsmall hz'
    have hq := Complex.dist_le_div_mul_dist_of_mapsTo_ball hQ hmap hzb
    rw [hQc, dist_zero_right] at hq
    have hzdist : dist z c ≤ 69/64 := by
      rw [mem_closedBall] at hz'
      have := dist_triangle z s c
      linarith
    have hq' : ‖Q z‖ ≤ 69/70 := by
      apply hq.trans
      norm_num
      linarith
    exact norm_of_small_cayley hA (hRe z hzb) hq'
  have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ) < 1/64) hdcont hbound
  linarith

/-- A logarithmic derivative bound from a normalized holomorphic branch of the
logarithm and an upper bound relative to the value at the center. -/
theorem norm_logDeriv_le_of_anchored_growth {f u : ℂ → ℂ} {c s : ℂ} {A : ℝ}
    (hA : 0 < A) (hfc : f c ≠ 0)
    (hu : DifferentiableOn ℂ u (ball c (35/32))) (huc : u c = 0)
    (hexp : ∀ z ∈ ball c (35/32), Complex.exp (u z) = f z / f c)
    (hg : ∀ z ∈ ball c (35/32), ‖f z‖ < Real.exp A * ‖f c‖)
    (hs : dist s c ≤ 17/16) :
    ‖deriv f s / f s‖ ≤ 8832*A := by
  have hRe (z : ℂ) (hz : z ∈ ball c (35/32)) : (u z).re < A := by
    apply Real.exp_lt_exp.mp
    rw [← Complex.norm_exp, hexp z hz, norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hfc)).mpr (hg z hz)
  have hU := norm_deriv_le_of_anchored_real_bound hA hu huc hRe hs
  have hsb : s ∈ ball c (35/32) := by rw [mem_ball]; linarith
  have hIdent : (fun z => Complex.exp (u z) * f c) =ᶠ[𝓝 s] f := by
    filter_upwards [isOpen_ball.mem_nhds hsb] with z hz
    rw [hexp z hz, div_mul_cancel₀ _ hfc]
  have hd := (((Complex.hasDerivAt_exp (u s)).comp s
    (hu.differentiableAt (isOpen_ball.mem_nhds hsb)).hasDerivAt).mul_const (f c))
  have hd' : deriv f s = (Complex.exp (u s) * deriv u s) * f c :=
    (hd.congr_of_eventuallyEq hIdent.symm).deriv
  have hfs : f s ≠ 0 := by
    rw [← hIdent.eq_of_nhds]
    exact mul_ne_zero (Complex.exp_ne_zero _) hfc
  have hquot : deriv f s / f s = deriv u s := by
    rw [hd', ← hIdent.eq_of_nhds]
    field_simp [Complex.exp_ne_zero _,hfc]
  simpa only [hquot] using hU

#check norm_logDeriv_le_of_anchored_growth
#print axioms norm_deriv_le_of_anchored_real_bound
#print axioms norm_logDeriv_le_of_anchored_growth

end NexusFormalisation.N00.AnchoredLogDerivative

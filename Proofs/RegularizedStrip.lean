import NormalizedLogModern
import AnchoredLogDerivative
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# K19: eliminating the logarithm branch premise at the Dirichlet interface

This joins the radial primitive and the verified disk estimate. The statement
about Dirichlet L-functions makes the external zero-free input and the
relative growth input explicit. No hypothesis is declared as a global axiom,
and the rectangle integral/limits are not part of this module.
-/

namespace NexusFormalisation.N00.RegularizedStrip

open Metric Set
open NexusFormalisation.N01.Jalon5.NormalizedLog
open NexusFormalisation.N00.AnchoredLogDerivative
open scoped Topology

theorem norm_logDeriv_le_of_nonzero_anchored_growth {f : ℂ → ℂ} {c s : ℂ} {A : ℝ}
    (hA : 0 < A) (hf : DifferentiableOn ℂ f (ball c (35/32)))
    (hne : ∀ z ∈ ball c (35/32), f z ≠ 0)
    (hg : ∀ z ∈ ball c (35/32), ‖f z‖ < Real.exp A * ‖f c‖)
    (hs : dist s c ≤ 17/16) :
    ‖deriv f s / f s‖ ≤ 8832*A := by
  obtain ⟨u,hu,huc,hexp⟩ := exists_normalized_holomorphic_log (by norm_num) hf hne
  exact norm_logDeriv_le_of_anchored_growth hA
    (hne c (mem_ball_self (by norm_num))) hu huc hexp hg hs

/-- Type of the external zero-free result on the legacy Dirichlet
L-function. The exception excludes exactly the principal pole. -/
def ZeroFreeSevenEighths : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (7/8 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0

variable {q : ℕ} [NeZero q]

/-- At the principal pole this uses the actual nonzero residue already
defined by Mathlib, not the value of the unregularized L-function. -/
noncomputable def regularized (χ : DirichletCharacter ℂ q) : ℂ → ℂ := by
  classical
  exact if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q else
    DirichletCharacter.LFunction χ

theorem regularized_differentiable (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regularized χ) := by
  classical
  by_cases hχ : χ = 1
  · simpa only [regularized, ite_eq_left hχ] using
      DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  · simpa only [regularized, ite_eq_right hχ] using DirichletCharacter.differentiable_LFunction hχ

open Classical in
theorem regularized_apply_of_ne_one (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    regularized χ s = (if χ = 1 then s-1 else 1) * DirichletCharacter.LFunction χ s := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    simp [regularized, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  · simp [regularized,hχ]

theorem regularized_ne_zero_of_re (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : (7/8 : ℝ) < s.re) :
    regularized χ s ≠ 0 := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    by_cases hs1 : s = 1
    · subst s
      simpa [regularized] using
        DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [regularized_apply_of_ne_one _ hs1]
      simpa using mul_ne_zero (sub_ne_zero.mpr hs1) (hzero _ hs (fun h => hs1 h.2))
  · simpa only [regularized, ite_eq_right hχ] using hzero χ hs (fun h => hχ h.1)

/-- The regular part of the logarithmic derivative is holomorphic
through the principal pole under the zero-free premise. -/
theorem regular_logDeriv_differentiableOn (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (fun s => -deriv (regularized χ) s / regularized χ s)
      {s | (7/8 : ℝ) < s.re} := by
  have hh : IsOpen {s : ℂ | (7/8 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hf := (regularized_differentiable χ).differentiableOn (s := {s | (7/8 : ℝ) < s.re})
  exact (hf.deriv hh).neg.div hf (fun _ hs => regularized_ne_zero_of_re hzero χ hs)

def stripPoint (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ)*Complex.I

private theorem re_of_mem_anchored_disk {t : ℝ} {s : ℂ}
    (hs : s ∈ ball (stripPoint 2 t) (35/32)) : (7/8 : ℝ) < s.re := by
  have hd : ‖s - stripPoint 2 t‖ < (35/32 : ℝ) := by rw [← dist_eq_norm]; exact hs
  have hre : (s - stripPoint 2 t).re = s.re - 2 := by simp [stripPoint,Complex.mul_re]
  have h := Complex.abs_re_le_norm (s - stripPoint 2 t)
  rw [hre] at h
  linarith [neg_abs_le (s.re - 2)]

private theorem stripPoint_dist_le {σ t : ℝ} (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2) :
    dist (stripPoint σ t) (stripPoint 2 t) ≤ 17/16 := by
  rw [dist_eq_norm]
  have H : stripPoint σ t - stripPoint 2 t = ((σ-2 : ℝ) : ℂ) := by
    simp only [stripPoint, Complex.ofReal_sub, Complex.ofReal_ofNat]
    ring
  rw [H, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos_of_le hσ₁)]
  linarith

/-- Under true relative growth and the matching external zero-free input
no holomorphic logarithm branch is needed as a premise. -/
theorem regular_logDeriv_strip_bound (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) {σ t A : ℝ} (hA : 0 < A)
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (hg : ∀ z ∈ ball (stripPoint 2 t) (35/32),
      ‖regularized χ z‖ < Real.exp A * ‖regularized χ (stripPoint 2 t)‖) :
    ‖deriv (regularized χ) (stripPoint σ t) / regularized χ (stripPoint σ t)‖ ≤ 8832*A :=
  norm_logDeriv_le_of_nonzero_anchored_growth hA (regularized_differentiable χ).differentiableOn
    (fun _ hz => regularized_ne_zero_of_re hzero χ (re_of_mem_anchored_disk hz)) hg
    (stripPoint_dist_le hσ₀ hσ₁)

open Classical in
/-- The polar summand used in the contour shift is exactly +1/(s−1),
not multiplied by the residue of L at that point. -/
theorem neg_logDeriv_polar_decomposition
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1)
    (hLs : DirichletCharacter.LFunction χ s ≠ 0) :
    -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s =
      -deriv (regularized χ) s / regularized χ s +
        (if χ = 1 then 1/(s-1) else 0) := by
  by_cases hχ : χ = 1
  · subst χ
    have H := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs
    have HD : deriv (regularized (1 : DirichletCharacter ℂ q)) s =
        (s-1) * deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s := by
      simpa [regularized] using H
    rw [HD, regularized_apply_of_ne_one _ hs]
    simp only [ite_true]
    field_simp [hLs, sub_ne_zero.mpr hs]
    ring
  · simp [regularized,hχ]

#check regular_logDeriv_strip_bound
#check neg_logDeriv_polar_decomposition
#print axioms norm_logDeriv_le_of_nonzero_anchored_growth
#print axioms regularized_differentiable
#print axioms regularized_ne_zero_of_re
#print axioms regular_logDeriv_differentiableOn
#print axioms regular_logDeriv_strip_bound
#print axioms neg_logDeriv_polar_decomposition

end NexusFormalisation.N00.RegularizedStrip

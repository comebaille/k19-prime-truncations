import ElevenStrip
import PerronKernelStrip
open Complex Filter MeasureTheory Set
open scoped Topology
namespace NexusFormalisation.N01.Jalon4
open NexusFormalisation.Jalon3
open NexusCert.Conj19.K19Perron
open NexusFormalisation.N00.RegularizedStrip
open NexusFormalisation.N00.StripPerronIntegration
open NexusFormalisation.N00.LogarithmicTail
noncomputable section

open Classical in
/-- Perron's contour is now shifted for the actual Dirichlet L-function.
The only analytic input is the explicitly scoped zero-free strip. -/
theorem perron_shift_from_zeroFreeElevenTwelfths {q : ℕ} [NeZero q] (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 ≤ x) :
    smoothedMangoldt χ x =
      verticalIntegral (perronIntegrand χ x) (15/16) +
        (if χ=1 then ((x^2/2 : ℝ):ℂ) else 0) := by
  classical
  have hx0 : 0 < x := by linarith
  let F := perronIntegrand χ x
  let h := fun s => (-deriv (regularized χ) s / regularized χ s) * ((x:ℂ)*kernel x s)
  let g := fun s => if χ = 1 then (x:ℂ)*kernel x s else 0
  have hk : DifferentiableOn ℂ (fun s : ℂ => (x:ℂ)*kernel x s)
      {s : ℂ | (15/16:ℝ) ≤ s.re ∧ s.re ≤ 2} :=
    (differentiableOn_const (c:=(x:ℂ))).fun_mul (kernel_differentiableOn_strip hx0)
  have hh : DifferentiableOn ℂ h {s : ℂ | (15/16:ℝ) ≤ s.re ∧ s.re ≤ 2} := by
    apply DifferentiableOn.mul _ hk
    apply (regular_logDeriv_differentiableOn_eleven hzero χ).mono
    intro s hs
    change (15/16:ℝ) ≤ s.re ∧ s.re ≤ 2 at hs
    change (11/12:ℝ) < s.re
    linarith [hs.1]
  have hg : DifferentiableOn ℂ g {s : ℂ | (15/16:ℝ) ≤ s.re ∧ s.re ≤ 2} := by
    by_cases hχ : χ=1
    · simpa only [g,ite_eq_left hχ] using hk
    · simpa only [g,ite_eq_right hχ] using differentiableOn_const (c:=(0:ℂ))
  have hF (s : ℂ) (hs : (15/16:ℝ) ≤ s.re) (_ : s.re ≤ 2) (hs1 : s ≠ (1:ℂ)) :
      F s = h s + g s * simplePole 1 s := by
    have hre : (11/12:ℝ) < s.re := by linarith
    have hLs := hzero χ hre (fun hh => hs1 hh.2)
    dsimp only [F,h,g,perronIntegrand,negLogDerivative,simplePole]
    rw [neg_logDeriv_polar_decomposition χ hs1 hLs]
    by_cases hχ : χ=1
    · simp [hχ, one_div, mul_add, mul_comm, mul_left_comm, mul_assoc]
    · simp [hχ]
  have hL : Integrable (fun t : ℝ => F (verticalPoint (15/16) t)) :=
    perron_left_integrable_eleven hzero χ hx0
  have hR : Integrable (fun t : ℝ => F (verticalPoint 2 t)) := by
    exact perron_right_integrable χ hx0 (by norm_num)
  let err := fun t => (4*35072*x*x^2)*logEnvelope (contourBudget_eleven q) t
  have he : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (tendsto_logEnvelope_atTop (contourBudget_eleven_nonneg q)).const_mul (4*35072*x*x^2)
  have hdecay : ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc (15/16:ℝ) 2,
      ‖F (verticalPoint u T)‖ ≤ err T ∧ ‖F (verticalPoint u (-T))‖ ≤ err T := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    intro u hu
    have hTabs : 1 ≤ |T| := hT.trans (le_abs_self _)
    refine ⟨perron_horizontal_bound_eleven hzero χ hx hu.1 hu.2 hTabs, ?_⟩
    have H := perron_horizontal_bound_eleven hzero χ hx hu.1 hu.2 (t:=-T) (by simpa using hTabs)
    simpa [F,err,logEnvelope,abs_neg,neg_sq] using H
  have hshift := rectangle_shift_with_simple_pole
    (F:=F) (h:=h) (g:=g) (l:=15/16) (c:=1) (r:=2)
    (by norm_num) (by norm_num) hh hg (by simpa using hF) hL hR he hdecay
  have hg1 : g (1:ℂ) = (if χ=1 then ((x^2/2 : ℝ):ℂ) else 0) := by
    by_cases hχ : χ=1
    · norm_num [g,hχ,kernel,cpow_one,div_eq_mul_inv,pow_two,mul_comm,mul_left_comm,mul_assoc]
    · simp [g,hχ]
  have hshift' : verticalIntegral F 2 = verticalIntegral F (15/16) + g (1:ℂ) := by simpa using hshift
  change smoothedMangoldt χ x = verticalIntegral F (15/16) + _
  rw [← hg1,← hshift']
  exact smoothedMangoldt_eq_perron χ hx0 (by norm_num : (1:ℝ)<2)


#print axioms perron_shift_from_zeroFreeElevenTwelfths
end
end NexusFormalisation.N01.Jalon4

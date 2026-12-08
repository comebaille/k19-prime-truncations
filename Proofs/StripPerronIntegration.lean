import StripLogarithmicGrowth
import LogarithmicTail
import CenterAnchorModern
import PerronTriangleModern

/-!
K19: prove the vertical integrability and horizontal majorant for the
actual Perron kernel and actual Dirichlet L-functions. The single external
analytic input to these statements is the explicitly scoped zero-free strip.
The residue theorem and the rectangle displacement are separate.
-/
namespace NexusFormalisation.N00.StripPerronIntegration

open Complex Filter MeasureTheory Metric Set
open NexusFormalisation.N00.RegularizedStrip
open NexusFormalisation.N00.StripLogarithmicGrowth
open NexusFormalisation.N00.LogarithmicTail
open NexusFormalisation.N01.Jalon5.Growth
open NexusCert.Conj19.K19Perron

open scoped Topology

variable {q : ℕ} [NeZero q]

theorem regularized_eq_regularizedL (χ : DirichletCharacter ℂ q) :
    regularized χ = regularizedL χ := by
  classical
  by_cases hχ : χ = 1 <;> simp [regularized,regularizedL,hχ]

private theorem stripPoint_eq_verticalPoint (σ t : ℝ) :
    stripPoint σ t = verticalPoint σ t := rfl
private theorem stripPoint_re (σ t : ℝ) : (stripPoint σ t).re = σ :=
  verticalPoint_re σ t
private theorem stripPoint_im (σ t : ℝ) : (stripPoint σ t).im = t :=
  verticalPoint_im σ t

/-- The Abel growth and Möbius anchor remove both quantitative
input premises of the generic logarithmic derivative estimate. -/
theorem regular_logDeriv_uniform_bound (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) {σ t : ℝ}
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2) :
    ‖deriv (regularized χ) (stripPoint σ t) / regularized χ (stripPoint σ t)‖ ≤
      8832*(Real.log 127 + Real.log (q : ℝ) + 2*Real.log (3+|t|)) := by
  have hc : (1/2 : ℝ) ≤ ‖regularized χ (stripPoint 2 t)‖ := by
    rw [regularized_eq_regularizedL]
    exact norm_regularizedL_at_re_two_ge χ (stripPoint_re 2 t)
  have hg (z : ℂ) (hz : z ∈ ball (stripPoint 2 t) (35/32)) :
      ‖regularized χ z‖ ≤ 63 * (q:ℝ) * (3+|t|)^2 := by
    have hz' : ‖z-twoCenter t‖ ≤ (35/32:ℝ) := le_of_lt (by
      change ‖z-stripPoint 2 t‖ < (35/32:ℝ)
      rw [← dist_eq_norm]
      exact hz)
    rw [regularized_eq_regularizedL]
    have hsq : (2+|t|)^2 ≤ (3+|t|)^2 := by nlinarith [abs_nonneg t]
    exact (norm_regularizedL_le_twoDisk χ t hz').trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))
  have H := regular_logDeriv_bound_from_absolute hzero χ
    (by norm_num : (0:ℝ) < 63) (by norm_num : (0:ℝ) < 1/2) hσ₀ hσ₁ hc hg
  norm_num at H ⊢
  exact H

noncomputable def contourBudget (q : ℕ) : ℝ :=
  Real.log 127 + Real.log (q:ℝ) + 16/8832

theorem contourBudget_nonneg (q : ℕ) [NeZero q] : 0 ≤ contourBudget q := by
  have hq : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  exact add_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg hq)) (by norm_num)

/-- The unregularized derivative. Outside the 1/16 disk about the
principal singularity, the polar summand adds at most 16. -/
noncomputable def negLogDerivative (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

theorem negLogDerivative_bound (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) {σ t : ℝ}
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (hd : (1/16 : ℝ) ≤ ‖stripPoint σ t-1‖) :
    ‖negLogDerivative χ (stripPoint σ t)‖ ≤
      8832*(contourBudget q + 2*Real.log (3+|t|)) := by
  classical
  let s := stripPoint σ t
  have hs : s ≠ 1 := by
    intro he
    change (1/16:ℝ) ≤ ‖s-1‖ at hd
    rw [he, sub_self, norm_zero] at hd
    norm_num at hd
  have hre : (7/8:ℝ) < s.re := by
    change (7/8:ℝ) < (stripPoint σ t).re
    rw [stripPoint_re]
    linarith
  have hLs := hzero χ hre (fun h => hs h.2)
  have H := regular_logDeriv_uniform_bound hzero χ hσ₀ hσ₁ (t := t)
  have hPole : ‖(if χ = 1 then 1/(s-1) else 0 : ℂ)‖ ≤ 16 := by
    split_ifs
    · rw [norm_div, norm_one]
      calc
        _ ≤ 1/(1/16 : ℝ) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hd
        _ = 16 := by norm_num
    · simp
  change ‖negLogDerivative χ s‖ ≤ _
  rw [negLogDerivative, neg_logDeriv_polar_decomposition χ hs hLs]
  calc
    _ ≤ ‖-deriv (regularized χ) s / regularized χ s‖ +
      ‖(if χ = 1 then 1/(s-1) else 0 : ℂ)‖ := norm_add_le _ _
    _ ≤ 8832*(Real.log 127 + Real.log (q:ℝ) + 2*Real.log (3+|t|)) + 16 := by
      apply add_le_add _ hPole
      simpa only [norm_div,norm_neg] using H
    _ = _ := by unfold contourBudget; ring

noncomputable def perronIntegrand (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  negLogDerivative χ s * ((x:ℂ) * kernel x s)

private theorem norm_perronIntegrand_le (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) {x σ t : ℝ} (hx : 0 < x)
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (hd : (1/16 : ℝ) ≤ ‖stripPoint σ t-1‖) :
    ‖perronIntegrand χ x (stripPoint σ t)‖ ≤
      (4*8832*x*x^σ)*logEnvelope (contourBudget q) t := by
  have hL := negLogDerivative_bound hzero χ hσ₀ hσ₁ hd
  have hK := norm_kernel_vertical hx (by linarith : 1/2 ≤ σ) t
  rw [← stripPoint_eq_verticalPoint] at hK
  unfold perronIntegrand
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
  calc
    _ ≤ (8832*(contourBudget q + 2*Real.log (3+|t|)))*(x*(4*x^σ/(1+t^2))) :=
      mul_le_mul hL (mul_le_mul_of_nonneg_left hK hx.le) (by positivity)
        ((norm_nonneg _).trans hL)
    _ = _ := by unfold logEnvelope; ring

/-- Uniform in σ along both upper and lower horizontal sides. -/
theorem perron_horizontal_bound (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) {x σ t : ℝ} (hx : 1 ≤ x)
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (ht : 1 ≤ |t|) :
    ‖perronIntegrand χ x (verticalPoint σ t)‖ ≤
      (4*8832*x*x^2)*logEnvelope (contourBudget q) t := by
  have hd : (1/16:ℝ) ≤ ‖stripPoint σ t-1‖ := by
    have H := Complex.abs_im_le_norm (stripPoint σ t-1)
    rw [Complex.sub_im, stripPoint_im, Complex.one_im, sub_zero] at H
    linarith
  rw [← stripPoint_eq_verticalPoint]
  have hxp : 0 < x := by linarith
  refine (norm_perronIntegrand_le hzero χ hxp hσ₀ hσ₁ hd).trans ?_
  have hpow : x^σ ≤ x^2 := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hx hσ₁
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (logEnvelope_nonneg (contourBudget_nonneg q) _)

private theorem leftPoint_distance (t : ℝ) : (1/16:ℝ) ≤ ‖stripPoint (15/16) t-1‖ := by
  have H := Complex.abs_re_le_norm (stripPoint (15/16) t-1)
  rw [Complex.sub_re,stripPoint_re,Complex.one_re] at H
  norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)] at H
  exact H

private theorem left_negLogDerivative_continuous (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => negLogDerivative χ (stripPoint (15/16) t)) := by
  classical
  let v : ℝ → ℂ := stripPoint (15/16)
  have hv : Continuous v := by
    unfold v stripPoint
    fun_prop
  have hv_ne (t : ℝ) : v t ≠ 1 := by
    intro heq
    have h := congrArg Complex.re heq
    change (stripPoint (15/16) t).re = (1:ℂ).re at h
    norm_num [stripPoint_re] at h
  have hv_re (t : ℝ) : (7/8 : ℝ) < (v t).re := by
    change (7/8:ℝ) < (stripPoint (15/16) t).re
    norm_num [stripPoint_re]
  have hc : Continuous (fun t => -deriv (regularized χ) (v t) / regularized χ (v t)) := by
    exact (regular_logDeriv_differentiableOn hzero χ).continuousOn.comp_continuous hv
      (fun t => hv_re t)
  have hp : Continuous (fun t => if χ = 1 then (1:ℂ)/(v t-1) else 0) := by
    by_cases hχ : χ = 1
    · simp only [ite_eq_left hχ]
      exact continuous_const.div (hv.sub continuous_const) (fun t => sub_ne_zero.mpr (hv_ne t))
    · simpa only [ite_eq_right hχ] using (continuous_const : Continuous (fun _t : ℝ => (0:ℂ)))
  convert hc.add hp using 1
  funext t
  exact neg_logDeriv_polar_decomposition χ (hv_ne t)
    (hzero χ (hv_re t) (fun h => hv_ne t h.2))

/-- The full, unregularized Perron integrand on the new vertical line
is absolutely integrable using the zero-free premise alone. -/
theorem perron_left_integrable (hzero : ZeroFreeSevenEighths)
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => perronIntegrand χ x (verticalPoint (15/16) t)) := by
  have hc : Continuous (fun t : ℝ => perronIntegrand χ x (verticalPoint (15/16) t)) := by
    exact (left_negLogDerivative_continuous hzero χ).mul
      (continuous_const.mul (kernel_continuous hx (by norm_num)))
  have hM := (integrable_logEnvelope (contourBudget_nonneg q)).const_mul
    (4*8832*x*x^(15/16:ℝ))
  apply hM.mono' hc.aestronglyMeasurable
  filter_upwards with t
  exact norm_perronIntegrand_le hzero χ hx le_rfl (by norm_num) (leftPoint_distance t)

/-- Quantitative norm of the shifted integral. The constant is chosen
before q, χ and x, and independent of them. -/
theorem perron_left_integral_bound (hzero : ZeroFreeSevenEighths) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {x : ℝ}, 1 ≤ x →
      ‖verticalIntegral (perronIntegrand χ x) (15/16)‖ ≤
        C*(1+Real.log (q:ℝ))*x^(31/16:ℝ) := by
  let J (t : ℝ) : ℝ := (1+|t|)^(-(3/2):ℝ)
  let J₀ : ℝ := ∫ t : ℝ, J t
  let B₀ : ℝ := Real.log 127 + 16/8832 + 2*Real.log 3+4
  let P : ℝ := 1/(2*Real.pi)
  have hB₀ : 1 ≤ B₀ := by
    dsimp [B₀]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 127),
      Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJ : Integrable J := by
    have H : Integrable (fun t : ℝ => (1+‖t‖)^(-(3/2):ℝ)) :=
      integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 3/2)
    simpa only [J,Real.norm_eq_abs] using H
  have hJpos (t : ℝ) : 0 ≤ J t := by dsimp [J]; positivity
  have hJ₀ : 0 ≤ J₀ := integral_nonneg hJpos
  refine ⟨P*(4*8832)*(2*B₀)*J₀, by positivity, ?_⟩
  intro q hq χ x hx
  have hxp : 0 < x := by linarith
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hlogq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg hq1
  have hbase : contourBudget q + 2*Real.log 3+4 ≤ B₀*(1+Real.log (q:ℝ)) := by
    dsimp [contourBudget,B₀]
    dsimp [B₀] at hB₀
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB₀) hlogq]
  have hxp31 : x * x^(15/16:ℝ) = x^(31/16:ℝ) := by
    rw [show (31/16:ℝ) = 1+15/16 by norm_num,Real.rpow_add hxp,Real.rpow_one]
  let F (t : ℝ) := perronIntegrand χ x (verticalPoint (15/16) t)
  let M : ℝ := (4*8832)*x^(31/16:ℝ)*(2*B₀)*(1+Real.log (q:ℝ))
  have hM (t : ℝ) : ‖F t‖ ≤ M*J t := by
    calc
      _ ≤ (4*8832*x*x^(15/16:ℝ))*logEnvelope (contourBudget q) t :=
        norm_perronIntegrand_le hzero χ hxp le_rfl (by norm_num) (leftPoint_distance t)
      _ ≤ (4*8832*x*x^(15/16:ℝ))*((2*(contourBudget q + 2*Real.log 3+4))*J t) :=
        mul_le_mul_of_nonneg_left (logEnvelope_le_rpow (contourBudget_nonneg q) t) (by positivity)
      _ ≤ (4*8832*x*x^(15/16:ℝ))*((2*(B₀*(1+Real.log (q:ℝ))))*J t) := by
        gcongr
      _ = M*J t := by
        dsimp only [M]
        rw [mul_assoc (4*8832) x _,hxp31]
        ring
  have hF : Integrable F := perron_left_integrable hzero χ hxp
  have hInt : (∫ t : ℝ, ‖F t‖) ≤ M*J₀ := by
    have HE := integral_mono hF.norm (hJ.const_mul M) hM
    rw [integral_const_mul] at HE
    exact HE
  change ‖(P : ℂ) * ∫ t : ℝ, F t‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hP]
  calc
    _ ≤ P*(∫ t : ℝ, ‖F t‖) :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hP
    _ ≤ P*(M*J₀) := mul_le_mul_of_nonneg_left hInt hP
    _ = _ := by dsimp only [M]; ring

#check perron_left_integral_bound
#print axioms perron_left_integral_bound

#check regular_logDeriv_uniform_bound
#check perron_left_integrable
#check perron_horizontal_bound
#print axioms regularized_eq_regularizedL
#print axioms regular_logDeriv_uniform_bound
#print axioms negLogDerivative_bound
#print axioms perron_horizontal_bound
#print axioms perron_left_integrable

end NexusFormalisation.N00.StripPerronIntegration

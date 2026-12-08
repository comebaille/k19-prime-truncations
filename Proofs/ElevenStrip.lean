import ElevenAnchorModern
import StripPerronIntegration

/-!
K19: instantiate the J3 actual Abel growth and Möbius anchor with
the narrower 11/12 hypothesis, then transfer to the Perron tails.
Only the numerical log-derivative geometry has changed.
-/

namespace NexusFormalisation.N01.Jalon4
open Complex Filter MeasureTheory Metric Set
open scoped Topology
open NexusFormalisation.N01.Jalon5.NormalizedLog
open NexusFormalisation.N01.Jalon5.AnchoredGeometry
open NexusFormalisation.N00.RegularizedStrip
open NexusFormalisation.N00.StripPerronIntegration
open NexusFormalisation.N00.LogarithmicTail
open NexusFormalisation.N01.Jalon5.Growth
open NexusCert.Conj19.K19Perron

theorem norm_logDeriv_le_of_nonzero_anchored_growth {f : ℂ → ℂ} {c s : ℂ} {A : ℝ}
    (hA : 0 < A) (hf : DifferentiableOn ℂ f (ball c (69/64)))
    (hne : ∀ z ∈ ball c (69/64), f z ≠ 0)
    (hg : ∀ z ∈ ball c (69/64), ‖f z‖ < Real.exp A * ‖f c‖)
    (hs : dist s c ≤ 17/16) :
    ‖deriv f s / f s‖ ≤ 35072*A := by
  obtain ⟨u,hu,huc,hexp⟩ := exists_normalized_holomorphic_log (by norm_num) hf hne
  exact norm_logDeriv_le_of_anchored_growth hA
    (hne c (mem_ball_self (by norm_num))) hu huc hexp hg hs

/-- Type of the external zero-free result on the legacy Dirichlet
L-function. The exception excludes exactly the principal pole. -/
def ZeroFreeElevenTwelfths : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
    (11/12 : ℝ) < s.re → ¬ (χ = 1 ∧ s = 1) → DirichletCharacter.LFunction χ s ≠ 0

variable {q : ℕ} [NeZero q]

theorem regularized_ne_zero_of_re_eleven (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : (11/12 : ℝ) < s.re) :
    regularized χ s ≠ 0 := by
  rw [regularized_eq_regularizedL]
  exact regularizedL_ne_zero_of_L_ne_zero χ s (hzero χ hs)

/-- The regular part of the logarithmic derivative is holomorphic
through the principal pole under the zero-free premise. -/
theorem regular_logDeriv_differentiableOn_eleven (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) :
    DifferentiableOn ℂ (fun s => -deriv (regularized χ) s / regularized χ s)
      {s | (11/12 : ℝ) < s.re} := by
  have hh : IsOpen {s : ℂ | (11/12 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hf := (regularized_differentiable χ).differentiableOn (s := {s | (11/12 : ℝ) < s.re})
  exact (hf.deriv hh).neg.div hf (fun _ hs => regularized_ne_zero_of_re_eleven hzero χ hs)

private theorem re_of_mem_anchored_disk {t : ℝ} {s : ℂ}
    (hs : s ∈ ball (stripPoint 2 t) (69/64)) : (11/12 : ℝ) < s.re := by
  have hd : ‖s - stripPoint 2 t‖ < (69/64 : ℝ) := by rw [← dist_eq_norm]; exact hs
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
theorem regular_logDeriv_strip_bound_eleven (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {σ t A : ℝ} (hA : 0 < A)
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (hg : ∀ z ∈ ball (stripPoint 2 t) (69/64),
      ‖regularized χ z‖ < Real.exp A * ‖regularized χ (stripPoint 2 t)‖) :
    ‖deriv (regularized χ) (stripPoint σ t) / regularized χ (stripPoint σ t)‖ ≤ 35072*A :=
  norm_logDeriv_le_of_nonzero_anchored_growth hA (regularized_differentiable χ).differentiableOn
    (fun _ hz => regularized_ne_zero_of_re_eleven hzero χ (re_of_mem_anchored_disk hz)) hg
    (stripPoint_dist_le hσ₀ hσ₁)

theorem regular_logDeriv_bound_from_absolute_eleven
    {q : ℕ} [NeZero q] (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {σ t C a : ℝ}
    (hC : 0 < C) (ha : 0 < a) (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (hcenter : a ≤ ‖regularized χ (stripPoint 2 t)‖)
    (hg : ∀ z ∈ ball (stripPoint 2 t) (69/64),
      ‖regularized χ z‖ ≤ C*(q:ℝ)*(3+|t|)^2) :
    ‖deriv (regularized χ) (stripPoint σ t) / regularized χ (stripPoint σ t)‖ ≤
      35072*(Real.log (1+C/a) + Real.log (q:ℝ) + 2*Real.log (3+|t|)) := by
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
  have hrelative (z : ℂ) (hz : z ∈ ball (stripPoint 2 t) (69/64)) :
      ‖regularized χ z‖ < Real.exp (Real.log B) * ‖regularized χ (stripPoint 2 t)‖ := by
    rw [Real.exp_log hBp]
    exact ((hg z hz).trans_lt hbudget).trans_le (mul_le_mul_of_nonneg_left hcenter hBp.le)
  have hc := regular_logDeriv_strip_bound_eleven hzero χ (Real.log_pos hB1) hσ₀ hσ₁ hrelative
  have hlog : Real.log B = Real.log (1+C/a) + Real.log (q:ℝ) + 2*Real.log (3+|t|) := by
    dsimp [B]
    rw [Real.log_mul (mul_ne_zero hfirstp.ne' hq.ne') (pow_ne_zero _ htp.ne'),
      Real.log_mul hfirstp.ne' hq.ne', Real.log_pow]
    norm_num
  simpa only [hlog] using hc

private theorem stripPoint_eq_verticalPoint (σ t : ℝ) :
    stripPoint σ t = verticalPoint σ t := rfl
private theorem stripPoint_re (σ t : ℝ) : (stripPoint σ t).re = σ :=
  verticalPoint_re σ t
private theorem stripPoint_im (σ t : ℝ) : (stripPoint σ t).im = t :=
  verticalPoint_im σ t

/-- The Abel growth and Möbius anchor remove both quantitative
input premises of the generic logarithmic derivative estimate. -/
theorem regular_logDeriv_uniform_bound_eleven (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {σ t : ℝ}
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2) :
    ‖deriv (regularized χ) (stripPoint σ t) / regularized χ (stripPoint σ t)‖ ≤
      35072*(Real.log 127 + Real.log (q : ℝ) + 2*Real.log (3+|t|)) := by
  have hc : (1/2 : ℝ) ≤ ‖regularized χ (stripPoint 2 t)‖ := by
    rw [regularized_eq_regularizedL]
    exact norm_regularizedL_at_re_two_ge χ (stripPoint_re 2 t)
  have hg (z : ℂ) (hz : z ∈ ball (stripPoint 2 t) (69/64)) :
      ‖regularized χ z‖ ≤ 63 * (q:ℝ) * (3+|t|)^2 := by
    have hz' : ‖z-twoCenter t‖ ≤ (35/32:ℝ) := by
      change ‖z-stripPoint 2 t‖ ≤ (35/32:ℝ)
      rw [← dist_eq_norm]
      exact (le_of_lt (mem_ball.mp hz)).trans (by norm_num)
    rw [regularized_eq_regularizedL]
    have hsq : (2+|t|)^2 ≤ (3+|t|)^2 := by nlinarith [abs_nonneg t]
    exact (norm_regularizedL_le_twoDisk χ t hz').trans
      (mul_le_mul_of_nonneg_left hsq (by positivity))
  have H := regular_logDeriv_bound_from_absolute_eleven hzero χ
    (by norm_num : (0:ℝ) < 63) (by norm_num : (0:ℝ) < 1/2) hσ₀ hσ₁ hc hg
  norm_num at H ⊢
  exact H

noncomputable def contourBudget_eleven (q : ℕ) : ℝ :=
  Real.log 127 + Real.log (q:ℝ) + 16/35072

theorem contourBudget_eleven_nonneg (q : ℕ) [NeZero q] : 0 ≤ contourBudget_eleven q := by
  have hq : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  exact add_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg hq)) (by norm_num)

/-- The unregularized derivative. Outside the 1/16 disk about the
principal singularity, the polar summand adds at most 16. -/
theorem negLogDerivative_bound_eleven (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {σ t : ℝ}
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (hd : (1/16 : ℝ) ≤ ‖stripPoint σ t-1‖) :
    ‖negLogDerivative χ (stripPoint σ t)‖ ≤
      35072*(contourBudget_eleven q + 2*Real.log (3+|t|)) := by
  classical
  let s := stripPoint σ t
  have hs : s ≠ 1 := by
    intro he
    change (1/16:ℝ) ≤ ‖s-1‖ at hd
    rw [he, sub_self, norm_zero] at hd
    norm_num at hd
  have hre : (11/12:ℝ) < s.re := by
    change (11/12:ℝ) < (stripPoint σ t).re
    rw [stripPoint_re]
    linarith
  have hLs := hzero χ hre (fun h => hs h.2)
  have H := regular_logDeriv_uniform_bound_eleven hzero χ hσ₀ hσ₁ (t := t)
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
    _ ≤ 35072*(Real.log 127 + Real.log (q:ℝ) + 2*Real.log (3+|t|)) + 16 := by
      apply add_le_add _ hPole
      simpa only [norm_div,norm_neg] using H
    _ = _ := by unfold contourBudget_eleven; ring

private theorem norm_perronIntegrand_le (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {x σ t : ℝ} (hx : 0 < x)
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (hd : (1/16 : ℝ) ≤ ‖stripPoint σ t-1‖) :
    ‖perronIntegrand χ x (stripPoint σ t)‖ ≤
      (4*35072*x*x^σ)*logEnvelope (contourBudget_eleven q) t := by
  have hL := negLogDerivative_bound_eleven hzero χ hσ₀ hσ₁ hd
  have hK := norm_kernel_vertical hx (by linarith : 1/2 ≤ σ) t
  rw [← stripPoint_eq_verticalPoint] at hK
  unfold perronIntegrand
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
  calc
    _ ≤ (35072*(contourBudget_eleven q + 2*Real.log (3+|t|)))*(x*(4*x^σ/(1+t^2))) :=
      mul_le_mul hL (mul_le_mul_of_nonneg_left hK hx.le) (by positivity)
        ((norm_nonneg _).trans hL)
    _ = _ := by unfold logEnvelope; ring

/-- Uniform in σ along both upper and lower horizontal sides. -/
theorem perron_horizontal_bound_eleven (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {x σ t : ℝ} (hx : 1 ≤ x)
    (hσ₀ : (15/16 : ℝ) ≤ σ) (hσ₁ : σ ≤ 2)
    (ht : 1 ≤ |t|) :
    ‖perronIntegrand χ x (verticalPoint σ t)‖ ≤
      (4*35072*x*x^2)*logEnvelope (contourBudget_eleven q) t := by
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
    (mul_le_mul_of_nonneg_left hpow (by positivity)) (logEnvelope_nonneg (contourBudget_eleven_nonneg q) _)

private theorem leftPoint_distance (t : ℝ) : (1/16:ℝ) ≤ ‖stripPoint (15/16) t-1‖ := by
  have H := Complex.abs_re_le_norm (stripPoint (15/16) t-1)
  rw [Complex.sub_re,stripPoint_re,Complex.one_re] at H
  norm_num [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/16)] at H
  exact H

private theorem left_negLogDerivative_continuous (hzero : ZeroFreeElevenTwelfths)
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
  have hv_re (t : ℝ) : (11/12 : ℝ) < (v t).re := by
    change (11/12:ℝ) < (stripPoint (15/16) t).re
    norm_num [stripPoint_re]
  have hc : Continuous (fun t => -deriv (regularized χ) (v t) / regularized χ (v t)) := by
    exact (regular_logDeriv_differentiableOn_eleven hzero χ).continuousOn.comp_continuous hv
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
theorem perron_left_integrable_eleven (hzero : ZeroFreeElevenTwelfths)
    (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => perronIntegrand χ x (verticalPoint (15/16) t)) := by
  have hc : Continuous (fun t : ℝ => perronIntegrand χ x (verticalPoint (15/16) t)) := by
    exact (left_negLogDerivative_continuous hzero χ).mul
      (continuous_const.mul (kernel_continuous hx (by norm_num)))
  have hM := (integrable_logEnvelope (contourBudget_eleven_nonneg q)).const_mul
    (4*35072*x*x^(15/16:ℝ))
  apply hM.mono' hc.aestronglyMeasurable
  filter_upwards with t
  exact norm_perronIntegrand_le hzero χ hx le_rfl (by norm_num) (leftPoint_distance t)

/-- Quantitative norm of the shifted integral. The constant is chosen
before q, χ and x, and independent of them. -/
theorem perron_left_integral_bound_eleven (hzero : ZeroFreeElevenTwelfths) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      {x : ℝ}, 1 ≤ x →
      ‖verticalIntegral (perronIntegrand χ x) (15/16)‖ ≤
        C*(1+Real.log (q:ℝ))*x^(31/16:ℝ) := by
  let J (t : ℝ) : ℝ := (1+|t|)^(-(3/2):ℝ)
  let J₀ : ℝ := ∫ t : ℝ, J t
  let B₀ : ℝ := Real.log 127 + 16/35072 + 2*Real.log 3+4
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
  refine ⟨P*(4*35072)*(2*B₀)*J₀, by positivity, ?_⟩
  intro q hq χ x hx
  have hxp : 0 < x := by linarith
  have hq1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hlogq : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg hq1
  have hbase : contourBudget_eleven q + 2*Real.log 3+4 ≤ B₀*(1+Real.log (q:ℝ)) := by
    dsimp [contourBudget_eleven,B₀]
    dsimp [B₀] at hB₀
    nlinarith only [mul_nonneg (sub_nonneg.mpr hB₀) hlogq]
  have hxp31 : x * x^(15/16:ℝ) = x^(31/16:ℝ) := by
    rw [show (31/16:ℝ) = 1+15/16 by norm_num,Real.rpow_add hxp,Real.rpow_one]
  let F (t : ℝ) := perronIntegrand χ x (verticalPoint (15/16) t)
  let M : ℝ := (4*35072)*x^(31/16:ℝ)*(2*B₀)*(1+Real.log (q:ℝ))
  have hM (t : ℝ) : ‖F t‖ ≤ M*J t := by
    calc
      _ ≤ (4*35072*x*x^(15/16:ℝ))*logEnvelope (contourBudget_eleven q) t :=
        norm_perronIntegrand_le hzero χ hxp le_rfl (by norm_num) (leftPoint_distance t)
      _ ≤ (4*35072*x*x^(15/16:ℝ))*((2*(contourBudget_eleven q + 2*Real.log 3+4))*J t) :=
        mul_le_mul_of_nonneg_left (logEnvelope_le_rpow (contourBudget_eleven_nonneg q) t) (by positivity)
      _ ≤ (4*35072*x*x^(15/16:ℝ))*((2*(B₀*(1+Real.log (q:ℝ))))*J t) := by
        gcongr
      _ = M*J t := by
        dsimp only [M]
        rw [mul_assoc (4*35072) x _,hxp31]
        ring
  have hF : Integrable F := perron_left_integrable_eleven hzero χ hxp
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


#print axioms regularized_ne_zero_of_re_eleven
#print axioms regular_logDeriv_differentiableOn_eleven
#print axioms regular_logDeriv_uniform_bound_eleven
#print axioms perron_horizontal_bound_eleven
#print axioms perron_left_integrable_eleven
#print axioms perron_left_integral_bound_eleven

end NexusFormalisation.N01.Jalon4

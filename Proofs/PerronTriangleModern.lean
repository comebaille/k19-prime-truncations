import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# K19: triangular Perron inversion on the isolated modern pin

Derived from the triangular inversion and summation exchange in OpenAI/math
(commit 231fff3d84657fd4e36282e32c099d048bbe6b68; Apache-2.0, see
THIRD-PARTY-NOTICES.md). Adapted for Lean 4.19.0 and stripped of all
modulus-five and rectangle dependencies. New statements allow every
positive real cutoff, including integers, and every positive modulus.

Ported from the sealed historical J2 module to Lean 4.34.1 without
changing its definitions, statements, mathematical normalization or scope.
No shift of contour or nonvanishing hypothesis is used in this file.
-/

namespace NexusCert.Conj19.K19Perron

open Complex MeasureTheory Set

noncomputable section

/-- The point `σ + it` on an upward-oriented complete vertical line. -/
def verticalPoint (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

@[simp] theorem verticalPoint_re (σ t : ℝ) : (verticalPoint σ t).re = σ := by
  simp [verticalPoint]

@[simp] theorem verticalPoint_im (σ t : ℝ) : (verticalPoint σ t).im = t := by
  simp [verticalPoint]

/-- The integral `(2πi)⁻¹ ∫_(σ−i∞)^(σ+i∞) F(s) ds`, parametrized by t. -/
def verticalIntegral (F : ℂ → ℂ) (σ : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F (verticalPoint σ t)

/-- Mellin multiplier of `(1−u)₊` with the Perron evaluation factor. -/
def kernel (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ s / (s * (s + 1))

def triangle (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

theorem kernel_denominator_vertical {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    (1 + t ^ 2) / 4 ≤ ‖verticalPoint σ t * (verticalPoint σ t + 1)‖ := by
  let z := verticalPoint σ t
  have hz : ‖z‖ ≤ ‖z + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, z, Complex.add_re,
      Complex.add_im, verticalPoint_re, verticalPoint_im, Complex.one_re,
      Complex.one_im, add_zero]
    nlinarith
  have hsq : ‖z‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z, pow_two]
  calc
    (1 + t ^ 2) / 4 ≤ ‖z‖ ^ 2 := by
      rw [hsq]
      nlinarith [sq_nonneg t, sq_nonneg (σ - 1 / 2)]
    _ ≤ ‖z‖ * ‖z + 1‖ := by simpa [pow_two] using (mul_le_mul_of_nonneg_left hz (norm_nonneg z))
    _ = _ := (norm_mul _ _).symm

theorem kernel_denominator_horizontal (σ t : ℝ) :
    t ^ 2 ≤ ‖verticalPoint σ t * (verticalPoint σ t + 1)‖ := by
  have h0 : |t| ≤ ‖verticalPoint σ t‖ := by simpa using Complex.abs_im_le_norm (verticalPoint σ t)
  have h1 : |t| ≤ ‖verticalPoint σ t + 1‖ := by simpa using Complex.abs_im_le_norm (verticalPoint σ t + 1)
  simpa only [← sq, sq_abs, norm_mul] using mul_le_mul h0 h1 (abs_nonneg t) (norm_nonneg _)

theorem norm_kernel_vertical {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    ‖kernel x (verticalPoint σ t)‖ ≤ 4 * x ^ σ / (1 + t ^ 2) := by
  have hp : 0 < (1 + t ^ 2) / 4 := by positivity
  rw [kernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, verticalPoint_re]
  calc
    _ ≤ x ^ σ / ((1 + t ^ 2) / 4) :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) hp (kernel_denominator_vertical hσ t)
    _ = _ := by
      have hne : 1 + t ^ 2 ≠ 0 := by positivity
      field_simp

theorem norm_kernel_horizontal {x : ℝ} (hx : 0 < x) (σ : ℝ)
    {t : ℝ} (ht : t ≠ 0) : ‖kernel x (verticalPoint σ t)‖ ≤ x ^ σ / t ^ 2 := by
  rw [kernel, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, verticalPoint_re]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx.le _) (sq_pos_of_ne_zero ht)
    (kernel_denominator_horizontal σ t)

theorem kernel_continuous {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Continuous (fun t : ℝ => kernel x (verticalPoint σ t)) := by
  have hc : Continuous (verticalPoint σ) := by unfold verticalPoint; fun_prop
  have hd : ∀ t : ℝ, verticalPoint σ t * (verticalPoint σ t + 1) ≠ 0 := by
    intro t hzero
    have := kernel_denominator_vertical hσ t
    rw [hzero, norm_zero] at this
    nlinarith [sq_nonneg t]
  exact (hc.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).div
    (hc.mul (hc.add continuous_const)) hd

theorem kernel_integrable {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => kernel x (verticalPoint σ t)) := by
  have hmaj : Integrable (fun t : ℝ => 4 * x ^ σ / (1 + t ^ 2)) := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul (4 * x ^ σ)
  exact hmaj.mono' (kernel_continuous hx hσ).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_kernel_vertical hx hσ))

theorem triangle_hasMellin {s : ℂ} (hs : 0 < s.re) :
    HasMellin triangle s (1 / (s * (s + 1))) := by
  let f : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator (fun _ => 1)
  let g : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator (fun u => (u : ℂ) ^ (1 : ℂ))
  have hf : HasMellin f s (1 / s) := hasMellin_one_Ioc hs
  have hg : HasMellin g s (1 / (s + 1)) :=
    hasMellin_cpow_Ioc 1 (by simpa only [Complex.one_re] using (show 0 < s.re + 1 by linarith))
  have hp (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : triangle t = f t - g t := by
    by_cases h : t ≤ 1
    · have hmem : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h⟩
      simp [triangle, f, g, indicator_of_mem hmem, max_eq_left (sub_nonneg.mpr h)]
    · have hnot : t ∉ Ioc (0 : ℝ) 1 := fun ht' => h ht'.2
      simp [triangle, f, g, indicator_of_notMem hnot, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hfg := hasMellin_sub hf.1 hg.1
  have hM : mellin triangle s = mellin (fun t => f t - g t) s := by
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => by simp only [hp t ht])
  refine ⟨hfg.1.congr_fun (fun t ht => by simp only [hp t ht]) measurableSet_Ioi, ?_⟩
  rw [hM, hfg.2, hf.2, hg.2]
  have h0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have h1 : s + 1 ≠ 0 := by
    intro h
    have hc := congrArg Complex.re h
    simp at hc
    linarith
  field_simp
  ring

private theorem inv_cpow_real {x : ℝ} (hx : 0 ≤ x) (s : ℂ) :
    ((x : ℂ)⁻¹) ^ s = ((x : ℂ) ^ s)⁻¹ := by
  apply Complex.inv_cpow
  rw [Complex.arg_ofReal_of_nonneg hx]
  exact ne_of_lt Real.pi_pos

/-- Exact, including `x=1`, where the answer is zero. -/
theorem kernel_inversion {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    verticalIntegral (kernel x) σ = triangle (1 / x) := by
  have hσ0 : 0 < σ := by linarith
  have hM := triangle_hasMellin (s := (σ : ℂ)) (by simpa using hσ0)
  have hV : Complex.VerticalIntegrable (mellin triangle) σ := by
    refine (kernel_integrable (x := 1) (by norm_num) hσ).congr ?_
    apply Filter.Eventually.of_forall
    intro t
    change kernel 1 (verticalPoint σ t) = mellin triangle (verticalPoint σ t)
    rw [(triangle_hasMellin (s := verticalPoint σ t) (by simpa using hσ0)).2]
    simp [kernel]
  have hc : Continuous triangle := by
    unfold triangle
    fun_prop
  have h := mellinInv_mellin_eq σ triangle (one_div_pos.mpr hx) hM.1 hV hc.continuousAt
  rw [← h]
  unfold verticalIntegral mellinInv
  rw [Complex.real_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  change kernel x (verticalPoint σ t) = ((1 / x : ℝ) : ℂ) ^ (-(verticalPoint σ t)) * mellin triangle (verticalPoint σ t)
  rw [(triangle_hasMellin (s := verticalPoint σ t) (by simpa using hσ0)).2, one_div,
    Complex.ofReal_inv, inv_cpow_real hx.le, Complex.cpow_neg, inv_inv]
  simp [kernel, div_eq_mul_inv]

theorem term_mul_kernel (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    LSeries.term a s n * kernel x s = a n * kernel (x / (n : ℝ)) s := by
  rw [LSeries.term_of_ne_zero hn]
  rw [kernel, kernel, div_eq_mul_inv x, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hx.le (by positivity) s, Complex.ofReal_inv,
    inv_cpow_real (Nat.cast_nonneg n), Complex.ofReal_natCast]
  ring

theorem term_integrable (a : ℕ → ℂ) (n : ℕ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    Integrable (fun t : ℝ => LSeries.term a (verticalPoint σ t) n * kernel x (verticalPoint σ t)) := by
  by_cases hn : n = 0
  · subst n
    simp
  · simp_rw [term_mul_kernel a hn hx]
    exact (kernel_integrable (div_pos hx (by exact_mod_cast Nat.pos_of_ne_zero hn)) hσ).const_mul (a n)

theorem series_interchange (a : ℕ → ℂ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ)
    (ha : LSeriesSummable a (σ : ℂ)) :
    verticalIntegral (fun s => LSeries a s * kernel x s) σ =
      ∑' n : ℕ, verticalIntegral (fun s => LSeries.term a s n * kernel x s) σ := by
  have hnorm (n : ℕ) (t : ℝ) :
      ‖LSeries.term a (verticalPoint σ t) n * kernel x (verticalPoint σ t)‖ =
      ‖LSeries.term a (σ : ℂ) n‖ * ‖kernel x (verticalPoint σ t)‖ := by
    rw [norm_mul]
    congr 1
    simp [LSeries.norm_term_eq]
  have hs : Summable (fun n : ℕ => ∫ t : ℝ, ‖LSeries.term a (verticalPoint σ t) n * kernel x (verticalPoint σ t)‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact ha.norm.mul_right _
  have he := integral_tsum_of_summable_integral_norm (fun n => term_integrable a n hx hσ) hs
  simp only [verticalIntegral]
  rw [tsum_mul_left, he]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t =>
    tsum_mul_right.symm

theorem integral_const_mul_vertical (c : ℂ) (F : ℂ → ℂ) (σ : ℝ) :
    verticalIntegral (fun s => c * F s) σ = c * verticalIntegral F σ := by
  simp only [verticalIntegral, integral_const_mul]
  ring

theorem term_inversion (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) {x σ : ℝ}
    (hx : 0 < x) (hσ : 1 / 2 ≤ σ) :
    verticalIntegral (fun s => LSeries.term a s n * kernel x s) σ =
      a n * ((max (1 - (n : ℝ) / x) 0 : ℝ) : ℂ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  simp_rw [term_mul_kernel a hn hx]
  rw [integral_const_mul_vertical, kernel_inversion (div_pos hx hn0) hσ, triangle]
  have heq : 1 / (x / (n : ℝ)) = (n : ℝ) / x := by field_simp
  rw [heq]

/-- Finite form for the normalized triangular weight. The cutoff may be an integer. -/
theorem perron_finite (a : ℕ → ℂ) {x σ : ℝ} (hx : 0 < x) (hσ : 1 / 2 ≤ σ)
    (ha : LSeriesSummable a (σ : ℂ)) :
    verticalIntegral (fun s => LSeries a s * kernel x s) σ =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((1 - (n : ℝ) / x : ℝ) : ℂ) := by
  rw [series_interchange a hx hσ ha]
  have hz : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊,
      verticalIntegral (fun s => LSeries.term a s n * kernel x s) σ = 0 := by
    intro n hout
    by_cases hn : n = 0
    · subst n
      simp [verticalIntegral]
    · have hlt : ⌊x⌋₊ < n := by
        by_contra! h
        exact hout (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn, h⟩)
      rw [term_inversion a hn hx hσ, max_eq_right (sub_nonpos.mpr
        ((le_div_iff₀ hx).mpr (by simpa using (Nat.lt_of_floor_lt hlt).le)))]
      simp
  rw [tsum_eq_sum hz]
  apply Finset.sum_congr rfl
  intro n hn
  have hm := Finset.mem_Icc.mp hn
  have hle : (n : ℝ) ≤ x := (Nat.cast_le.mpr hm.2).trans (Nat.floor_le hx.le)
  rw [term_inversion a (by omega) hx hσ, max_eq_left (sub_nonneg.mpr ((div_le_iff₀ hx).mpr (by simpa using hle)))]

def mangoldtTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem twisted_LSeries_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (mangoldtTwist χ) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  exact χ.LSeries_twist_vonMangoldt_eq hs

private theorem norm_twist_term_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (s : ℂ) (n : ℕ) :
    ‖LSeries.term (mangoldtTwist χ) s n‖ ≤
      ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  simp only [LSeries.norm_term_eq]
  split_ifs
  · rfl
  · exact div_le_div_of_nonneg_right
      (by rw [mangoldtTwist, norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Uniform in the modulus, character and height on each fixed line Re(s)=σ>1. -/
theorem logderiv_right_bound {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖-deriv (DirichletCharacter.LFunction χ) (verticalPoint σ t) /
          DirichletCharacter.LFunction χ (verticalPoint σ t)‖ ≤ C := by
  let v : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  refine ⟨∑' n, ‖LSeries.term v (σ : ℂ) n‖, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro q hq χ t
  let s := verticalPoint σ t
  have hs : 1 < s.re := by simpa [s] using hσ
  have ht := (χ.LSeriesSummable_twist_vonMangoldt hs).norm
  have hv := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  rw [← twisted_LSeries_eq χ hs]
  calc
    ‖LSeries (mangoldtTwist χ) s‖ ≤ ∑' n, ‖LSeries.term (mangoldtTwist χ) s n‖ :=
      norm_tsum_le_tsum_norm ht
    _ ≤ ∑' n, ‖LSeries.term v s n‖ :=
      ht.tsum_le_tsum (norm_twist_term_le χ s) hv
    _ = _ := by simp [v, s, LSeries.norm_term_eq]

theorem perron_right_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    Integrable (fun t : ℝ =>
      (-deriv (DirichletCharacter.LFunction χ) (verticalPoint σ t) /
          DirichletCharacter.LFunction χ (verticalPoint σ t)) *
        ((x : ℂ) * kernel x (verticalPoint σ t))) := by
  have hσ2 : 1 / 2 ≤ σ := by linarith
  obtain ⟨C, hC, hbound⟩ := logderiv_right_bound hσ
  have hp : Continuous (verticalPoint σ) := by unfold verticalPoint; fun_prop
  let r : ℝ := (1 + σ) / 2
  have hr : 1 < (r : ℂ).re := by simp [r]; linarith
  have hConv : LSeries.abscissaOfAbsConv (mangoldtTwist χ) < (σ : EReal) := by
    have ht : LSeriesSummable (mangoldtTwist χ) (r : ℂ) :=
      χ.LSeriesSummable_twist_vonMangoldt hr
    exact ht.abscissaOfAbsConv_le.trans_lt
      (by exact_mod_cast (show r < σ by dsimp [r]; linarith))
  have hl : Continuous (fun t : ℝ => LSeries (mangoldtTwist χ) (verticalPoint σ t)) :=
    (LSeries_differentiableOn _).continuousOn.comp_continuous hp (fun t => by simpa using hConv)
  have hlog : Continuous (fun t : ℝ => -deriv (DirichletCharacter.LFunction χ) (verticalPoint σ t) /
      DirichletCharacter.LFunction χ (verticalPoint σ t)) := by
    convert hl using 1
    funext t
    exact (twisted_LSeries_eq χ (by simpa using hσ)).symm
  have hm := (kernel_integrable hx hσ2).norm.const_mul (C * x)
  apply hm.mono' (hlog.mul (continuous_const.mul (kernel_continuous hx hσ2))).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖(-deriv (DirichletCharacter.LFunction χ) (verticalPoint σ t) /
    DirichletCharacter.LFunction χ (verticalPoint σ t)) *
    ((x : ℂ) * kernel x (verticalPoint σ t))‖ ≤ _
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hbound q χ t) hx.le) (norm_nonneg _)

/-- Unnormalized mass with weight `x−n`; the final term is zero when `x` is an integer. -/
def smoothedMangoldt {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, mangoldtTwist χ n * ((x - (n : ℝ) : ℝ) : ℂ)

/-- Exact triangular Perron identity on Re(s)>1 for every positive modulus q.
The L-function is Mathlib's analytically continued Dirichlet L-function. -/
theorem smoothedMangoldt_eq_perron {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {x σ : ℝ} (hx : 0 < x) (hσ : 1 < σ) :
    smoothedMangoldt χ x =
      verticalIntegral (fun s =>
        (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
          ((x : ℂ) * kernel x s)) σ := by
  have hS : LSeriesSummable (mangoldtTwist χ) (σ : ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (by simpa using hσ)
  have hscale : smoothedMangoldt χ x = (x : ℂ) *
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, mangoldtTwist χ n * ((1 - (n : ℝ) / x : ℝ) : ℂ)) := by
    rw [smoothedMangoldt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hnx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    push_cast
    field_simp
  rw [hscale, ← perron_finite (mangoldtTwist χ) hx (by linarith) hS,
    ← integral_const_mul_vertical]
  unfold verticalIntegral
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  have hst : 1 < (verticalPoint σ t).re := by simpa using hσ
  dsimp only
  rw [twisted_LSeries_eq χ hst]
  ring

#print axioms norm_kernel_vertical
#print axioms norm_kernel_horizontal
#print axioms kernel_integrable
#print axioms kernel_inversion
#print axioms series_interchange
#print axioms perron_finite
#print axioms smoothedMangoldt_eq_perron
#print axioms logderiv_right_bound
#print axioms perron_right_integrable

end

end NexusCert.Conj19.K19Perron

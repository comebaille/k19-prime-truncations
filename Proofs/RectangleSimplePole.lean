import InverseVertical
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Algebra.Order.Field

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace NexusFormalisation.Jalon3

open NexusCert.Conj19.K19Perron
noncomputable section

def simplePole (c : ℝ) (s : ℂ) : ℂ := (s-(c:ℂ))⁻¹

theorem verticalPoint_sub_real (σ t c : ℝ) :
    verticalPoint σ t-(c:ℂ) = verticalPoint (σ-c) t := by
  simp only [verticalPoint, Complex.ofReal_sub]
  ring

theorem simplePole_horizontal_norm {c σ t : ℝ} (ht : t ≠ 0) :
    ‖simplePole c (verticalPoint σ t)‖ ≤ |t|⁻¹ := by
  rw [simplePole,verticalPoint_sub_real,norm_inv]
  have hb : |t| ≤ ‖verticalPoint (σ-c) t‖ := by
    simpa using Complex.abs_im_le_norm (verticalPoint (σ-c) t)
  exact (inv_le_inv₀ ((abs_pos.mpr ht).trans_le hb) (abs_pos.mpr ht)).mpr hb

theorem simplePole_vertical_shift (c σ T : ℝ) :
    verticalSegment (simplePole c) σ T = verticalSegment (fun s => s⁻¹) (σ-c) T := by
  simp only [verticalSegment,simplePole,verticalPoint_sub_real]

theorem simplePole_continuous_vertical {c σ : ℝ} (h : σ ≠ c) :
    Continuous (fun t : ℝ => simplePole c (verticalPoint σ t)) := by
  simpa [simplePole,verticalPoint_sub_real] using
    inv_vertical_continuous (sub_ne_zero.mpr h)

/-- The regular part of h(z)+g(z)/(z-c) at a simple pole, written using
the divided derivative at the point itself. -/
def removeSimplePole (h g : ℂ → ℂ) (c : ℝ) (s : ℂ) : ℂ :=
  h s + dslope g (c:ℂ) s

theorem removeSimplePole_eq {F h g : ℂ → ℂ} {c : ℝ} {w : ℂ} (hw : w ≠ (c:ℂ))
    (hF : F w = h w + g w * simplePole c w) :
    removeSimplePole h g c w = F w - g (c:ℂ)*simplePole c w := by
  rw [removeSimplePole, dslope_of_ne _ hw, slope_def_field, hF]
  simp only [simplePole, div_eq_mul_inv]
  ring

/-- Shift across one simple real pole. Assumptions make the horizontals
vanish uniformly and ensure absolute integrability of the original
integrand on the two vertical lines. The subtracted 1/(z-c) is handled
by its symmetric limits, not asserted to be absolutely integrable. -/
theorem rectangle_shift_with_simple_pole
    {F h g : ℂ → ℂ} {l c r : ℝ} (hl : l < c) (hr : c < r)
    (hh : DifferentiableOn ℂ h {z : ℂ | l ≤ z.re ∧ z.re ≤ r})
    (hg : DifferentiableOn ℂ g {z : ℂ | l ≤ z.re ∧ z.re ≤ r})
    (hF : ∀ z : ℂ, l ≤ z.re → z.re ≤ r → z ≠ (c:ℂ) →
      F z = h z + g z * simplePole c z)
    (hL : Integrable (fun t : ℝ => F (verticalPoint l t)))
    (hR : Integrable (fun t : ℝ => F (verticalPoint r t)))
    {err : ℝ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (hdecay : ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc l r,
      ‖F (verticalPoint u T)‖ ≤ err T ∧ ‖F (verticalPoint u (-T))‖ ≤ err T) :
    verticalIntegral F r = verticalIntegral F l + g (c:ℂ) := by
  let G := removeSimplePole h g c
  have hn : {z : ℂ | l ≤ z.re ∧ z.re ≤ r} ∈ 𝓝 (c:ℂ) := by
    exact Filter.mem_of_superset ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const) |>.mem_nhds (by simpa using ⟨hl,hr⟩))
      (fun z hz => ⟨hz.1.le,hz.2.le⟩)
  have hG : DifferentiableOn ℂ G {z : ℂ | l ≤ z.re ∧ z.re ≤ r} :=
    hh.add ((Complex.differentiableOn_dslope hn).mpr hg)
  have hv (σ : ℝ) (hlσ : l ≤ σ) (hσr : σ ≤ r) (hσ : σ ≠ c)
      (hi : Integrable (fun t : ℝ => F (verticalPoint σ t))) (T : ℝ) :
      verticalSegment G σ T = verticalSegment F σ T -
        g (c:ℂ) * verticalSegment (simplePole c) σ T := by
    simp only [verticalSegment]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hi.intervalIntegrable)
        ((simplePole_continuous_vertical hσ).intervalIntegrable _ _ |>.const_mul _)]
    apply intervalIntegral.integral_congr
    intro t _
    have ht : verticalPoint σ t ≠ (c:ℂ) := by
      intro heq
      apply hσ
      simpa using congrArg Complex.re heq
    exact removeSimplePole_eq ht (hF _ (by simpa) (by simpa) ht)
  have hLeft := verticalSegment_tendsto hL
  have hRight := verticalSegment_tendsto hR
  have limL : Tendsto (verticalSegment (simplePole c) l) atTop (𝓝 (-(Real.pi:ℂ))) := by
    exact (inverse_vertical_left_limit (sub_neg.mpr hl)).congr (fun T => (simplePole_vertical_shift c l T).symm)
  have limR : Tendsto (verticalSegment (simplePole c) r) atTop (𝓝 (Real.pi:ℂ)) := by
    exact (inverse_vertical_right_limit (sub_pos.mpr hr)).congr (fun T => (simplePole_vertical_shift c r T).symm)
  have hGL := (hLeft.sub (limL.const_mul (g (c:ℂ)))).congr (fun T => (hv l le_rfl (hl.trans hr).le hl.ne hL T).symm)
  have hGR := (hRight.sub (limR.const_mul (g (c:ℂ)))).congr (fun T => (hv r (hl.trans hr).le le_rfl hr.ne' hR T).symm)
  let errG := fun T : ℝ => err T + ‖g (c:ℂ)‖*T⁻¹
  have heG : Tendsto errG atTop (𝓝 0) := by
    simpa [errG] using he.add (tendsto_inv_atTop_zero.const_mul ‖g (c:ℂ)‖)
  have normG (u t : ℝ) (huMem : u ∈ Icc l r) (ht : t ≠ 0) :
      ‖G (verticalPoint u t)‖ ≤ ‖F (verticalPoint u t)‖ + ‖g (c:ℂ)‖*|t|⁻¹ := by
    have hu : verticalPoint u t ≠ (c:ℂ) := by
      intro HH
      apply ht
      simpa using congrArg Complex.im HH
    change ‖removeSimplePole h g c (verticalPoint u t)‖ ≤ _
    rw [removeSimplePole_eq hu (hF _ (by simpa using huMem.1) (by simpa using huMem.2) hu)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (simplePole_horizontal_norm ht) (norm_nonneg (g (c:ℂ)))) _
  have decayG : ∀ᶠ T : ℝ in atTop, ∀ u ∈ Icc l r,
      ‖G (verticalPoint u T)‖ ≤ errG T ∧ ‖G (verticalPoint u (-T))‖ ≤ errG T := by
    filter_upwards [hdecay, eventually_gt_atTop (0:ℝ)] with T hT hTp
    intro u hu
    obtain ⟨ht1,ht2⟩ := hT u hu
    constructor
    · exact (normG u T hu hTp.ne').trans (by simpa [errG,abs_of_pos hTp] using add_le_add_left ht1 (‖g (c:ℂ)‖*T⁻¹))
    · exact (normG u (-T) hu (neg_ne_zero.mpr hTp.ne')).trans (by
        simpa [errG,abs_neg,abs_of_pos hTp] using add_le_add_left ht2 (‖g (c:ℂ)‖*T⁻¹))
  have top := horizontalSegment_tendsto_zero (hl.trans hr).le (height:=id) heG
    (decayG.mono fun _ hT u hu => (hT u hu).1)
  have bot := horizontalSegment_tendsto_zero (hl.trans hr).le (height:=(fun T => -T)) heG
    (decayG.mono fun _ hT u hu => (hT u hu).2)
  have hLim := rectangle_shift_of_limits (hl.trans hr).le hG hGL hGR top bot
  unfold verticalIntegral
  have hp : (Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have pi_inv : ((1 / (2 * Real.pi) : ℝ):ℂ) * (2*(Real.pi:ℂ)) = 1 := by
    push_cast
    field_simp
  calc
    _ = ((1/(2*Real.pi):ℝ):ℂ) *
        ((∫ t : ℝ, F (verticalPoint l t)) + (2*(Real.pi:ℂ))*g (c:ℂ)) := by
      congr 1
      linear_combination hLim
    _ = _ := by rw [mul_add, ← mul_assoc, pi_inv, one_mul]

#print axioms removeSimplePole_eq
#print axioms rectangle_shift_with_simple_pole
end
end NexusFormalisation.Jalon3

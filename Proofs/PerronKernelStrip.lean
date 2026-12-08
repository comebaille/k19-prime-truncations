import RectangleSimplePole

open Complex Filter MeasureTheory Set
open scoped Topology

namespace NexusFormalisation.Jalon3

open NexusCert.Conj19.K19Perron

noncomputable section

theorem kernel_differentiableOn_strip {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (kernel x) {s : ℂ | (15/16:ℝ) ≤ s.re ∧ s.re ≤ 2} := by
  intro s hs
  have hs₀ : s ≠ 0 := by
    intro h
    have H := hs.1
    rw [h,Complex.zero_re] at H
    norm_num at H
  have hs₁ : s+1 ≠ 0 := by
    intro h
    have H := congrArg Complex.re h
    simp only [Complex.add_re,Complex.one_re,Complex.zero_re] at H
    linarith [hs.1]
  apply DifferentiableAt.differentiableWithinAt
  exact (differentiableAt_id.const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero hs₀ hs₁)

#print axioms kernel_differentiableOn_strip
end
end NexusFormalisation.Jalon3

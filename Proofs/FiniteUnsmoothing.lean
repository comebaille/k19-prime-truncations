import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
For any finite support with nonnegative weights, remove the triangular
Perron smoothing by strict count. At a knot n=y the backward slope
has zero contribution; the forward slope still bounds the strict count.
-/
open scoped BigOperators
namespace NexusFormalisation.Jalon2

noncomputable def triangle (s : Finset ℕ) (w : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ s, w n * max (y - (n:ℝ)) 0

noncomputable def strictMass (s : Finset ℕ) (w : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ s, if (n:ℝ) < y then w n else 0

theorem triangle_sandwich {s : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ s, 0 ≤ w n) {y h : ℝ} (hh : 0 < h) :
    (triangle s w y - triangle s w (y-h))/h ≤ strictMass s w y ∧
    strictMass s w y ≤ (triangle s w (y+h) - triangle s w y)/h := by
  constructor
  · apply (div_le_iff₀ hh).mpr
    unfold triangle strictMass
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hny : (n:ℝ) < y
    · rw [if_pos hny, max_eq_left (by linarith : 0 ≤ y - (n:ℝ))]
      have hm := mul_le_mul_of_nonneg_left (le_max_left (y-h-(n:ℝ)) 0) (hw n hn)
      linarith only [hm]
    · rw [if_neg hny, max_eq_right (by linarith : y - (n:ℝ) ≤ 0),
        max_eq_right (by linarith : y-h-(n:ℝ) ≤ 0)]
      ring_nf
      exact le_rfl
  · apply (le_div_iff₀ hh).mpr
    unfold triangle strictMass
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro n hn
    by_cases hny : (n:ℝ) < y
    · rw [if_pos hny, max_eq_left (by linarith : 0 ≤ y+h-(n:ℝ)),
        max_eq_left (by linarith : 0 ≤ y-(n:ℝ))]
      ring_nf
      exact le_rfl
    · rw [if_neg hny, max_eq_right (by linarith : y-(n:ℝ) ≤ 0),
        mul_zero, sub_zero, zero_mul]
      exact mul_nonneg (hw n hn) (le_max_right _ _)

/-- Three estimates for the triangular sum give one estimate for the
unsmoothed mass. Each endpoint can use the same uniform E. -/
theorem strictMass_error_of_triangle {s : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ s, 0 ≤ w n) {y h A E : ℝ} (hh : 0 < h)
    (hleft : |triangle s w (y-h) - A*(y-h)^2/2| ≤ E)
    (hmiddle : |triangle s w y - A*y^2/2| ≤ E)
    (hright : |triangle s w (y+h) - A*(y+h)^2/2| ≤ E) :
    |strictMass s w y - A*y| ≤ A*h/2 + 2*E/h := by
  obtain ⟨hl,hr⟩ := triangle_sandwich hw (y:=y) hh
  have H₁ := (div_le_iff₀ hh).mp hl
  have H₂ := (le_div_iff₀ hh).mp hr
  have a := (abs_le.mp hleft).2
  have b := (abs_le.mp hmiddle).1
  have c := (abs_le.mp hmiddle).2
  have d := (abs_le.mp hright).2
  apply abs_le.mpr
  constructor
  · have H : -(A*h/2 + 2*E/h)*h ≤ (strictMass s w y-A*y)*h := by
      have he : (2*E/h)*h = 2*E := div_mul_cancel₀ _ hh.ne'
      rw [neg_mul, add_mul, he]
      linarith only [H₁,a,b]
    exact (mul_le_mul_iff_left₀ hh).mp H
  · have H : (strictMass s w y-A*y)*h ≤ (A*h/2 + 2*E/h)*h := by
      have he : (2*E/h)*h = 2*E := div_mul_cancel₀ _ hh.ne'
      rw [add_mul, he]
      linarith only [H₂,b,d]
    exact (mul_le_mul_iff_left₀ hh).mp H

#print axioms triangle_sandwich
#print axioms strictMass_error_of_triangle
end NexusFormalisation.Jalon2

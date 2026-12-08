import NexusCert.SelbergSquare
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace NexusCert.FiniteSieveUpper

open NexusCert.SelbergSquare

variable {P X : Type*} [DecidableEq P]

noncomputable section

/-- Indicator that every local bad condition in `d` holds. -/
def hit (bad : P → X → Prop) (d : Finset P) (x : X) : ℝ := by
  classical
  exact if ∀ p ∈ d, bad p x then 1 else 0

def clean (s : Finset X) (bad : P → X → Prop) : Finset X := by
  classical
  exact s.filter (fun x => ∀ p, ¬ bad p x)

def squareWeight (D : Finset (Finset P)) (bad : P → X → Prop)
    (w : Finset P → ℝ) (x : X) : ℝ := ∑ d ∈ D, w d * hit bad d x

theorem hit_union (bad : P → X → Prop) (d e : Finset P) (x : X) :
    hit bad d x * hit bad e x = hit bad (d ∪ e) x := by
  classical
  have h : (∀ p ∈ d ∪ e, bad p x) ↔ (∀ p ∈ d, bad p x) ∧ (∀ p ∈ e, bad p x) := by
    constructor
    · intro h
      exact ⟨fun p hp => h p (Finset.mem_union_left e hp), fun p hp => h p (Finset.mem_union_right d hp)⟩
    · rintro ⟨hd,he⟩ p hp
      exact (Finset.mem_union.mp hp).elim (hd p) (he p)
  by_cases hd : ∀ p ∈ d, bad p x
  · by_cases he : ∀ p ∈ e, bad p x
    · simp only [hit, if_pos hd, if_pos he, if_pos (h.mpr ⟨hd,he⟩), one_mul]
    · have hnot : ¬ (∀ p ∈ d ∪ e, bad p x) := fun hu => he (h.mp hu).2
      simp only [hit, if_pos hd, if_neg he, if_neg hnot, mul_zero]
  · have hnot : ¬ (∀ p ∈ d ∪ e, bad p x) := fun hu => hd (h.mp hu).1
    simp only [hit, if_neg hd, if_neg hnot, zero_mul]

omit [DecidableEq P] in
theorem squareWeight_eq_one_of_clean {D : Finset (Finset P)} (he : ∅ ∈ D)
    {bad : P → X → Prop} {w : Finset P → ℝ} (hw : w ∅ = 1) {x : X}
    (hx : ∀ p, ¬ bad p x) :
    squareWeight D bad w x = 1 := by
  classical
  unfold squareWeight
  rw [Finset.sum_eq_single ∅]
  · simp [hit, hw]
  · intro d _ hd
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr hd
    have hh : ¬ (∀ p ∈ d, bad p x) := fun h => hx p (h p hp)
    simp [hit,hh]
  · exact fun h => False.elim (h he)

/-- Purely finite upper-bound inequality with arbitrary signed normalized
Selberg weights. Intersection counts on the right are exact. -/
theorem card_clean_le_weighted_intersections (s : Finset X) (D : Finset (Finset P))
    (bad : P → X → Prop) (w : Finset P → ℝ) (he : ∅ ∈ D) (hw : w ∅ = 1) :
    ((clean s bad).card : ℝ) ≤
      ∑ d ∈ D, ∑ e ∈ D, (w d * w e) * (∑ x ∈ s, hit bad (d ∪ e) x) := by
  classical
  have hone (x : X) (hx : x ∈ clean s bad) : squareWeight D bad w x = 1 :=
    squareWeight_eq_one_of_clean he hw (Finset.mem_filter.mp hx).2
  calc
    _ = ∑ _x ∈ clean s bad, (1 : ℝ) := by simp
    _ = ∑ x ∈ clean s bad, (squareWeight D bad w x)^2 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [hone x hx, one_pow]
    _ ≤ ∑ x ∈ s, (squareWeight D bad w x)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s) (fun _ _ _ => sq_nonneg _)
    _ = ∑ x ∈ s, ∑ d ∈ D, ∑ e ∈ D, (w d * w e) * hit bad (d ∪ e) x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [pow_two, squareWeight, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro e _
      rw [← hit_union]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Positivity and the exact Selberg choice turn the abstract bound into
`#clean ≤ N/G`, whenever the intersection counts factor exactly. -/
theorem card_clean_le_selberg (s : Finset X) (D : Finset (Finset P))
    (bad : P → X → Prop) (g : P → ℝ) (he : ∅ ∈ D)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D)
    (hg : ∀ p, 0 < g p ∧ g p < 1)
    (hexact : ∀ d ∈ D, ∀ e ∈ D,
      (∑ x ∈ s, hit bad (d ∪ e) x) = (s.card : ℝ) * multDensity g (d ∪ e)) :
    ((clean s bad).card : ℝ) ≤
      (s.card : ℝ)/(∑ r ∈ D, (sieveWeight g r)⁻¹) := by
  classical
  have hW (r : Finset P) : 0 < sieveWeight g r := by
    unfold sieveWeight
    apply Finset.prod_pos
    intro p _
    apply sub_pos.mpr
    exact (one_lt_inv₀ (hg p).1).mpr (hg p).2
  have hG : 0 < (∑ r ∈ D, (sieveWeight g r)⁻¹) :=
    Finset.sum_pos (fun r _ => inv_pos.mpr (hW r)) ⟨∅,he⟩
  obtain ⟨w, hw, hopt⟩ := selberg_weights D g hD (fun p => (hg p).1.ne')
    (fun r _ => (hW r).ne') hG.ne'
  refine (card_clean_le_weighted_intersections s D bad w he hw).trans ?_
  have hfactor :
      (∑ d ∈ D, ∑ e ∈ D, w d*w e*(∑ x ∈ s, hit bad (d ∪ e) x)) =
        (s.card : ℝ) * (∑ d ∈ D, ∑ e ∈ D, w d*w e*multDensity g (d ∪ e)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro e he
    rw [← Finset.mul_sum, hexact d hd e he]
    ring
  rw [hfactor,hopt,← div_eq_mul_inv]

#print axioms hit_union
#print axioms card_clean_le_weighted_intersections
#print axioms card_clean_le_selberg

end
end NexusCert.FiniteSieveUpper

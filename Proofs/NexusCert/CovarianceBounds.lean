import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace NexusCert.Conj19

open scoped BigOperators

private theorem telescoping_inv (u L : ℕ) (hu : 1 ≤ u) :
    (∑ j ∈ Finset.Ico u L, 1 / ((j : ℝ) + 1)^2) ≤ 1 / (u : ℝ) := by
  by_cases h : u ≤ L
  · have oneStep (j : ℕ) (hj : j ∈ Finset.Ico u L) :
        1 / ((j : ℝ) + 1)^2 ≤ 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) := by
      have jpos : 0 < (j : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hu.trans (Finset.mem_Ico.mp hj).1)
      have j1 : 0 < (j : ℝ) + 1 := by positivity
      have he : 1 / (j : ℝ) - 1 / ((j : ℝ) + 1) = 1 / ((j : ℝ) * ((j : ℝ) + 1)) := by
        field_simp [ne_of_gt jpos, ne_of_gt j1] <;> ring
      rw [he]
      exact one_div_le_one_div_of_le (mul_pos jpos j1) (by nlinarith)
    calc
      _ ≤ ∑ j ∈ Finset.Ico u L, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) :=
        Finset.sum_le_sum oneStep
      _ = 1 / (u : ℝ) - 1 / (L : ℝ) := by
        rw [Finset.sum_Ico_eq_sub _ h]
        have tel (m : ℕ) :
            (∑ j ∈ Finset.range m, (1 / (j : ℝ) - 1 / ((j : ℝ) + 1))) =
              1 / (0 : ℝ) - 1 / (m : ℝ) := by
          simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, ← Finset.sum_neg_distrib, neg_sub]
            using congrArg Neg.neg (Finset.sum_range_sub (fun n : ℕ => 1 / (n : ℝ)) m)
        rw [tel, tel]
        ring
      _ ≤ _ := sub_le_self _ (by positivity)
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge h), Finset.sum_empty]
    positivity

private theorem far_offdiag_row (c : ℕ → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (i L : ℕ) (hfar : ∀ i j, j < L → i < j → 20*(i+1) ≤ j+1 →
      |c i j| ≤ C / (((i : ℝ) + 1) * ((j : ℝ) + 1)^2)) :
    (∑ j ∈ (Finset.Ico (i+1) L).filter (fun j => 20*(i+1) ≤ j+1), |c i j|)
      ≤ C / ((i : ℝ) + 1)^2 := by
  let t := (Finset.Ico (i+1) L).filter (fun j => 20*(i+1) ≤ j+1)
  have hc : 0 ≤ C / ((i : ℝ) + 1) := by positivity
  calc
    _ ≤ ∑ j ∈ t, (C / ((i : ℝ) + 1)) * (1 / ((j : ℝ) + 1)^2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      simpa only [div_mul_div_comm, mul_one] using hfar i j (Finset.mem_Ico.mp hj'.1).2 (Finset.mem_Ico.mp hj'.1).1 hj'.2
    _ = (C / ((i : ℝ) + 1)) * (∑ j ∈ t, 1 / ((j : ℝ) + 1)^2) := by rw [Finset.mul_sum]
    _ ≤ (C / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + 1)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      have sub : t ⊆ Finset.Ico (i+1) L := Finset.filter_subset _ _
      have hs := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j : ℕ => 1 / ((j : ℝ) + 1)^2) sub (fun _ _ _ => by positivity)
      have ht := telescoping_inv (i+1) L (Nat.succ_pos i)
      push_cast at ht
      exact hs.trans ht
    _ = _ := by rw [div_mul_div_comm, mul_one, pow_two]

private theorem near_offdiag_row (c : ℕ → ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (i L : ℕ) (hnear : ∀ i j, j < L → i < j → j+1 < 20*(i+1) →
      |c i j| ≤ B / ((i : ℝ) + 1)^2) :
    (∑ j ∈ (Finset.Ico (i+1) L).filter (fun j => j+1 < 20*(i+1)), |c i j|)
      ≤ 20 * B / ((i : ℝ) + 1) := by
  let t := (Finset.Ico (i+1) L).filter (fun j => j+1 < 20*(i+1))
  have hcard : t.card ≤ 20*(i+1) := by
    simpa only [Finset.card_range] using
      Finset.card_le_card (s := t) (t := Finset.range (20*(i+1))) (by
        intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        exact Finset.mem_range.mpr (by omega))
  calc
    _ ≤ ∑ _j ∈ t, B / ((i : ℝ) + 1)^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_filter.mp hj
      exact hnear i j (Finset.mem_Ico.mp hj'.1).2 (Finset.mem_Ico.mp hj'.1).1 hj'.2
    _ = (t.card : ℝ) * (B / ((i : ℝ) + 1)^2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (20 * ((i : ℝ) + 1)) * (B / ((i : ℝ) + 1)^2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = _ := by
      have h : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [h]

/-- Summing absolute covariances above the diagonal: the near contribution is harmonic,
and the far contribution is bounded independently of L. Indices i+1, j+1
stand for positive truncation lengths. -/
theorem sum_abs_offdiag_le (c : ℕ → ℕ → ℝ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (L : ℕ)
    (hnear : ∀ i j, j < L → i < j → j+1 < 20*(i+1) → |c i j| ≤ B / ((i : ℝ) + 1)^2)
    (hfar : ∀ i j, j < L → i < j → 20*(i+1) ≤ j+1 →
      |c i j| ≤ C / (((i : ℝ) + 1) * ((j : ℝ) + 1)^2)) :
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i+1) L, |c i j|)
      ≤ 20 * B * (1 + Real.log L) + 2*C := by
  have row i : (∑ j ∈ Finset.Ico (i+1) L, |c i j|) ≤
      20 * B / ((i : ℝ) + 1) + C / ((i : ℝ) + 1)^2 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => j+1 < 20*(i+1))]
    simp only [not_lt]
    exact add_le_add (near_offdiag_row c B hB i L hnear) (far_offdiag_row c C hC i L hfar)
  have hs : (∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)) ≤ 1 + Real.log L := by
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one, Rat.cast_add, Rat.cast_one, one_div] using harmonic_le_one_add_log L
  have hs2 : (∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)^2) ≤ 2 := by
    by_cases h : L = 0
    · simp [h]
    have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr h
    have ht := telescoping_inv 1 L (by decide)
    rw [Finset.sum_Ico_eq_sub _ hL] at ht
    norm_num at ht
    simpa only [one_div] using ht
  calc
    _ ≤ ∑ i ∈ Finset.range L, (20 * B / ((i : ℝ) + 1) + C / ((i : ℝ) + 1)^2) :=
      Finset.sum_le_sum (fun i _ => row i)
    _ = 20 * B * (∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)) +
        C * (∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)^2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_one_div, mul_one]
    _ ≤ 20 * B * (1 + Real.log L) + 2*C := by
      rw [mul_comm 2 C]
      exact add_le_add (mul_le_mul_of_nonneg_left hs (by positivity))
        (mul_le_mul_of_nonneg_left hs2 hC)

private theorem upper_tri (c : ℕ → ℕ → ℝ) (L : ℕ) :
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, if i < j then c i j else 0) =
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i+1) L, c i j) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.succ_le_iff, and_comm]

theorem symmetric_sum_eq (c : ℕ → ℕ → ℝ) (hc : ∀ i j, c i j = c j i) (L : ℕ) :
    (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, c i j) =
      (∑ i ∈ Finset.range L, c i i) +
        2 * (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i+1) L, c i j) := by
  have split (i j : ℕ) :
      c i j =
        (if i = j then c i i else 0) +
        (if i < j then c i j else 0) +
        (if j < i then c j i else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, ne_of_lt hij, not_lt_of_gt hij]
    · subst j
      simp
    · simp [hij, ne_of_gt hij, not_lt_of_gt hij, hc i j]
  have low :
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, if j < i then c j i else 0) =
        (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i+1) L, c i j) := by
    rw [Finset.sum_comm]
    exact upper_tri c L
  have diag :
      (∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, if i = j then c i i else 0) =
        (∑ i ∈ Finset.range L, c i i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => False.elim (h hi))]
    simp
  calc
    _ = ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        ((if i = j then c i i else 0) +
        (if i < j then c i j else 0) +
        (if j < i then c j i else 0)) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => split i j))
    _ = _ := by
      simp only [Finset.sum_add_distrib, diag, upper_tri c L, low]
      ring

section Weighted

variable {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ)

noncomputable def weightedMean (f : Ω → ℝ) : ℝ := ∑ x ∈ s, w x * f x

noncomputable def weightedCov (f g : Ω → ℝ) : ℝ :=
  weightedMean s w (fun x => (f x - weightedMean s w f) * (g x - weightedMean s w g))

/-- The diagonal plus twice the upper triangular covariance formula is exact
for finite weighted masked populations. No positivity or normalization is needed for the identity. -/
theorem weighted_var_sum_eq (f : ℕ → Ω → ℝ) (L : ℕ) :
    weightedCov s w (fun x => ∑ i ∈ Finset.range L, f i x)
      (fun x => ∑ i ∈ Finset.range L, f i x) =
      (∑ i ∈ Finset.range L, weightedCov s w (f i) (f i)) +
        2 * (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i+1) L, weightedCov s w (f i) (f j)) := by
  have sym i j : weightedCov s w (f i) (f j) = weightedCov s w (f j) (f i) := by
    unfold weightedCov
    congr 1
    funext x
    exact mul_comm _ _
  rw [← symmetric_sum_eq _ sym]
  have avg_sum :
      weightedMean s w (fun x => ∑ i ∈ Finset.range L, f i x) =
        (∑ i ∈ Finset.range L, weightedMean s w (f i)) := by
    unfold weightedMean
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  unfold weightedCov
  rw [avg_sum]
  simp_rw [← Finset.sum_sub_distrib (s := Finset.range L)]
  unfold weightedMean
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- Derive an explicit logarithmic variance bound from diagonal, near and far input bounds. -/
theorem weighted_var_sum_le (f : ℕ → Ω → ℝ) (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (L : ℕ)
    (hdiag : ∀ i < L, weightedCov s w (f i) (f i) ≤ A / ((i : ℝ) + 1))
    (hnear : ∀ i j, j < L → i < j → j+1 < 20*(i+1) →
      |weightedCov s w (f i) (f j)| ≤ B / ((i : ℝ) + 1)^2)
    (hfar : ∀ i j, j < L → i < j → 20*(i+1) ≤ j+1 →
      |weightedCov s w (f i) (f j)| ≤ C / (((i : ℝ) + 1) * ((j : ℝ) + 1)^2)) :
    weightedCov s w (fun x => ∑ i ∈ Finset.range L, f i x)
      (fun x => ∑ i ∈ Finset.range L, f i x) ≤
      (A + 40*B) * (1 + Real.log L) + 4*C := by
  rw [weighted_var_sum_eq]
  have hs : (∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)) ≤ 1 + Real.log L := by
    simpa only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one, Rat.cast_add, Rat.cast_one, one_div] using harmonic_le_one_add_log L
  have hd : (∑ i ∈ Finset.range L, weightedCov s w (f i) (f i)) ≤
      A * (1 + Real.log L) := by
    calc
      _ ≤ ∑ i ∈ Finset.range L, A / ((i : ℝ) + 1) :=
        Finset.sum_le_sum (fun i hi => hdiag i (Finset.mem_range.mp hi))
      _ = A * (∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)) := by
        simp only [Finset.mul_sum, mul_one_div, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hA
  have hoff : (∑ i ∈ Finset.range L, ∑ j ∈ Finset.Ico (i+1) L, weightedCov s w (f i) (f j)) ≤
      20*B * (1 + Real.log L) + 2*C := by
    refine le_trans ?_ (sum_abs_offdiag_le (fun i j => weightedCov s w (f i) (f j)) B C hB hC L hnear hfar)
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => le_abs_self _))
  calc
    _ ≤ A * (1 + Real.log L) + 2*(20*B * (1 + Real.log L) + 2*C) :=
      add_le_add hd (mul_le_mul_of_nonneg_left hoff (by norm_num))
    _ = _ := by ring


/-- The probability of an event for the finite weighted population. -/
noncomputable def indicator (E : Ω → Prop) (x : Ω) : ℝ := by
  classical
  exact if E x then 1 else 0

noncomputable def eventProb (E : Ω → Prop) : ℝ := weightedMean s w (indicator E)

theorem weightedCov_raw (hNorm : (∑ x ∈ s, w x) = 1) (f g : Ω → ℝ) :
    weightedCov s w f g =
      weightedMean s w (fun x => f x * g x) - weightedMean s w f * weightedMean s w g := by
  let m := weightedMean s w f
  let n := weightedMean s w g
  have eq1 : (∑ x ∈ s, w x * f x * n) = m * n := by
    rw [← Finset.sum_mul]
    rfl
  have eq2 : (∑ x ∈ s, w x * g x * m) = n * m := by
    rw [← Finset.sum_mul]
    rfl
  have eq3 : (∑ x ∈ s, w x * (m*n)) = m*n := by
    rw [← Finset.sum_mul, hNorm, one_mul]
  calc
    _ = ∑ x ∈ s, (w x * (f x * g x) - w x * f x * n - w x * g x * m + w x * (m*n)) := by
      unfold weightedCov weightedMean
      exact Finset.sum_congr rfl (fun x _ => by change w x * ((f x - m) * (g x - n)) = _; ring)
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, eq1, eq2, eq3]
      change (∑ x ∈ s, w x * (f x * g x)) - m*n - n*m + m*n =
        (∑ x ∈ s, w x * (f x * g x)) - m*n
      ring

theorem weighted_cov_indicator (hNorm : (∑ x ∈ s, w x) = 1) (E F : Ω → Prop) :
    weightedCov s w (indicator E) (indicator F) =
      eventProb s w (fun x => E x ∧ F x) - eventProb s w E * eventProb s w F := by
  classical
  have prod : (fun x => indicator E x * indicator F x) = indicator (fun x => E x ∧ F x) := by
    funext x
    by_cases hE : E x <;> by_cases hF : F x <;> simp [indicator,hE,hF]
  rw [weightedCov_raw s w hNorm, prod]
  rfl

theorem weighted_indicator_diagonal_le (hNorm : (∑ x ∈ s, w x) = 1) (E : Ω → Prop) :
    weightedCov s w (indicator E) (indicator E) ≤ eventProb s w E := by
  rw [weighted_cov_indicator s w hNorm]
  simp only [and_self]
  exact sub_le_self _ (mul_self_nonneg _)

/-- Ready to instantiate with the prime-suffix events and uniform weights on units:
the only remaining hypotheses are the single-length estimate and the two
centered joint-probability estimates. -/
theorem weighted_var_events_le (E : ℕ → Ω → Prop) (hNorm : (∑ x ∈ s, w x) = 1)
    (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (L : ℕ)
    (hprob : ∀ i < L, eventProb s w (E i) ≤ A / ((i : ℝ) + 1))
    (hnear : ∀ i j, j < L → i < j → j+1 < 20*(i+1) →
      |eventProb s w (fun x => E i x ∧ E j x) - eventProb s w (E i) * eventProb s w (E j)|
        ≤ B / ((i : ℝ) + 1)^2)
    (hfar : ∀ i j, j < L → i < j → 20*(i+1) ≤ j+1 →
      |eventProb s w (fun x => E i x ∧ E j x) - eventProb s w (E i) * eventProb s w (E j)|
        ≤ C / (((i : ℝ) + 1) * ((j : ℝ) + 1)^2)) :
    weightedCov s w (fun x => ∑ i ∈ Finset.range L, indicator (E i) x)
      (fun x => ∑ i ∈ Finset.range L, indicator (E i) x) ≤
      (A + 40*B) * (1 + Real.log L) + 4*C := by
  apply weighted_var_sum_le s w (fun i => indicator (E i)) A B C hA hB hC L
  · intro i hi
    exact (weighted_indicator_diagonal_le s w hNorm (E i)).trans (hprob i hi)
  · intro i j hj hij hn
    rw [weighted_cov_indicator s w hNorm]
    exact hnear i j hj hij hn
  · intro i j hj hij hf
    rw [weighted_cov_indicator s w hNorm]
    exact hfar i j hj hij hf


theorem uniform_weight_norm (h : s.Nonempty) :
    (∑ _x ∈ s, 1 / (s.card : ℝ)) = 1 := by
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr h).ne'
  simp [Finset.sum_const, nsmul_eq_mul, hc]

theorem weightedMean_uniform (f : Ω → ℝ) :
    weightedMean s (fun _ => 1 / (s.card : ℝ)) f =
      (∑ x ∈ s, f x) / (s.card : ℝ) := by
  unfold weightedMean
  rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_one_div]

theorem indicator_sum_eq_card_filter (E : Ω → Prop) [DecidablePred E] :
    ∑ x ∈ s, indicator E x = ((s.filter E).card : ℝ) := by
  calc
    _ = ∑ x ∈ s, if E x then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : E x <;> simp [indicator,h]
    _ = ∑ _x ∈ s.filter E, (1 : ℝ) := (Finset.sum_filter _ _).symm
    _ = _ := by simp

theorem eventProb_uniform_eq_card (E : Ω → Prop) [DecidablePred E] :
    eventProb s (fun _ => 1 / (s.card : ℝ)) E = ((s.filter E).card : ℝ) / s.card := by
  rw [eventProb, weightedMean_uniform, indicator_sum_eq_card_filter]


theorem weightedMean_indicator_sum (E : ℕ → Ω → Prop) (L : ℕ) :
    weightedMean s w (fun x => ∑ i ∈ Finset.range L, indicator (E i) x) =
      ∑ i ∈ Finset.range L, eventProb s w (E i) := by
  unfold eventProb weightedMean
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Summation step for the first moment: an error bounded by D/j² at
each positive length gives a uniform bounded error in the whole count. -/
theorem weighted_mean_events_log (E : ℕ → Ω → Prop) (c D : ℝ) (hD : 0 ≤ D)
    (L : ℕ) (hL : 0 < L)
    (happrox : ∀ i < L,
      |eventProb s w (E i) - c / ((i : ℝ) + 1)| ≤ D / ((i : ℝ) + 1)^2) :
    |weightedMean s w (fun x => ∑ i ∈ Finset.range L, indicator (E i) x) -
      c * Real.log L| ≤ |c| + 2 * D := by
  rw [weightedMean_indicator_sum]
  let H : ℝ := ∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)
  have heq : H = (harmonic L : ℝ) := by
    simp only [H, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one, Rat.cast_add, Rat.cast_one, one_div]
  have hln : Real.log L ≤ H := by
    rw [heq]
    apply le_trans _ (log_add_one_le_harmonic L)
    apply Real.log_le_log
    · exact_mod_cast hL
    · exact_mod_cast Nat.le_succ L
  have hn : H ≤ Real.log L + 1 := by rw [heq, add_comm]; exact harmonic_le_one_add_log L
  have hs2 : (∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)^2) ≤ 2 := by
    have ht := telescoping_inv 1 L (by decide)
    rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_of_lt hL)] at ht
    norm_num at ht
    simpa only [one_div] using ht
  have hrem : |∑ i ∈ Finset.range L, (eventProb s w (E i) - c / ((i : ℝ) + 1))| ≤ 2*D := by
    calc
      _ ≤ ∑ i ∈ Finset.range L, |eventProb s w (E i) - c / ((i : ℝ) + 1)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range L, D / ((i : ℝ) + 1)^2 :=
        Finset.sum_le_sum (fun i hi => happrox i (Finset.mem_range.mp hi))
      _ = D * (∑ i ∈ Finset.range L, 1 / ((i : ℝ) + 1)^2) := by
        simp only [Finset.mul_sum, mul_one_div, mul_one]
      _ ≤ _ := by rw [mul_comm 2 D]; exact mul_le_mul_of_nonneg_left hs2 hD
  have hc : |c * (H - Real.log L)| ≤ |c| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hln)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by linarith : H ≤ 1 + Real.log L)) (abs_nonneg c)
  have hsum : (∑ i ∈ Finset.range L, c / ((i : ℝ) + 1)) = c*H := by
    simp only [H, Finset.mul_sum, mul_one_div, mul_one]
  calc
    _ = |(∑ i ∈ Finset.range L, (eventProb s w (E i) - c / ((i : ℝ) + 1))) +
        c * (H - Real.log L)| := by
      rw [Finset.sum_sub_distrib, hsum]
      congr 1
      ring
    _ ≤ _ := (abs_add_le ..).trans (by linarith)


theorem eventProb_nonneg (hw : ∀ x ∈ s, 0 ≤ w x) (E : Ω → Prop) :
    0 ≤ eventProb s w E := by
  classical
  unfold eventProb weightedMean
  apply Finset.sum_nonneg
  intro x hx
  apply mul_nonneg (hw x hx)
  by_cases he : E x <;> simp [indicator,he]

/-- Convert the nearby *uncentered* pair estimate and the single-event
probability estimates into the centered bound required by the sum. -/
theorem event_cov_near_of_joint (hw : ∀ x ∈ s, 0 ≤ w x)
    (E F : Ω → Prop) (i j : ℕ) (hij : i ≤ j) (A B : ℝ) (hA : 0 ≤ A)
    (hE : eventProb s w E ≤ A / ((i : ℝ) + 1))
    (hF : eventProb s w F ≤ A / ((j : ℝ) + 1))
    (hjoint : eventProb s w (fun x => E x ∧ F x) ≤ B / ((i : ℝ) + 1)^2) :
    |eventProb s w (fun x => E x ∧ F x) - eventProb s w E * eventProb s w F| ≤
      (B + A^2) / ((i : ℝ) + 1)^2 := by
  have he := eventProb_nonneg s w hw E
  have hf := eventProb_nonneg s w hw F
  have hj := eventProb_nonneg s w hw (fun x => E x ∧ F x)
  have hc : (i : ℝ) + 1 ≤ (j : ℝ) + 1 :=
    by exact_mod_cast Nat.add_le_add_right hij 1
  have hFi : eventProb s w F ≤ A / ((i : ℝ) + 1) := by
    refine hF.trans ?_
    exact div_le_div_of_nonneg_left hA (by positivity) hc
  have hp : eventProb s w E * eventProb s w F ≤ A^2 / ((i : ℝ) + 1)^2 := by
    rw [pow_two A, pow_two ((i : ℝ) + 1), ← div_mul_div_comm]
    exact mul_le_mul hE hFi hf (by positivity)
  have ha : |eventProb s w (fun x => E x ∧ F x) - eventProb s w E * eventProb s w F| ≤
      |eventProb s w (fun x => E x ∧ F x)| + |eventProb s w E * eventProb s w F| := by
    simpa only [sub_eq_add_neg, abs_neg] using
      abs_add_le (eventProb s w (fun x => E x ∧ F x)) (-(eventProb s w E * eventProb s w F))
  rw [abs_of_nonneg hj, abs_of_nonneg (mul_nonneg he hf)] at ha
  exact ha.trans (by rw [add_div]; exact add_le_add hjoint hp)

end Weighted

#print axioms sum_abs_offdiag_le
#print axioms weighted_var_sum_eq
#print axioms weighted_var_sum_le
#print axioms weighted_var_events_le
#print axioms eventProb_uniform_eq_card
#print axioms weighted_mean_events_log
#print axioms event_cov_near_of_joint

end NexusCert.Conj19

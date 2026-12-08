import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact finite variance decomposition and an error bound for the
    two-stratum argument. No distribution result about primes is asserted. -/

namespace NexusCert.VarianceGlue

open scoped BigOperators

noncomputable def avg {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  (∑ i ∈ s, f i) / (s.card : ℝ)

noncomputable def var {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ℝ :=
  avg s (fun i => (f i - avg s f)^2)

theorem avg_mul_card {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) :
    avg s f * (s.card : ℝ) = ∑ i ∈ s, f i := by
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Finset.card_pos.mpr hs))
  exact div_mul_cancel₀ _ hc

theorem avg_filter_split {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (hs₁ : (s.filter p).Nonempty) (hs₀ : (s.filter fun i => ¬p i).Nonempty)
    (f : ι → ℝ) :
    avg s f =
      ((s.filter p).card / (s.card : ℝ)) * avg (s.filter p) f +
      (1 - (s.filter p).card / (s.card : ℝ)) * avg (s.filter fun i => ¬p i) f := by
  have hs : s.Nonempty := hs₁.mono (Finset.filter_subset _ _)
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hs)
  have hp : (s.filter p).card + (s.filter fun i => ¬p i).card = s.card :=
    Finset.card_filter_add_card_filter_not p
  have hp' : ((s.filter p).card : ℝ) + ((s.filter fun i => ¬p i).card : ℝ) = s.card := by
    exact_mod_cast hp
  have hweight :
      1 - ((s.filter p).card : ℝ) / (s.card : ℝ) =
        ((s.filter fun i => ¬p i).card : ℝ) / (s.card : ℝ) := by
    field_simp [hc]
    linarith
  rw [hweight]
  unfold avg
  rw [← Finset.sum_filter_add_sum_filter_not s p f]
  have hc₁ : ((s.filter p).card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hs₁)
  have hc₀ : ((s.filter fun i => ¬p i).card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hs₀)
  field_simp [hc, hc₀, hc₁]

theorem var_raw_moment {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) :
    var s f = avg s (fun i => (f i)^2) - (avg s f)^2 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Finset.card_pos.mpr hs)
  unfold var
  let m := avg s f
  change avg s (fun i => (f i - m)^2) = avg s (fun i => (f i)^2) - m^2
  have hx : ∑ i ∈ s, (f i - m)^2 =
      (∑ i ∈ s, (f i)^2) - (∑ i ∈ s, f i) * (2*m) + (s.card : ℝ) * m^2 := by
    calc
      _ = ∑ i ∈ s, ((f i)^2 - f i * (2*m) + m^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]
        simp only [Finset.sum_const, nsmul_eq_mul]
  change (∑ i ∈ s, (f i - m)^2) / ↑s.card =
    (∑ i ∈ s, (f i)^2) / ↑s.card - m^2
  rw [hx, ← avg_mul_card s f hs]
  change ((∑ i ∈ s, (f i)^2) - m * ↑s.card * (2*m) + ↑s.card * m^2) / ↑s.card =
    (∑ i ∈ s, (f i)^2) / ↑s.card - m^2
  field_simp [hc]
  ring

theorem variance_split {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (hs₁ : (s.filter p).Nonempty) (hs₀ : (s.filter fun i => ¬p i).Nonempty)
    (f : ι → ℝ) :
    let a : ℝ := (s.filter p).card / (s.card : ℝ)
    let s₁ := s.filter p
    let s₀ := s.filter fun i => ¬p i
    var s f = a * var s₁ f + (1-a) * var s₀ f +
      a * (1-a) * (avg s₁ f - avg s₀ f)^2 := by
  dsimp only
  have hs : s.Nonempty := hs₁.mono (Finset.filter_subset _ _)
  rw [var_raw_moment s f hs, var_raw_moment _ f hs₀, var_raw_moment _ f hs₁]
  rw [avg_filter_split s p hs₁ hs₀ (fun i => (f i)^2), avg_filter_split s p hs₁ hs₀ f]
  ring

theorem avg_range {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ avg s f ∧ avg s f ≤ 1 := by
  have hc : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  unfold avg
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i hi => (hf i hi).1) hc.le
  · apply (div_le_iff₀ hc).2
    simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using
      (Finset.sum_le_sum (s := s) (g := fun _ => (1 : ℝ)) fun i hi => (hf i hi).2)

theorem var_range {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ var s f ∧ var s f ≤ 1 := by
  have havg := avg_range s f hs hf
  have hsq : ∀ i ∈ s, 0 ≤ (f i - avg s f)^2 ∧ (f i - avg s f)^2 ≤ 1 := by
    intro i hi
    have habs : |f i - avg s f| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hf i hi).1, havg.2], by linarith [(hf i hi).2, havg.1]⟩
    exact ⟨sq_nonneg _, by nlinarith [sq_abs (f i - avg s f), abs_nonneg (f i - avg s f)]⟩
  exact avg_range s _ hs hsq

/-- The nonunit stratum, when its counter is binary, has the exact Bernoulli variance. -/
theorem binary_variance {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    var s f = avg s f * (1 - avg s f) := by
  have heq : avg s (fun i => (f i)^2) = avg s f := by
    unfold avg
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rcases hf i hi with h | h <;> simp [h]
  rw [var_raw_moment s f hs, heq]
  ring

/-! Here x stands for the logarithm of length. Keeping x abstract
allows the arithmetic to be reused in other settings. -/
theorem mixture_error (a k x m₁ m₀ v₁ v₀ C D : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : 1 ≤ x)
    (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (hm₁ : |m₁ - k*x| ≤ C) (hm₀ : 0 ≤ m₀ ∧ m₀ ≤ 1)
    (hv₁ : 0 ≤ v₁ ∧ v₁ ≤ D*x) (hv₀ : 0 ≤ v₀ ∧ v₀ ≤ 1) :
    |a*v₁ + (1-a)*v₀ + a*(1-a)*(m₁-m₀)^2 - a*(1-a)*k^2*x^2| ≤
      (D + 1 + 2 * |k| * (C+1) + (C+1)^2)*x := by
  let r := (m₁ - k*x) - m₀
  have hA : 0 ≤ a*(1-a) := mul_nonneg ha (by linarith)
  have hA' : a*(1-a) ≤ 1 := by nlinarith
  have hx' : 0 ≤ x := by linarith
  have hr : |r| ≤ C+1 := by
    calc
      |r| = |(m₁ - k*x) + -m₀| := by simp only [r, sub_eq_add_neg]
      _ ≤ |m₁ - k*x| + |-m₀| := abs_add_le _ _
      _ ≤ C+1 := by rw [abs_neg, abs_of_nonneg hm₀.1]; linarith [hm₀.2]
  have hr2 : r^2 ≤ (C+1)^2 := by
    nlinarith [sq_abs r, abs_nonneg r, mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ C+1+|r| by positivity)]
  have heq : a*v₁ + (1-a)*v₀ + a*(1-a)*(m₁-m₀)^2 - a*(1-a)*k^2*x^2 =
      a*v₁ + (1-a)*v₀ + a*(1-a)*(2*k*x*r + r^2) := by
    dsimp [r]
    ring
  have hlin : |2*k*x*r| ≤ (2 * |k| * (C+1))*x := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hx']
    calc
      2 * |k| * x * |r| ≤ 2 * |k| * x * (C+1) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  have hv : a*v₁ + (1-a)*v₀ ≤ D*x + 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') hv₁.1, mul_nonneg ha hv₀.1,
      mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hv₀.2)]
  have hw : |2*k*x*r + r^2| ≤ 2 * |k| * (C+1)*x + (C+1)^2 := by
    calc
      _ ≤ |2*k*x*r| + |r^2| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg r)]; linarith
  rw [heq]
  calc
    _ ≤ |a*v₁ + (1-a)*v₀| + |a*(1-a)*(2*k*x*r+r^2)| := abs_add_le _ _
    _ ≤ (D*x+1) + (2 * |k| * (C+1)*x + (C+1)^2) := by
      rw [abs_of_nonneg (add_nonneg (mul_nonneg ha hv₁.1) (mul_nonneg (by linarith) hv₀.1)),
          abs_mul, abs_of_nonneg hA]
      linarith [mul_le_of_le_one_left (abs_nonneg (2*k*x*r+r^2)) hA']
    _ ≤ _ := by
      nlinarith [mul_nonneg (sq_nonneg (C+1)) (sub_nonneg.mpr hx)]

theorem between_coefficient (a k : ℝ) (ha : a ≠ 0) :
    a * (1-a) * (k/a)^2 = k^2 * (1/a - 1) := by
  field_simp [ha]

#print axioms avg_filter_split
#print axioms variance_split
#print axioms avg_range
#print axioms var_range
#print axioms binary_variance
#print axioms mixture_error
#print axioms between_coefficient

end NexusCert.VarianceGlue

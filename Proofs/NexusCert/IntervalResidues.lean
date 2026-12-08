import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace NexusCert.Conj19

open scoped BigOperators

private theorem index_in_residue_interval (X d a t : ℕ) (hd : 0 < d) (ha : a < d) :
    a + d*t < X ↔ t < X/d + (if a < X%d then 1 else 0) := by
  let q := X/d
  let r := X%d
  have hx : X = r+d*q := (Nat.mod_add_div X d).symm
  have hr : r < d := Nat.mod_lt _ hd
  change a+d*t < X ↔ t < q + (if a < r then 1 else 0)
  rcases Nat.lt_trichotomy t q with ht | hq | ht
  · have hlt : a+d*t < X := by
      calc
        _ < d+d*t := Nat.add_lt_add_iff_right.mpr ha
        _ = d*(t+1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ d*q := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht)
        _ ≤ X := by rw [hx]; exact Nat.le_add_left _ _
    have hb : t < q + (if a < r then 1 else 0) := by omega
    exact iff_of_true hlt hb
  · subst t
    have H : a+d*q < X ↔ a < r := by rw [hx, Nat.add_lt_add_iff_right]
    rw [H]
    by_cases h : a < r <;> simp [h]
  · have hlt : X < a+d*t := by
      calc
        X = r+d*q := hx
        _ < d+d*q := Nat.add_lt_add_iff_right.mpr hr
        _ = d*(q+1) := by rw [Nat.mul_succ, Nat.add_comm]
        _ ≤ d*t := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht)
        _ ≤ a+d*t := Nat.le_add_left _ _
    have hbound : (if a < r then (1:ℕ) else 0) ≤ 1 := by split <;> omega
    have hb : ¬t < q + (if a < r then 1 else 0) :=
      Nat.not_lt.mpr ((Nat.add_le_add_left hbound q).trans (Nat.succ_le_of_lt ht))
    exact iff_of_false (Nat.not_lt.mpr hlt.le) hb

theorem interval_residue_card (X d a : ℕ) (hd : 0 < d) (ha : a < d) :
    ((Finset.range X).filter (fun n => n%d = a)).card =
      X/d + (if a < X%d then 1 else 0) := by
  rw [← Finset.card_range (X/d + (if a < X%d then 1 else 0))]
  apply Finset.card_bij (fun n _ => n/d)
  · intro n hn
    obtain ⟨hl,hm⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_range.mpr ((index_in_residue_interval X d a (n/d) hd ha).mp ?_)
    rw [← hm,Nat.mod_add_div]
    exact Finset.mem_range.mp hl
  · intro n hn m hm he
    have en := (Finset.mem_filter.mp hn).2
    have em := (Finset.mem_filter.mp hm).2
    calc
      n = n%d+d*(n/d) := (Nat.mod_add_div n d).symm
      _ = m%d+d*(m/d) := by rw [en,em,he]
      _ = m := Nat.mod_add_div m d
  · intro t ht
    refine ⟨a+d*t,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((index_in_residue_interval X d a t hd ha).mpr (Finset.mem_range.mp ht)),?_⟩,?_⟩
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    · rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt ha, zero_add]

theorem interval_residue_set_card (X d : ℕ) (R : Finset ℕ) (hd : 0 < d)
    (hR : ∀ a ∈ R, a < d) :
    ((Finset.range X).filter (fun n => n%d ∈ R)).card =
      R.card*(X/d) + (R.filter (fun a => a < X%d)).card := by
  have hf (a : ℕ) (ha : a ∈ R) :
      (((Finset.range X).filter (fun n => n%d ∈ R)).filter (fun n => n%d = a)) =
        (Finset.range X).filter (fun n => n%d = a) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · exact fun ⟨H, e⟩ => ⟨H.1,e⟩
    · exact fun ⟨h,e⟩ => ⟨⟨h,by simpa only [e] using ha⟩,e⟩
  have HS := Finset.card_eq_sum_card_fiberwise
    (f := fun n => n%d) (t := R) (s := (Finset.range X).filter (fun n => n%d ∈ R))
    (fun n hn => (Finset.mem_filter.mp hn).2)
  calc
    _ = ∑ a ∈ R, (X/d + (if a < X%d then 1 else 0)) := by
      rw [HS]
      apply Finset.sum_congr rfl
      intro a ha
      rw [hf a ha, interval_residue_card X d a hd (hR a ha)]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl), ← Finset.sum_filter]
      simp

theorem interval_residue_set_remainder (X d : ℕ) (R : Finset ℕ) (hd : 0 < d)
    (hR : ∀ a ∈ R, a < d) :
    |(((Finset.range X).filter (fun n => n%d ∈ R)).card : ℝ) -
        (R.card : ℝ)*((X : ℝ)/(d : ℝ))| ≤ R.card := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hx : ((X : ℝ)/(d : ℝ)) = ((X/d : ℕ) : ℝ) + ((X%d : ℕ) : ℝ)/(d : ℝ) := by
    apply (div_eq_iff hd'.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hd'.ne', mul_comm, ← Nat.cast_mul, ← Nat.cast_add]
    exact_mod_cast (show X = d*(X/d)+X%d by simpa only [Nat.add_comm] using (Nat.mod_add_div X d).symm)
  rw [interval_residue_set_card X d R hd hR, Nat.cast_add, Nat.cast_mul, hx, mul_add]
  set E : ℝ := ((R.filter (fun a => a < X%d)).card : ℝ)
  set T : ℝ := (R.card : ℝ)*((X%d : ℕ) : ℝ)/(d : ℝ)
  have he : 0 ≤ E ∧ E ≤ R.card :=
    ⟨by positivity,by dsimp only [E]; exact_mod_cast (Finset.card_filter_le R (fun a => a < X%d))⟩
  have hrem : ((X%d : ℕ) : ℝ)/(d : ℝ) ≤ 1 :=
    (div_le_one hd').mpr (by exact_mod_cast (Nat.mod_lt X hd).le)
  have ht : 0 ≤ T ∧ T ≤ R.card := by
    refine ⟨by positivity,?_⟩
    dsimp [T]
    rw [mul_div_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrem (by positivity : 0 ≤ (R.card : ℝ))
  have hEq : (R.card : ℝ)*((X/d : ℕ):ℝ)+E -
      ((R.card : ℝ)*((X/d : ℕ):ℝ)+(R.card : ℝ)*(((X%d : ℕ):ℝ)/(d:ℝ))) = E-T := by
    dsimp only [T]
    ring
  rw [hEq]
  exact abs_le.mpr ⟨by linarith [he.1,ht.2],by linarith [he.2,ht.1]⟩

theorem interval_zmod_remainder (X d : ℕ) [NeZero d] (R : Finset (ZMod d)) :
    |(((Finset.range X).filter (fun n : ℕ => (n : ZMod d) ∈ R)).card : ℝ) -
        (R.card : ℝ)*((X : ℝ)/(d : ℝ))| ≤ R.card := by
  classical
  have E : ((Finset.range X).filter (fun n : ℕ => (n : ZMod d) ∈ R)) =
       (Finset.range X).filter (fun n => n%d ∈ R.image ZMod.val) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · exact fun H => ⟨H.1, (n : ZMod d), H.2, ZMod.val_natCast d n⟩
    · rintro ⟨hn,x,hx,he⟩
      exact ⟨hn,(ZMod.val_injective d (he.trans (ZMod.val_natCast d n).symm)) ▸ hx⟩
  have H := interval_residue_set_remainder X d (R.image ZMod.val) (Nat.pos_of_ne_zero (NeZero.ne d))
    (fun a ha => by obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha; exact ZMod.val_lt z)
  rw [Finset.card_image_of_injective _ (ZMod.val_injective d)] at H
  rwa [E]

#print axioms interval_residue_card
#print axioms interval_residue_set_card
#print axioms interval_zmod_remainder

end NexusCert.Conj19

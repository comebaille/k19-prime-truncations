import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
Quantitative removal of proper prime powers, uniformly for an arbitrary finite
subset of [0,x]. The proof uses a finite covering by (base, exponent) pairs,
not a new analytic premise.
-/
open scoped BigOperators ArithmeticFunction
open ArithmeticFunction
namespace NexusFormalisation.Jalon2

def properPrimePowers (s : Finset ℕ) : Finset ℕ :=
  s.filter (fun n => IsPrimePow n ∧ ¬ n.Prime)

theorem properPrimePowers_card_le {s : Finset ℕ} {x : ℕ}
    (hs : ∀ n ∈ s, n ≤ x) :
    (properPrimePowers s).card ≤ (x.sqrt + 1) * (Nat.log 2 x + 1) := by
  let R := (Finset.range (x.sqrt + 1)) ×ˢ (Finset.range (Nat.log 2 x + 1))
  have sub : properPrimePowers s ⊆ R.image (fun (t : ℕ × ℕ) => t.1 ^ t.2) := by
    intro n hn
    obtain ⟨hns, hnpp, hnnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨p,k,hp,hk,heq⟩ := (isPrimePow_nat_iff n).mp hnpp
    have hk2 : 2 ≤ k := by
      by_contra! h
      have hk1 : k = 1 := by omega
      exact hnnp (by simpa [hk1, ← heq] using hp)
    have hpx : p^k ≤ x := heq ▸ hs n hns
    have hp2 : 2 ≤ p := hp.two_le
    have hpbound : p ≤ x.sqrt := Nat.le_sqrt'.mpr
      ((Nat.pow_le_pow_right hp.pos hk2).trans hpx)
    have hkbound : k ≤ Nat.log 2 x :=
      Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left hp2 k).trans hpx)
    apply Finset.mem_image.mpr
    refine ⟨(p,k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩, heq⟩
  calc
    (properPrimePowers s).card ≤ (R.image (fun (t : ℕ × ℕ) => t.1 ^ t.2)).card :=
      Finset.card_le_card sub
    _ ≤ R.card := Finset.card_image_le
    _ = _ := by simp [R]

noncomputable def psiMass (s : Finset ℕ) : ℝ := ∑ n ∈ s, vonMangoldt n
noncomputable def thetaMass (s : Finset ℕ) : ℝ :=
  ∑ p ∈ s.filter Nat.Prime, Real.log (p : ℝ)

theorem psi_sub_theta_eq (s : Finset ℕ) :
    psiMass s - thetaMass s = ∑ n ∈ properPrimePowers s, vonMangoldt n := by
  unfold psiMass thetaMass properPrimePowers
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  · by_cases hpp : IsPrimePow n
    · simp [hp,hpp]
    · simp [hp,hpp, vonMangoldt_eq_zero_iff.mpr hpp]

theorem psi_sub_theta_nonneg (s : Finset ℕ) : 0 ≤ psiMass s - thetaMass s := by
  rw [psi_sub_theta_eq]
  exact Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)

theorem psi_sub_theta_le {s : Finset ℕ} {x : ℕ}
    (hs : ∀ n ∈ s, n ≤ x) :
    psiMass s - thetaMass s ≤
      ((x.sqrt + 1 : ℕ) : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log (x : ℝ) := by
  rw [psi_sub_theta_eq]
  have hcount : ((properPrimePowers s).card : ℝ) ≤
      ((x.sqrt + 1 : ℕ) : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) := by
    exact_mod_cast properPrimePowers_card_le hs
  calc
    _ ≤ ∑ _n ∈ properPrimePowers s, Real.log (x : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hns, hnpp, -⟩ := Finset.mem_filter.mp hn
      obtain ⟨p,k,hp,hk,heq⟩ := (isPrimePow_nat_iff n).mp hnpp
      have hnpos : 0 < (n : ℝ) := by
        have hnpos : 0 < n := heq ▸ Nat.pow_pos hp.pos
        exact_mod_cast hnpos
      exact vonMangoldt_le_log.trans (Real.log_le_log hnpos (by exact_mod_cast hs n hns))
    _ = ((properPrimePowers s).card : ℝ) * Real.log (x : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount (Real.log_natCast_nonneg x)

#print axioms properPrimePowers_card_le
#print axioms psi_sub_theta_eq
#print axioms psi_sub_theta_nonneg
#print axioms psi_sub_theta_le

end NexusFormalisation.Jalon2

import NexusCert.NearShift
import NexusCert.BoundedLambda
import NexusCert.IntervalResidues
import NexusCert.SuffixSieveCells
import NexusCert.FiniteSieveUpper
import Mathlib.Data.Nat.GCD.BigOperators

namespace NexusCert.Conj19

open scoped BigOperators
open NexusSuffixAudit

def squarefreeModulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def localPairRoots (h p : ℕ) : ℕ := if p ∣ h then 1 else 2

def allowedSievePrimes (z : ℕ) : Finset ℕ := (Finset.Icc 3 z).filter Nat.Prime

noncomputable def pairDensity (P : Finset ℕ) (h p : ℕ) : ℝ :=
  if p ∈ P then (localPairRoots h p : ℝ)/(p : ℝ) else 1/2

def pairBad (P : Finset ℕ) (h p r : ℕ) : Prop :=
  p ∈ P ∧ p ∣ r*(r+h)

def pairSieveFamily (P : Finset ℕ) (D : ℕ) : Finset (Finset ℕ) :=
  P.powerset.filter (fun S => squarefreeModulus S ≤ D)

theorem sieve_modulus_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < squarefreeModulus S := by
  exact Finset.prod_pos fun p hp => (hS p hp).pos

private theorem sieve_modulus_mul (p : ℕ) (S : Finset ℕ) (hp : p.Prime)
    (hS : ∀ r ∈ S, r.Prime) (hpS : p ∉ S) :
    p.Coprime (squarefreeModulus S) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro r hr
  apply hp.coprime_iff_not_dvd.mpr
  intro hpr
  have he := (Nat.prime_dvd_prime_iff_eq hp (hS r hr)).mp hpr
  exact hpS (he ▸ hr)

theorem sieve_modulus_dvd_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    squarefreeModulus S ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp [squarefreeModulus]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (by simp)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hpT := sieve_modulus_mul p S hp hS' hpS
    have H : squarefreeModulus (insert p S) = p * squarefreeModulus S := by
      simp [squarefreeModulus,hpS]
    rw [H]
    constructor
    · intro hd r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact (dvd_mul_right _ _).trans hd
      · exact ((ih hS').mp ((dvd_mul_left _ _).trans hd)) r hr
    · intro hh
      exact hpT.mul_dvd_of_dvd_of_dvd (hh p (Finset.mem_insert_self _ _))
        ((ih hS').mpr (fun r hr => hh r (Finset.mem_insert_of_mem hr)))

theorem sieve_modulus_primeFactors (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (squarefreeModulus S).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [squarefreeModulus]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (by simp)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [show squarefreeModulus (insert p S) = p * squarefreeModulus S by simp [squarefreeModulus,hpS],
      Nat.primeFactors_mul hp.ne_zero (sieve_modulus_pos S hS').ne', hp.primeFactors, ih hS']
    ext r
    simp

private theorem pair_nat_zmod (m h x : ℕ) [NeZero m] :
    (x : ZMod m) ∈ productRoots m 0 1 h ↔ m ∣ x*(x+h) := by
  simp only [productRoots,Finset.mem_filter,Finset.mem_univ,true_and,Nat.cast_zero,Nat.cast_one,one_mul,zero_add]
  rw [← Nat.cast_add, ← Nat.cast_mul,ZMod.natCast_eq_zero_iff]

theorem plain_root_count_prime (p h : ℕ) [pp : Fact p.Prime] :
    (productRoots p 0 1 h).card = localPairRoots h p := by
  have hEq : productRoots p 0 1 h = roots (0 : ZMod p) (↑(1 : (ZMod p)ˣ)) (h : ZMod p) := by
    ext x
    obtain ⟨r,rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [pair_nat_zmod]
    simp only [roots,Finset.mem_filter,Finset.mem_univ,true_and,Units.val_one,one_mul,zero_add,
      ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact pp.out.dvd_mul
  rw [hEq,root_count_unit,localPairRoots]
  simp only [ZMod.natCast_eq_zero_iff]

theorem plain_root_count_squarefree (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (h : ℕ) :
    productCount (squarefreeModulus S) 0 1 h = ∏ p ∈ S, localPairRoots h p := by
  induction S using Finset.induction_on with
  | empty => simp only [squarefreeModulus,Finset.prod_empty,product_count_one]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self _ _)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    letI : Fact p.Prime := ⟨hp⟩
    rw [show squarefreeModulus (insert p S) = p * squarefreeModulus S by simp [squarefreeModulus,hpS],
      product_count_multiplicative _ _ _ _ _ hp.ne_zero (sieve_modulus_pos S hS').ne'
        (sieve_modulus_mul p S hp hS' hpS),
      ih hS',product_count_ne_zero,plain_root_count_prime,Finset.prod_insert hpS]

theorem pairDensity_interior (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p) (h : ℕ) (p : ℕ) :
    0 < pairDensity P h p ∧ pairDensity P h p < 1 := by
  unfold pairDensity
  by_cases hp : p ∈ P
  · rw [if_pos hp]
    have hpl : (3:ℝ) ≤ p := by exact_mod_cast hP p hp
    have hd : (0:ℝ) < p := by linarith
    have hlocal : 0 < (localPairRoots h p : ℝ) ∧ (localPairRoots h p : ℝ) ≤ 2 := by
      unfold localPairRoots
      split <;> norm_num
    exact ⟨div_pos hlocal.1 hd,(div_lt_one hd).mpr (by linarith [hlocal.2])⟩
  · rw [if_neg hp]
    norm_num

theorem pairDensity_product (P S : Finset ℕ) (hPS : S ⊆ P) (h : ℕ) :
    (NexusCert.SelbergSquare.multDensity (pairDensity P h) S) =
      (∏ p ∈ S, (localPairRoots h p : ℝ)) / (squarefreeModulus S : ℝ) := by
  unfold NexusCert.SelbergSquare.multDensity squarefreeModulus
  rw [Nat.cast_prod,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun p hp => if_pos (hPS hp)

theorem shift_intersection_remainder (X h : ℕ) (P S : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hPS : S ⊆ P) :
    |(∑ r ∈ Finset.range X, NexusCert.FiniteSieveUpper.hit (pairBad P h) S r) -
      (X : ℝ) * NexusCert.SelbergSquare.multDensity (pairDensity P h) S| ≤
        (∏ p ∈ S, (localPairRoots h p : ℝ)) := by
  classical
  have hS : ∀ p ∈ S, p.Prime := fun p hp => hP p (hPS hp)
  let d := squarefreeModulus S
  letI : NeZero d := ⟨(sieve_modulus_pos S hS).ne'⟩
  let R := productRoots d 0 1 h
  have eqcrt (r : ℕ) : (∀ p ∈ S, pairBad P h p r) ↔ (r : ZMod d) ∈ R := by
    have eq1 : (∀ p ∈ S, pairBad P h p r) ↔ (∀ p ∈ S, p ∣ r*(r+h)) := by
      constructor
      · exact fun H p hp => (H p hp).2
      · exact fun H p hp => ⟨hPS hp,H p hp⟩
    exact eq1.trans ((sieve_modulus_dvd_iff S hS _).symm.trans (pair_nat_zmod d h r).symm)
  have heq : (∑ r ∈ Finset.range X, NexusCert.FiniteSieveUpper.hit (pairBad P h) S r) =
          (((Finset.range X).filter (fun r : ℕ => (r : ZMod d) ∈ R)).card : ℝ) := by
    unfold NexusCert.FiniteSieveUpper.hit
    simp_rw [eqcrt]
    rw [← Finset.sum_filter]
    simp
  have hc : (R.card : ℝ) = ∏ p ∈ S, (localPairRoots h p : ℝ) := by
    exact_mod_cast (show R.card = ∏ p ∈ S, localPairRoots h p by
      rw [← product_count_ne_zero d 0 1 h]
      exact plain_root_count_squarefree S hS h)
  have H := interval_zmod_remainder X d R
  rw [hc] at H
  rw [heq,pairDensity_product P S hPS h]
  convert H using 2
  ring

#print axioms sieve_modulus_dvd_iff
#print axioms sieve_modulus_primeFactors
#print axioms plain_root_count_squarefree
#print axioms shift_intersection_remainder

end NexusCert.Conj19

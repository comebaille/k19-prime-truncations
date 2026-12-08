import NexusCert.PairSieveCRT

namespace NexusCert.FiniteSieveUpper

open scoped BigOperators
open NexusCert.SelbergSquare

/-- Finite Selberg upper bound with an explicit uniform remainder per intersection. -/
theorem card_clean_le_selberg_err {P X : Type*} [DecidableEq P]
    (s : Finset X) (D : Finset (Finset P)) (bad : P → X → Prop)
    (g : P → ℝ) (he : ∅ ∈ D)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D)
    (hg : ∀ p, 0 < g p ∧ g p < 1)
    (R : ℝ)
    (hR : ∀ d ∈ D, ∀ e ∈ D,
      |(∑ x ∈ s, hit bad (d ∪ e) x) - (s.card : ℝ)*multDensity g (d ∪ e)| ≤ R) :
    ((clean s bad).card : ℝ) ≤
      (s.card : ℝ)/(∑ r ∈ D, (sieveWeight g r)⁻¹) + ((D.card : ℝ)^2)*R := by
  let w := canonicalLambda D g
  let G := ∑ r ∈ D, (sieveWeight g r)⁻¹
  have H := canonicalLambda_optimal D g hD ⟨∅,he⟩ (fun p => (hg p).1) (fun p => (hg p).2)
  have hw (d : Finset P) : |w d| ≤ 1 :=
    canonicalLambda_abs_le_one D g hD ⟨∅,he⟩ (fun p => (hg p).1) (fun p => (hg p).2) d
  refine (card_clean_le_weighted_intersections s D bad w he H.1).trans ?_
  have hmain :
      (∑ d ∈ D, ∑ e ∈ D, (s.card : ℝ)*(w d*w e*multDensity g (d ∪ e))) =
        (s.card : ℝ)*(∑ d ∈ D, ∑ e ∈ D, w d*w e*multDensity g (d ∪ e)) := by
    simp only [Finset.mul_sum]
  have hsumR : (∑ _d ∈ D, ∑ _e ∈ D, R) = (D.card : ℝ)^2 * R := by
    simp only [Finset.sum_const,nsmul_eq_mul]
    ring
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((s.card : ℝ)*(w d*w e*multDensity g (d ∪ e)) + R) := by
      apply Finset.sum_le_sum
      intro d hd
      apply Finset.sum_le_sum
      intro e he
      let f := ∑ x ∈ s, hit bad (d ∪ e) x
      let k := (s.card : ℝ)*multDensity g (d ∪ e)
      have hd' : |w d*w e| ≤ 1 := by
        rw [abs_mul]
        simpa only [one_mul] using mul_le_mul (hw d) (hw e) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      have hA : |w d*w e*(f-k)| ≤ R := by
        rw [abs_mul]
        exact ((mul_le_mul_of_nonneg_right hd' (abs_nonneg _))).trans (by simpa using hR d hd e he)
      have hB := (le_abs_self (w d*w e*(f-k))).trans hA
      change w d*w e*f ≤ (s.card:ℝ)*(w d*w e*multDensity g (d∪e))+R
      dsimp [k] at hB
      linarith only [hB]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hmain,hsumR,H.2,div_eq_mul_inv]

#print axioms card_clean_le_selberg_err

end NexusCert.FiniteSieveUpper

namespace NexusCert.Conj19

open scoped BigOperators
open NexusCert.SelbergSquare NexusCert.FiniteSieveUpper

noncomputable def pairSieveG (z h L : ℕ) : ℝ :=
  ∑ r ∈ pairSieveFamily (allowedSievePrimes z) L, (sieveWeight (pairDensity (allowedSievePrimes z) h) r)⁻¹

theorem pairSieveFamily_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (L : ℕ) :
    (pairSieveFamily P L).card ≤ L := by
  have hcard : (Finset.Icc 1 L).card = L := by simp
  refine le_trans (Finset.card_le_card_of_injOn (t := Finset.Icc 1 L) squarefreeModulus ?_ ?_) hcard.le
  · intro s hs
    have H := Finset.mem_filter.mp hs
    have hS : ∀ p ∈ s, p.Prime := fun p hp => hP p ((Finset.mem_powerset.mp H.1) hp)
    exact Finset.mem_Icc.mpr ⟨sieve_modulus_pos s hS,H.2⟩
  · intro s hs t ht he
    have hS : ∀ p ∈ s, p.Prime := fun p hp => hP p ((Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1) hp)
    have hT : ∀ p ∈ t, p.Prime := fun p hp => hP p ((Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1) hp)
    exact (sieve_modulus_primeFactors s hS).symm.trans ((congrArg Nat.primeFactors he).trans (sieve_modulus_primeFactors t hT))

theorem pairSieveFamily_downward {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {L : ℕ}
    {d r : Finset ℕ} (hd : d ∈ pairSieveFamily P L) (hr : r ⊆ d) :
    r ∈ pairSieveFamily P L := by
  have H := Finset.mem_filter.mp hd
  have hdP : d ⊆ P := Finset.mem_powerset.mp H.1
  have hpos := sieve_modulus_pos d (fun p hp => hP p (hdP hp))
  have hdvd : squarefreeModulus r ∣ squarefreeModulus d := Finset.prod_dvd_prod_of_subset _ _ id hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hr.trans hdP),(Nat.le_of_dvd hpos hdvd).trans H.2⟩

theorem pairSieveFamily_empty (P : Finset ℕ) {L : ℕ} (hL : 1 ≤ L) :
    ∅ ∈ pairSieveFamily P L := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simpa [squarefreeModulus] using hL⟩

private theorem pair_root_error_le_modulus (P U : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p) (hU : U ⊆ P) (h : ℕ) :
    (∏ p ∈ U, (localPairRoots h p : ℝ)) ≤ (squarefreeModulus U : ℝ) := by
  unfold squarefreeModulus
  rw [Nat.cast_prod]
  apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg _)
  intro p hp
  have hb : (3:ℝ) ≤ p := by exact_mod_cast hP p (hU hp)
  unfold localPairRoots
  split <;> push_cast <;> linarith

private theorem pair_union_modulus_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    {d e : Finset ℕ} {L : ℕ} (hd : d ∈ pairSieveFamily P L) (he : e ∈ pairSieveFamily P L) :
    squarefreeModulus (d∪e) ≤ L^2 := by
  have D := Finset.mem_filter.mp hd
  have E := Finset.mem_filter.mp he
  have hpI : 1 ≤ squarefreeModulus (d∩e) :=
    sieve_modulus_pos (d∩e) (fun p hx => hp p (Finset.mem_powerset.mp D.1 ((Finset.mem_inter.mp hx).1)))
  calc
    _ ≤ squarefreeModulus (d∪e) * squarefreeModulus (d∩e) := by
      simpa only [mul_one] using Nat.mul_le_mul_left (squarefreeModulus (d∪e)) hpI
    _ = squarefreeModulus d * squarefreeModulus e := by
      unfold squarefreeModulus
      rw [Finset.prod_union_inter]
    _ ≤ _ := by simpa only [pow_two] using Nat.mul_le_mul D.2 E.2

-- Purely arithmetic attachment of the finite sieve to actual primes, not to prime powers.
theorem pair_exception_le (X h z : ℕ) :
    ((shiftedPrimes X h).card : ℝ) ≤
      ((clean (Finset.range X) (pairBad (allowedSievePrimes z) h)).card : ℝ) + (z : ℝ)+1 := by
  classical
  let S := shiftedPrimes X h
  let good := S.filter (fun r => z < r)
  let small := S.filter (fun r => ¬z < r)
  have hcard : good.card + small.card = S.card :=
    Finset.card_filter_add_card_filter_not (s:=S) (fun r=>z<r)
  have hsmall : small ⊆ Finset.range (z+1) := by
    intro r hr
    exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega)
  have hgood : good ⊆ clean (Finset.range X) (pairBad (allowedSievePrimes z) h) := by
    intro r hr
    have R := Finset.mem_filter.mp hr
    have e := Finset.mem_filter.mp R.1
    have rp : r.Prime := e.2.1
    have rhp : (r+h).Prime := e.2.2
    refine Finset.mem_filter.mpr ⟨e.1,?_⟩
    intro p hp
    have P := Finset.mem_filter.mp hp.1
    have hd := P.2.dvd_mul.mp hp.2
    rcases hd with hd | hd
    · have eq := (rp.eq_one_or_self_of_dvd p hd).resolve_left P.2.ne_one
      have leZ := (Finset.mem_Icc.mp P.1).2
      omega
    · have eq := (rhp.eq_one_or_self_of_dvd p hd).resolve_left P.2.ne_one
      have leZ := (Finset.mem_Icc.mp P.1).2
      omega
  have Hsmall := Finset.card_le_card hsmall
  simp only [Finset.card_range] at Hsmall
  have Hgood := Finset.card_le_card hgood
  have H : S.card ≤ (clean (Finset.range X) (pairBad (allowedSievePrimes z) h)).card + z+1 := by omega
  exact_mod_cast H

/-- The arithmetic pair sieve before optimization in the sifting level.
The main term is X/G and the explicit elementary remainder is L⁴+z+1. -/
theorem pairSieve_finite_bound (X h z L : ℕ) (hL : 1 ≤ L) :
    ((shiftedPrimes X h).card : ℝ) ≤ (X : ℝ)/pairSieveG z h L + (L : ℝ)^4 + (z : ℝ)+1 := by
  let P := allowedSievePrimes z
  let D := pairSieveFamily P L
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hP' : ∀ p ∈ P, 3 ≤ p := fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  have H := card_clean_le_selberg_err (Finset.range X) D (pairBad P h) (pairDensity P h)
    (pairSieveFamily_empty P hL) (pairSieveFamily_downward hP) (pairDensity_interior P hP' h)
    ((L : ℝ)^2) (by
      intro d hd e he
      have hdP := Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1
      have heP := Finset.mem_powerset.mp (Finset.mem_filter.mp he).1
      have hu := Finset.union_subset hdP heP
      rw [Finset.card_range]
      exact (shift_intersection_remainder X h P (d∪e) hP hu).trans (
        (pair_root_error_le_modulus P (d∪e) hP' hu h).trans (by exact_mod_cast pair_union_modulus_le P hP hd he)))
  have hD : ((D.card : ℕ) : ℝ) ≤ L := by exact_mod_cast pairSieveFamily_card_le P hP L
  have hrem : (D.card : ℝ)^2 * (L : ℝ)^2 ≤ (L : ℝ)^4 := by
    calc
      _ ≤ (L : ℝ)^2 * (L : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2) (by positivity)
      _ = _ := by ring
  simp only [Finset.card_range] at H
  have hh : ((clean (Finset.range X) (pairBad P h)).card : ℝ) ≤
      (X : ℝ)/pairSieveG z h L +(L : ℝ)^4 :=
    H.trans (add_le_add_right hrem _)
  have hf := pair_exception_le X h z
  exact hf.trans (add_le_add_left (add_le_add_left hh (z:ℝ)) 1)

#print axioms pairSieve_finite_bound

end NexusCert.Conj19

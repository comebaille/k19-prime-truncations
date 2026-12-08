import NexusCert.Final19

/- Contrat analytique brut de l’unique dépendance non formalisée. -/

namespace NexusCert.Conj19

open scoped BigOperators

/-- Raw main term in the real-length window: length divided by φ of the modulus. -/
noncomputable def progressionWindowMain (b i j : ℕ) : ℝ :=
  ((b : ℝ)^(j+1) - (b : ℝ)^j) / ((b^(i+1)).totient : ℝ)

/-- The specialized log-weighted prime number theorem in progressions
in its classical relative-error form, before normalizing the fibre.
This is the single yet unformalized analytic premise. -/
def PowerfulProgressionWindow : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ E : ℝ, 0 ≤ E ∧ ∃ N : ℕ, ∀ i j : ℕ,
    N ≤ j+1 → 20*(i+1) ≤ j+1 → ∀ a ∈ units b (i+1),
      |(∑ p ∈ primeCell b i j a, Real.log (p : ℝ)) - progressionWindowMain b i j|
        ≤ (E/((j : ℝ)+1)) * progressionWindowMain b i j

theorem weighted_ap_of_raw_relative (h : PowerfulProgressionWindow) :
    FarWeightedPrimeEstimate := by
  intro b hb
  obtain ⟨E,hE,N,H⟩ := h b hb
  let C := E * weightedMain b
  have hp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc : 0 ≤ weightedMain b := by
    unfold weightedMain
    exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ b by omega))) (by positivity)
  refine ⟨C, by dsimp [C]; positivity, N, ?_⟩
  intro i j hN hsep a ha
  have hij : i ≤ j := by omega
  let d := (b : ℝ)^(j-i)
  have hd : 0 < d := by dsimp [d]; positivity
  have hnorm : progressionWindowMain b i j / d = weightedMain b :=
    weighted_ap_normalization b i j hb hij
  unfold weightedCellProb
  change |(∑ p ∈ primeCell b i j a, Real.log (p : ℝ))/d - weightedMain b| ≤ _
  rw [← hnorm,← sub_div,abs_div,abs_of_pos hd]
  refine (div_le_div_of_nonneg_right (H i j hN hsep a ha) hd.le).trans ?_
  rw [mul_div_assoc,hnorm]
  dsimp only [C]
  exact le_of_eq (by ring)

theorem conjecture19_of_raw_relative_only (h : PowerfulProgressionWindow) : Statement :=
  conjecture19_of_weighted_ap_only (weighted_ap_of_raw_relative h)

/-- Concrete hypotheses for the relative prime-count theorem. In the exact
long-window range, the tenth power condition implies h/φ(q) ≥ x^(9/10).
It is a parameter check, not a prime-counting theorem. -/
theorem powerful_window_geometry (b i j a : ℕ) (hb : 2 ≤ b)
    (hsep : 20*(i+1) ≤ j+1) (ha : a ∈ units b (i+1)) :
    let q := b^(i+1)
    let x := b^(j+1)
    let H := x-b^j
    2 ≤ q ∧ a.Coprime q ∧ 3 ≤ H ∧ H < x ∧ q^20 ≤ x ∧
      q.primeFactors = b.primeFactors ∧ (q.totient)^10 * x^9 ≤ H^10 := by
  let q := b^(i+1)
  let x := b^(j+1)
  let H := x-b^j
  change 2 ≤ q ∧ a.Coprime q ∧ 3 ≤ H ∧ H < x ∧ q^20 ≤ x ∧
      q.primeFactors = b.primeFactors ∧ (q.totient)^10*x^9 ≤ H^10
  have hb' : 0 < b := by omega
  have hh : b^j ≤ H := by
    have Hx : x = b^j * b := pow_succ _ _
    have ht : 2*b^j ≤ x := by rw [Hx,mul_comm 2 (b^j)]; exact Nat.mul_le_mul_left _ hb
    omega
  have h₃ : 3 ≤ H := by
    have hpow : b^2 ≤ b^j := Nat.pow_le_pow_right hb' (by omega)
    have hfour : 2^2 ≤ b^2 := Nat.pow_le_pow_left hb 2
    exact (show 3 ≤ (2:ℕ)^2 by decide).trans (hfour.trans (hpow.trans hh))
  have hq : 2 ≤ q := hb.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hb' (show 1 ≤ i+1 by omega))
  have hco : a.Coprime q := (Nat.coprime_iff_gcd_eq_one.mpr (Finset.mem_filter.mp ha).2).pow_right _
  have hx : H < x := by have H0 : 0 < b^j := Nat.pow_pos hb'; omega
  refine ⟨hq,hco,h₃,hx,?_,Nat.primeFactors_pow_succ b i,?_⟩
  · dsimp [q,x]
    rw [←pow_mul]
    exact Nat.pow_le_pow_right hb' (by omega)
  · calc
      _ ≤ q^10*x^9 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.totient_le q) _)
      _ = b^(10*(i+1)+9*(j+1)) := by
        dsimp only [q,x]
        rw [←pow_mul,←pow_mul,←pow_add]
        congr 1
        omega
      _ ≤ b^(10*j) := Nat.pow_le_pow_right hb' (by omega)
      _ = (b^j)^10 := by rw [mul_comm 10 j,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left hh _

#print axioms powerful_window_geometry

#print axioms weighted_ap_of_raw_relative
#print axioms conjecture19_of_raw_relative_only

end NexusCert.Conj19

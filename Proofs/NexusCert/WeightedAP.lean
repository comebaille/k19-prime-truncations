import NexusCert.PrimeCells

/- Passerelle de l’estimation pondérée, non prouvée ici. -/

namespace NexusCert.Conj19

open scoped BigOperators

noncomputable def weightedCellProb (b i j a : ℕ) : ℝ :=
  (∑ p ∈ primeCell b i j a, Real.log (p : ℝ)) / (b : ℝ)^(j-i)

noncomputable def weightedMain (b : ℕ) : ℝ := ((b : ℝ)-1)/(b.totient : ℝ)

theorem weighted_ap_normalization (b i j : ℕ) (hb : 2 ≤ b) (hij : i ≤ j) :
    (((b : ℝ)^(j+1) - (b : ℝ)^j) / ((b^(i+1)).totient : ℝ)) / ((b : ℝ)^(j-i)) =
      weightedMain b := by
  have hp : (b : ℝ)^i * (b : ℝ)^(j-i) = (b : ℝ)^j := by
    rw [← pow_add, show i+(j-i) = j by omega]
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ht : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < b)
  rw [totient_power_succ b i (by omega), Nat.cast_mul, Nat.cast_pow, div_div, mul_right_comm,
    hp, pow_succ, weightedMain]
  have he : (b : ℝ)^j * (b : ℝ) - (b : ℝ)^j = (b : ℝ)^j * ((b : ℝ)-1) := by ring
  rw [he]
  exact mul_div_mul_left _ _ (by positivity)

theorem weightedMain_div_log (b : ℕ) (hb : 2 ≤ b) :
    weightedMain b / Real.log (b : ℝ) = mainMean b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ht : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < b)
  have hl : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  unfold weightedMain mainMean
  field_simp [hb'.ne',ht.ne',hl.ne']

/-- The arithmetic progressions theorem uses (x-h,x], but both endpoints are composite here. -/
theorem primeCell_halfOpen_switch {b i j a p : ℕ} (hj : 2 ≤ j) (ha : a ∈ units b (i+1)) :
    p ∈ primeCell b i j a ↔ b^j < p ∧ p ≤ b^(j+1) ∧ Nat.Prime p ∧ p % b^(i+1) = a := by
  rw [mem_primeCell ha]
  constructor
  · rintro ⟨hl,hu,hp,ha⟩
    refine ⟨lt_of_le_of_ne hl ?_, hu.le, hp, ha⟩
    intro he
    exact (Nat.Prime.not_prime_pow (x := b) hj) (he ▸ hp)
  · rintro ⟨hl,hu,hp,ha⟩
    refine ⟨hl.le, lt_of_le_of_ne hu ?_, hp, ha⟩
    intro he
    exact (Nat.Prime.not_prime_pow (x := b) (show 2 ≤ j+1 by omega)) (he ▸ hp)

theorem cellProb_interval (b i j a : ℕ) (hb : 0 < b) (hij : i ≤ j) (ha : a ∈ units b (i+1)) :
    0 ≤ cellProb b i j a ∧ cellProb b i j a ≤ 1 := by
  have hsub : primeCell b i j a ⊆ ((units b (j+1)).filter (fun n => n % b^(i+1) = a)) := by
    intro p hp
    have H := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H.1).1, H.2⟩
  have hh := Finset.card_le_card hsub
  rw [units_suffix_fiber_card b (j+1) i a hb (by omega) ha, show j+1-(i+1) = j-i by omega] at hh
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  exact ⟨by unfold cellProb; positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast hh)⟩

theorem weighted_cell_log_bounds (b i j a : ℕ) (hb : 0 < b) (ha : a ∈ units b (i+1)) :
    ((j : ℝ) * Real.log (b : ℝ)) * cellProb b i j a ≤ weightedCellProb b i j a ∧
      weightedCellProb b i j a ≤ (((j : ℝ)+1) * Real.log (b : ℝ)) * cellProb b i j a := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hb'' : 0 < (b : ℝ)^(j-i) := by positivity
  have h₀ : ∀ p ∈ primeCell b i j a,
      (j : ℝ) * Real.log (b : ℝ) ≤ Real.log (p : ℝ) := by
    intro p hp
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast (mem_primeCell ha |>.mp hp).1)
  have h₁ : ∀ p ∈ primeCell b i j a,
      Real.log (p : ℝ) ≤ ((j : ℝ)+1) * Real.log (b : ℝ) := by
    intro p hp
    have : 0 < (p : ℝ) := by exact_mod_cast (mem_primeCell ha |>.mp hp).2.2.1.pos
    rw [← Nat.cast_one, ← Nat.cast_add, ← Real.log_pow]
    exact Real.log_le_log this (by exact_mod_cast (mem_primeCell ha |>.mp hp).2.1.le)
  unfold cellProb weightedCellProb
  have H0 := Finset.sum_le_sum h₀
  have H1 := Finset.sum_le_sum h₁
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((primeCell b i j a).card : ℝ)] at H0
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm ((primeCell b i j a).card : ℝ)] at H1
  constructor
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right H0 hb''.le
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right H1 hb''.le

/-- Weak log-weighted consequence of Thorner–Zaman (3.2) in this range, including
the finitely many small moduli; this proposition is still an unproved Lean input. -/
def FarWeightedPrimeEstimate : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ E : ℝ, 0 ≤ E ∧ ∃ N : ℕ, ∀ i j : ℕ,
    N ≤ j+1 → 20*(i+1) ≤ j+1 → ∀ a ∈ units b (i+1),
      |weightedCellProb b i j a - weightedMain b| ≤ E / ((j : ℝ)+1)

theorem far_unweighted_bound (b i j a : ℕ) (hb : 2 ≤ b) (ha : a ∈ units b (i+1))
    (hj : 1 ≤ j) (E : ℝ) (hE : 0 ≤ E)
    (h : |weightedCellProb b i j a - weightedMain b| ≤ E/((j : ℝ)+1)) :
    |cellProb b i j a - mainMean b/((j : ℝ)+1)| ≤
          ((2 * (|weightedMain b|+E)+E)/Real.log (b : ℝ)) / (((j : ℝ)+1)^2) := by
  let J := (j : ℝ)+1
  let l := Real.log (b : ℝ)
  let W := weightedCellProb b i j a
  let c := weightedMain b
  let P := cellProb b i j a
  have hl : 0 < l := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJ' : 1 ≤ J := by
    dsimp [J]
    exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hJh : J/2 ≤ (j : ℝ) := by
    have H : (1:ℝ) ≤ j := by exact_mod_cast hj
    dsimp [J]; linarith
  have hW : |W-c| ≤ E/J := h
  have hP : 0 ≤ P := by dsimp [P,cellProb]; positivity
  obtain ⟨lo,hi⟩ := weighted_cell_log_bounds b i j a (by omega) ha
  change ((j : ℝ)*l)*P ≤ W at lo
  change W ≤ (J*l)*P at hi
  have wup : W ≤ |c|+E := by
    have h₁ := (abs_le.mp hW).2
    have h₂ : E/J ≤ E := div_le_self hE hJ'
    linarith [le_abs_self c]
  have pb : l*P ≤ (2*(|c|+E))/J := by
    apply (le_div_iff₀ hJ).mpr
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJh hl.le) hP
    calc
      l*P*J = 2*((J/2)*l*P) := by ring
      _ ≤ 2*((j : ℝ)*l*P) := by linarith
      _ ≤ 2*(|c|+E) := by linarith
  have hdiff : |(J*l)*P-W| ≤ l*P := by
    rw [abs_of_nonneg (sub_nonneg.mpr hi)]
    calc
      _ ≤ (J*l)*P - ((j : ℝ)*l)*P := sub_le_sub_left lo _
      _ = _ := by dsimp [J]; ring
  have hraw : |(J*l)*P-c| ≤ (2*(|c|+E)+E)/J := by
    calc
      _ = |((J*l)*P-W)+(W-c)| := by congr 1; ring
      _ ≤ |(J*l)*P-W| + |W-c| := abs_add_le _ _
      _ ≤ _ := by rw [add_div]; exact add_le_add (hdiff.trans pb) hW
  rw [← weightedMain_div_log b hb]
  change |P - c/l/J| ≤ ((2*(|c|+E)+E)/l)/J^2
  have halg : P - c/l/J = ((J*l)*P-c)/(J*l) := by
    field_simp [hJ.ne',hl.ne']
  rw [halg, abs_div, abs_of_pos (mul_pos hJ hl)]
  refine (div_le_div_of_nonneg_right hraw (le_of_lt (mul_pos hJ hl))).trans ?_
  apply le_of_eq
  rw [div_div, div_div]
  congr 1
  ring

theorem farCellEstimate_of_weighted (hW : FarWeightedPrimeEstimate) : FarCellEstimate := by
  intro b hb
  obtain ⟨E,hE,N,h⟩ := hW b hb
  let D := (2*(|weightedMain b|+E)+E)/Real.log (b : ℝ)
  let C := (N : ℝ)^2 * (1+|mainMean b|)
  have hl : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨D+C,by positivity,?_⟩
  intro i j hsep a ha
  have hij : i ≤ j := by omega
  have hJ : 0 < (j : ℝ)+1 := by positivity
  by_cases hj : N ≤ j+1
  · exact (far_unweighted_bound b i j a hb ha (by omega) E hE (h i j hj hsep a ha)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity))
  · have hJ' : 1 ≤ (j : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hN : (j : ℝ)+1 ≤ N := by exact_mod_cast (show j+1 ≤ N by omega)
    obtain ⟨lo,hi⟩ := cellProb_interval b i j a (by omega) hij ha
    have hc : |cellProb b i j a - mainMean b/((j : ℝ)+1)| ≤ 1+|mainMean b| := by
      calc
        _ ≤ |cellProb b i j a|+|mainMean b/((j : ℝ)+1)| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (cellProb b i j a) (-(mainMean b/((j : ℝ)+1)))
        _ ≤ _ := by
          rw [abs_of_nonneg lo,abs_div,abs_of_pos hJ]
          exact add_le_add hi (div_le_self (abs_nonneg _) hJ')
    refine hc.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hJ.le hN 2) (by positivity)).trans (by
      dsimp [C]; linarith [mul_comm (1+|mainMean b|) ((N:ℝ)^2)])

#print axioms weighted_ap_normalization
#print axioms primeCell_halfOpen_switch
#print axioms weighted_cell_log_bounds
#print axioms farCellEstimate_of_weighted

end NexusCert.Conj19

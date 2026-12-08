import NexusCert.CovarianceBounds
import NexusCert.Reduction19

namespace NexusCert.Conj19

open scoped BigOperators

noncomputable def truncationIndicator (b j n : ℕ) : ℝ := if Event b n j then 1 else 0

theorem count_indicator_sum (b n L : ℕ) :
    (count b n L : ℝ) = ∑ j ∈ Finset.range L, truncationIndicator b j n := by
  unfold truncationIndicator count
  rw [← Finset.sum_filter (Event b n) (fun _ => (1 : ℝ))]
  simp

theorem weightedMean_eq_avg (s : Finset ℕ) (f : ℕ → ℝ) :
    weightedMean s (fun _ => ((s.card : ℝ)⁻¹)) f = avg s f := by
  unfold weightedMean avg
  rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

theorem weightedCov_self_eq_var (s : Finset ℕ) (f : ℕ → ℝ) :
    weightedCov s (fun _ => ((s.card : ℝ)⁻¹)) f f = var s f := by
  unfold weightedCov var
  simp only [weightedMean_eq_avg, pow_two]

noncomputable def eventCov (b L i j : ℕ) : ℝ :=
  weightedCov (units b L) (fun _ => (((units b L).card : ℝ)⁻¹))
    (truncationIndicator b i) (truncationIndicator b j)

def EventCovarianceEstimates : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ ∃ N : ℕ, ∀ L ≥ N,
    (∀ i < L, eventCov b L i i ≤ A / ((i : ℝ) + 1)) ∧
    (∀ i j, i < j → j < L → j + 1 < 20 * (i+1) →
      |eventCov b L i j| ≤ B / ((i : ℝ) + 1)^2) ∧
    (∀ i j, i < j → j < L → 20 * (i+1) ≤ j + 1 →
      |eventCov b L i j| ≤ C / (((i : ℝ) + 1) * ((j : ℝ) + 1)^2))

theorem variance_bound_of_event_estimates (h : EventCovarianceEstimates) :
    UnitVarianceBound := by
  intro b hb
  obtain ⟨A,B,C,hA,hB,hC,N,hN⟩ := h b hb
  obtain ⟨E,hE⟩ := exists_nat_ge (Real.exp 1)
  refine ⟨2*(A+40*B)+4*C, by positivity, max 1 (max N E), ?_⟩
  intro L hL
  have hp : (0 : ℝ) < L := by
    have hh : 1 ≤ L := le_trans (le_max_left _ _) hL
    exact_mod_cast (show 0 < L by omega)
  have hl : 1 ≤ Real.log (L : ℝ) := by
    refine (Real.le_log_iff_exp_le hp).mpr ?_
    have hLE : E ≤ L := by omega
    exact hE.trans (by exact_mod_cast hLE)
  obtain ⟨hd,hn,hf⟩ := hN L (by omega)
  have H := weighted_var_sum_le (units b L) (fun _ => (((units b L).card : ℝ)⁻¹))
    (truncationIndicator b) A B C hA hB hC L hd (fun i j hj hij hc => hn i j hij hj hc) (fun i j hj hij hc => hf i j hij hj hc)
  rw [weightedCov_self_eq_var] at H
  simp_rw [← count_indicator_sum] at H
  refine H.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (show 1 + Real.log (L : ℝ) ≤ 2 * Real.log (L : ℝ) by linarith)
    (show 0 ≤ A+40*B by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*C by positivity)
  nlinarith only [h₁, h₂]

/-- End-to-end implication from concrete prime counting estimates to the published variance. -/
theorem statement_of_prime_inputs (hm : UnitMeanBound) (hc : EventCovarianceEstimates) :
    Statement :=
  statement_of_unit_estimates hm (variance_bound_of_event_estimates hc)

#print axioms count_indicator_sum
#print axioms statement_of_prime_inputs

end NexusCert.Conj19

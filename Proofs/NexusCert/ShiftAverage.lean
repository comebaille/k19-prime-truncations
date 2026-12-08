import NexusCert.NearShift
import NexusCert.ElementarySieve

namespace NexusCert.Conj19

open scoped BigOperators

theorem shift_factor_average : ShiftFactorAverage := by
  intro b hb
  refine ⟨8*((b : ℝ)/b.totient), by positivity, ?_⟩
  intro i Y
  let X := b^(i+1)
  have hb0 : 0 < b := by omega
  have hX : 0 < X := Nat.pow_pos hb0
  have hbase : (X : ℝ)/X.totient = (b : ℝ)/b.totient := by
    have H := Nat.totient_mul_prod_primeFactors (b^(i+1))
    rw [Nat.primeFactors_pow_succ, pow_succ, mul_assoc,
        ← Nat.totient_mul_prod_primeFactors, ← mul_assoc] at H
    have hP : (∏ p ∈ b.primeFactors, p) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp)
    have E : X.totient = b^i*b.totient := mul_right_cancel₀ hP H
    rw [E, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_succ]
    exact mul_div_mul_left _ _ (by positivity)
  have hn : (∑ t ∈ Finset.Ico 1 Y, (t : ℝ)/t.totient) ≤ 8*(Y : ℝ) := by
    apply le_trans _ (NexusCert.ElementarySieve.sum_totient_ratio_Icc_le Y)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2.le⟩)
      (fun _ _ _ => by positivity)
  change (∑ t ∈ Finset.Ico 1 Y, ((X*t : ℕ) : ℝ)/(X*t).totient) ≤ _
  calc
    _ ≤ ∑ t ∈ Finset.Ico 1 Y, ((b : ℝ)/b.totient)*((t : ℝ)/t.totient) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [← hbase]
      exact NexusCert.ElementarySieve.totient_ratio_mul_le X t hX (Finset.mem_Ico.mp ht).1
    _ = ((b : ℝ)/b.totient)*(∑ t ∈ Finset.Ico 1 Y, (t : ℝ)/t.totient) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((b : ℝ)/b.totient)*(8*(Y : ℝ)) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

#print axioms shift_factor_average
end NexusCert.Conj19

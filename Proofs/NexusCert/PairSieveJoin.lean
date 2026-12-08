import NexusCert.PairSieveDenominator
import NexusCert.PairSieveFinite

namespace NexusCert.Conj19

theorem pairSieveG_lower_log {z h L : ℕ} (hz : 2 ≤ z) (hh : 0 < h)
    (hL : 1 < L) (hcut : 8*Real.log (z : ℝ) ≤ Real.log (L : ℝ)) :
    (Real.log ((z : ℝ)+1))^2*((h.totient : ℝ)/h)/8 ≤ pairSieveG z h L :=
  NexusCert.PairSieveDenominator.pair_sieve_denominator_lower hz hh hL hcut

theorem pairSieveG_lower_ten {z h : ℕ} (hz : 2 ≤ z) (hh : 0 < h) :
    (1/8 : ℝ)*(Real.log (z : ℝ))^2*((h.totient : ℝ)/h) ≤ pairSieveG z h (z^10) := by
  have hz' : 1 ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hln := Real.log_nonneg hz'
  have hLp : 1 < z^10 := one_lt_pow₀ (by omega : 1 < z) (by decide)
  have hcmp : Real.log (z : ℝ) ≤ Real.log ((z : ℝ)+1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hf : 0 ≤ (h.totient : ℝ)/h := by positivity
  calc
    _ ≤ (1/8 : ℝ)*(Real.log ((z : ℝ)+1))^2*((h.totient : ℝ)/h) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hln hcmp 2) (by norm_num)) hf
    _ = (Real.log ((z : ℝ)+1))^2*((h.totient : ℝ)/h)/8 := by ring
    _ ≤ _ := pairSieveG_lower_log hz hh hLp (by
      rw [Nat.cast_pow, Real.log_pow]; norm_num; linarith)

#print axioms pairSieveG_lower_log
#print axioms pairSieveG_lower_ten
end NexusCert.Conj19

import NexusCert.WeightedAP
import NexusCert.ShiftAverage
import NexusCert.PairSieveJoin
import NexusCert.PairSieveScale

namespace NexusCert.Conj19

theorem pairSieveLogMass_proved : PairSieveLogMass :=
  ⟨1/8, by norm_num, fun _ _ hz hh => pairSieveG_lower_ten hz hh⟩

/-- The arithmetic sieve input is proved here, without an extra sieve assumption. -/
theorem shiftSieveEstimate_proved : ShiftSieveEstimate :=
  shiftSieveEstimate_of_logMass pairSieveLogMass_proved

theorem nearPairCountEstimate_proved : NearPairCountEstimate :=
  near_pairs_of_shift_sieve shiftSieveEstimate_proved shift_factor_average

/-- The exact published target, with only the log-weighted powerful-modulus
prime-counting estimate as an explicit input. This input is not proved in Lean. -/
theorem conjecture19_of_weighted_ap_only (h : FarWeightedPrimeEstimate) : Statement :=
  conjecture19_of_far_ap_and_near_pairs (farCellEstimate_of_weighted h) nearPairCountEstimate_proved

#print axioms shiftSieveEstimate_proved
#print axioms nearPairCountEstimate_proved
#print axioms conjecture19_of_weighted_ap_only

end NexusCert.Conj19

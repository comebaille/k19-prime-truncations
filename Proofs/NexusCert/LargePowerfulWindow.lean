import NexusCert.RawAPContract

namespace NexusCert.Conj19

open scoped BigOperators

/-- The relative estimate on the exact far windows only *above* a fixed-base
threshold. This remains an explicit analytic input; (3.2) is not proved here. -/
def LargePowerfulWindowRelative : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ B : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∃ N : ℕ, ∀ i j : ℕ,
    N ≤ j+1 → 20*(i+1) ≤ j+1 → B < b^(i+1) → ∀ a ∈ units b (i+1),
      |(∑ p ∈ primeCell b i j a, Real.log (p : ℝ)) - progressionWindowMain b i j|
        ≤ (E/((j : ℝ)+1)) * progressionWindowMain b i j

end NexusCert.Conj19

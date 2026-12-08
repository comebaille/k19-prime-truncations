import K19ElevenTwelfthsClosure
import ElevenTwelfths.Unconditional

/-! The final theorem uses the nonvanishing statement proved in the
imported public dependency. -/
namespace NexusFormalisation.Jalon6

open NexusCert.Conj19
open NexusFormalisation.N01.Jalon4

theorem k19_zeroFree_from_external_source : ZeroFreeElevenTwelfths := by
  intro q hq χ s hs hp
  exact ElevenTwelfths.dirichletL_ne_zero_of_re_gt_elevenTwelfths q χ s hs hp

theorem published_conjecture19_from_external_zero_free :
    ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      |var (population b L) (fun n => (publishedCount b n : ℝ)) -
        coefficient b * (Real.log L)^2| ≤ C * Real.log L :=
  published_conjecture19_of_zeroFreeElevenTwelfths k19_zeroFree_from_external_source

#check published_conjecture19_from_external_zero_free
#print axioms ElevenTwelfths.dirichletL_ne_zero_of_re_gt_elevenTwelfths
#print axioms k19_zeroFree_from_external_source
#print axioms published_conjecture19_from_external_zero_free

end NexusFormalisation.Jalon6

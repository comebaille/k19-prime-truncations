import ElevenTwelfths.Unconditional

noncomputable section

/-- Standalone audit of the source theorem, with the quantifiers used by the
consuming proof. -/
theorem uniform_eleven_twelfths_smoke :
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ},
      (11/12 : ℝ) < s.re → ¬ (χ=1 ∧ s=1) → DirichletCharacter.LFunction χ s ≠ 0 := by
  intro q hq χ s hs hp
  exact ElevenTwelfths.dirichletL_ne_zero_of_re_gt_elevenTwelfths q χ s hs hp

#print axioms ElevenTwelfths.dirichletL_ne_zero_of_re_gt_elevenTwelfths
#print axioms uniform_eleven_twelfths_smoke

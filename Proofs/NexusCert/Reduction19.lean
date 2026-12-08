import NexusCert.ActualTruncations
import NexusCert.VarianceGlue

namespace NexusCert.Conj19

noncomputable def mainMean (b : ℕ) : ℝ :=
  ((1 - (b : ℝ)⁻¹) / Real.log b) / ((b.totient : ℝ) / b)

def UnitMeanBound : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
    |avg (units b L) (fun n => (count b n L : ℝ)) - mainMean b * Real.log L| ≤ C

def UnitVarianceBound : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ D : ℝ, 0 ≤ D ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
    var (units b L) (fun n => (count b n L : ℝ)) ≤ D * Real.log L

theorem coefficient_eq_mixture (b : ℕ) (hb : 0 < b) :
    let a : ℝ := (b.totient : ℝ) / b
    a * (1-a) * (mainMean b)^2 = coefficient b := by
  dsimp only
  have bn : (b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  have pn : (b.totient : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.totient_pos.mpr hb)
  unfold mainMean coefficient
  rw [VarianceGlue.between_coefficient _ _ (div_ne_zero pn bn)]
  rw [one_div_div]

/-- Reduces the published target to two explicit estimates on the actual unit sample.
The two analytic estimates are parameters, not assertions that have been proved here. -/
theorem statement_of_unit_estimates (hm : UnitMeanBound) (hv : UnitVarianceBound) :
    Statement := by
  intro b hb
  obtain ⟨C, hC, M, hM⟩ := hm b hb
  obtain ⟨D, hD, V, hV⟩ := hv b hb
  obtain ⟨E, hE⟩ := exists_nat_ge (Real.exp 1)
  let c := D + 1 + 2 * |mainMean b| * (C+1) + (C+1)^2
  refine ⟨c, by dsimp [c]; positivity, max 1 (max E (max M V)), ?_⟩
  intro L hL
  have hL₁ : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by omega
  have hLE : E ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLM : M ≤ L := by omega
  have hLV : V ≤ L := by omega
  have hlog : 1 ≤ Real.log (L : ℝ) := by
    refine (Real.le_log_iff_exp_le (by exact_mod_cast hLpos)).mpr ?_
    exact hE.trans (by exact_mod_cast hLE)
  have hbpos : 0 < b := by omega
  let a : ℝ := (b.totient : ℝ) / b
  let f := fun n => (count b n L : ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast Nat.totient_le b
  have hcond := nonunit_moments b L hbpos
  have hvpos : 0 ≤ var (units b L) f := by
    unfold var avg
    exact div_nonneg (Finset.sum_nonneg fun n hn => sq_nonneg _) (by positivity)
  have hmix : var (population b L) f =
      a * var (units b L) f + (1-a) * var (nonunits b L) f +
      a * (1-a) * (avg (units b L) f - avg (nonunits b L) f)^2 := by
    have H := VarianceGlue.variance_split (population b L) (fun n => n.gcd b = 1)
      (units_nonempty b L hb hLpos) (nonunits_nonempty b L hb) f
    dsimp only [a]
    rw [← units_prob b L hbpos hLpos]
    exact H
  change |var (population b L) f - coefficient b * (Real.log L)^2| ≤ _
  rw [hmix, ← coefficient_eq_mixture b hbpos]
  exact VarianceGlue.mixture_error a (mainMean b) (Real.log L)
    (avg (units b L) f) (avg (nonunits b L) f)
    (var (units b L) f) (var (nonunits b L) f) C D
    ha ha' hlog hC hD (hM L hLM) hcond.1 ⟨hvpos,hV L hLV⟩ hcond.2

#print axioms statement_of_unit_estimates

end NexusCert.Conj19

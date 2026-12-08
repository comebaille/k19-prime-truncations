import NexusCert.SelbergSquare
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace NexusCert.FiniteSieveDenominator

open NexusCert.SelbergSquare

variable {P : Type*} [DecidableEq P]

noncomputable section

abbrev mass (w : P → ℝ) (s : Finset P) := ∏ p ∈ s, w p
abbrev cost (k : P → ℝ) (s : Finset P) := ∑ p ∈ s, k p
abbrev allMass (s : Finset P) (w : P → ℝ) := ∏ p ∈ s, (1+w p)
abbrev expectation (s : Finset P) (w k : P → ℝ) :=
  ∑ p ∈ s, k p * (w p/(1+w p))

omit [DecidableEq P] in
theorem sum_mass (s : Finset P) (w : P → ℝ) :
    (∑ t ∈ s.powerset, mass w t) = allMass s w :=
  (Finset.prod_one_add s).symm

/-- Finite product-law moment identity, with no counting of primes assumed. -/
theorem sum_mass_cost (s : Finset P) (w k : P → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ t ∈ s.powerset, mass w t * cost k t) =
       allMass s w * expectation s w k := by
  induction s using Finset.induction_on with
  | empty => simp [mass,cost,allMass,expectation]
  | @insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have hstep : ∀ t ∈ s.powerset,
        mass w (insert a t) * cost k (insert a t) =
          (w a*k a)*mass w t + w a*(mass w t*cost k t) := by
      intro t ht
      have ht' : a ∉ t := fun h => ha ((Finset.mem_powerset.mp ht) h)
      unfold mass cost
      rw [Finset.prod_insert ht', Finset.sum_insert ht']
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_mass, ih]
    unfold allMass expectation
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hn : 0 < 1+w a := by linarith [hw a]
    field_simp [hn.ne']; ring

/-- Markov's inequality for the degree (or any positive additive cost)
keeps at least `1 - E/L` of the total mass in the cutoff. -/
theorem cutoff_mass_lower (s : Finset P) (w k : P → ℝ) (L : ℝ)
    (hw : ∀ p, 0 ≤ w p) (hk : ∀ p, 0 ≤ k p) (hL : 0 < L) :
    (1-expectation s w k/L)*allMass s w ≤
      ∑ t ∈ s.powerset.filter (fun t => cost k t ≤ L), mass w t := by
  classical
  let U := s.powerset.filter (fun t => cost k t ≤ L)
  let V := s.powerset.filter (fun t => ¬ cost k t ≤ L)
  have hsplit : (∑ t ∈ U, mass w t) + ∑ t ∈ V, mass w t = allMass s w := by
    rw [← sum_mass]
    exact Finset.sum_filter_add_sum_filter_not s.powerset (fun t => cost k t ≤ L) (mass w)
  have htail : (∑ t ∈ V, mass w t) ≤ allMass s w * expectation s w k / L := by
    apply (le_div_iff₀ hL).mpr
    calc
      _ = ∑ t ∈ V, mass w t * L := by rw [Finset.sum_mul]
      _ ≤ ∑ t ∈ V, mass w t * cost k t :=
        Finset.sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left
          (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp ht).2))
          (Finset.prod_nonneg (fun p _ => hw p)))
      _ ≤ ∑ t ∈ s.powerset, mass w t * cost k t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun t _ _ => mul_nonneg (Finset.prod_nonneg fun p _ => hw p)
            (Finset.sum_nonneg fun p _ => hk p))
      _ = _ := sum_mass_cost s w k hw
  change _ ≤ ∑ t ∈ U, mass w t
  rw [show (1-expectation s w k/L)*allMass s w =
    allMass s w - allMass s w * expectation s w k/L by ring]
  linarith

private theorem density_transform (g : ℝ) (hg : 0 < g ∧ g < 1) :
    0 < (g⁻¹-1)⁻¹ ∧
      1+(g⁻¹-1)⁻¹ = (1-g)⁻¹ ∧
      (g⁻¹-1)⁻¹/(1+(g⁻¹-1)⁻¹) = g := by
  have hh : 0 < g⁻¹-1 := sub_pos.mpr ((one_lt_inv₀ hg.1).mpr hg.2)
  have hq : 0 < (g⁻¹-1)⁻¹ := inv_pos.mpr hh
  have h1 : 0 < 1-g := by linarith [hg.2]
  have H : g⁻¹-1 = (1-g)/g := by field_simp [hg.1.ne']
  refine ⟨hq, ?_, ?_⟩
  · rw [H, inv_div]
    field_simp [h1.ne'] <;> ring
  · rw [H, inv_div]
    have hn : 0 < 1+g/(1-g) := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hg.1.le h1.le)
    field_simp [h1.ne', hn.ne'] <;> ring

/-- The selected Selberg denominator G is at least the Euler mass times
the exact fraction of it retained by the Markov cutoff. -/
theorem selberg_denominator_lower (s : Finset P) (g k : P → ℝ) (L : ℝ)
    (hg : ∀ p, 0 < g p ∧ g p < 1) (hk : ∀ p, 0 ≤ k p) (hL : 0 < L) :
    (1-(∑ p ∈ s, k p*g p)/L)*(∏ p ∈ s, (1-g p)⁻¹)
      ≤ ∑ t ∈ s.powerset.filter (fun t => cost k t ≤ L), (sieveWeight g t)⁻¹ := by
  classical
  let w : P → ℝ := fun p => ((g p)⁻¹-1)⁻¹
  have h := cutoff_mass_lower s w k L (fun p => (density_transform _ (hg p)).1.le) hk hL
  have hterm (p : P) : w p/(1+w p) = g p := (density_transform _ (hg p)).2.2
  have hprod (p : P) : 1+w p = (1-g p)⁻¹ := (density_transform _ (hg p)).2.1
  have hmass (t : Finset P) : mass w t = (sieveWeight g t)⁻¹ :=
    Finset.prod_inv_distrib (fun p => (g p)⁻¹ - 1)
  simp only [expectation, hterm] at h
  simp only [allMass, hprod, hmass] at h
  exact h

#print axioms sum_mass_cost
#print axioms cutoff_mass_lower
#print axioms selberg_denominator_lower

end
end NexusCert.FiniteSieveDenominator

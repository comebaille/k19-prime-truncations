import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NexusCert.SelbergSquare

variable {P K : Type*} [DecidableEq P] [Field K]

abbrev multDensity (g : P → K) (s : Finset P) := ∏ p ∈ s, g p

abbrev sieveWeight (g : P → K) (s : Finset P) := ∏ p ∈ s, ((g p)⁻¹ - 1)

/-- Squarefree union represents lcm; intersection represents gcd. -/
theorem squarefree_kernel (g : P → K) (d e : Finset P)
    (hg : ∀ p ∈ d ∩ e, g p ≠ 0) :
    multDensity g (d ∪ e) =
      multDensity g d * multDensity g e *
      (∑ r ∈ (d ∩ e).powerset, sieveWeight g r) := by
  have inv_multiple : multDensity g (d ∩ e) * (∏ x ∈ d ∩ e, (g x)⁻¹) = 1 := by
    unfold multDensity
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro x hx
    exact mul_inv_cancel₀ (hg x hx)
  have weight_sum :
      (∑ r ∈ (d ∩ e).powerset, sieveWeight g r) =
          ∏ x ∈ d ∩ e, (g x)⁻¹ := by
    unfold sieveWeight
    rw [← Finset.prod_one_add]
    apply Finset.prod_congr rfl
    intro x _
    ring
  rw [weight_sum]
  calc
    _ = (multDensity g (d ∪ e) * multDensity g (d ∩ e)) *
        (∏ x ∈ d ∩ e, (g x)⁻¹) := by rw [mul_assoc, inv_multiple, mul_one]
    _ = _ := by
      unfold multDensity
      rw [Finset.prod_union_inter]

/-- Diagonalization step of the Selberg quadratic form. Downward closure is
the only structural condition on the finite set of allowed squarefree divisors. -/
theorem diagonalize (D : Finset (Finset P)) (g : P → K) (w : Finset P → K)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D)
    (hg : ∀ p, g p ≠ 0) :
    (∑ d ∈ D, ∑ e ∈ D, w d * w e * multDensity g (d ∪ e)) =
      ∑ r ∈ D, sieveWeight g r *
        (∑ d ∈ D with r ⊆ d, w d * multDensity g d)^2 := by
  let a := fun d : Finset P => w d * multDensity g d
  let W := sieveWeight g
  let f := fun (d e r : Finset P) =>
    if r ⊆ d ∧ r ⊆ e then a d * a e * W r else 0
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ r ∈ D, f d e r := by
      apply Finset.sum_congr rfl
      intro d hd
      apply Finset.sum_congr rfl
      intro e _
      have hfil : (d ∩ e).powerset = D.filter (fun r => r ⊆ d ∧ r ⊆ e) := by
        ext r
        simp only [Finset.mem_powerset, Finset.subset_inter_iff, Finset.mem_filter]
        exact ⟨fun h => ⟨hD hd h.1, h⟩, fun h => h.2⟩
      rw [squarefree_kernel g d e (fun x _ => hg x), hfil]
      unfold f W a
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      split <;> ring
    _ = ∑ d ∈ D, ∑ r ∈ D, ∑ e ∈ D, f d e r := by
      apply Finset.sum_congr rfl
      intro d _
      exact Finset.sum_comm
    _ = ∑ r ∈ D, ∑ d ∈ D, ∑ e ∈ D, f d e r := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      let z := fun d : Finset P => if r ⊆ d then a d else 0
      rw [pow_two, Finset.sum_filter]
      change _ = W r * ((∑ d ∈ D, z d) * ∑ e ∈ D, z e)
      rw [← mul_assoc, Finset.mul_sum D z (W r), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum D z]
      apply Finset.sum_congr rfl
      intro e _
      change f d e r =
        W r * (if r ⊆ d then a d else 0) * (if r ⊆ e then a e else 0)
      unfold f
      by_cases h₁ : r ⊆ d <;> by_cases h₂ : r ⊆ e <;> simp [h₁, h₂, mul_comm, mul_left_comm, mul_assoc]


abbrev mobiusSign (r : Finset P) : K := (-1 : K)^r.card

private theorem sum_mobiusSign (s : Finset P) :
    (∑ t ∈ s.powerset, (mobiusSign t : K)) = if s = ∅ then 1 else 0 := by
  have hp := Finset.prod_one_add (f := fun _ : P => -(1 : K)) s
  simp only [Finset.prod_const] at hp
  unfold mobiusSign
  rw [← hp]
  by_cases hs : s = ∅
  · simp [hs]
  · have hn := (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)).ne'
    simp [hs, hn]

private theorem interval_sign (u v : Finset P) (hu : u ⊆ v) :
    (∑ d ∈ v.powerset with u ⊆ d, (mobiusSign (v \ d) : K)) =
      if v = u then 1 else 0 := by
  calc
    _ = ∑ t ∈ (v \ u).powerset, mobiusSign t := by
      refine Finset.sum_bij' (fun d _ => v \ d) (fun t _ => v \ t) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨hdv, hud⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff subset_rfl hud)
      · intro t ht
        have htu := Finset.subset_sdiff.mp (Finset.mem_powerset.mp ht)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.subset_sdiff.mpr ⟨hu, htu.2.symm⟩⟩
      · intro d hd
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1)
      · intro t ht
        exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powerset.mp ht).trans Finset.sdiff_subset)
      · intro d _
        rfl
    _ = _ := by
      rw [sum_mobiusSign]
      exact if_congr (Finset.sdiff_eq_empty_iff_subset.trans
        ⟨fun h => Finset.Subset.antisymm h hu, fun h => h ▸ subset_rfl⟩)
        rfl rfl

private abbrev inverseWeight (D : Finset (Finset P)) (y : Finset P → K)
    (d : Finset P) : K :=
  ∑ r ∈ D with d ⊆ r, mobiusSign (r \ d) * y r

/-- Inversion on the inclusion poset of a downward-closed set of subsets. -/
theorem sum_inverseWeight (D : Finset (Finset P)) (y : Finset P → K)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D)
    {u : Finset P} (hu : u ∈ D) :
    (∑ d ∈ D with u ⊆ d, inverseWeight D y d) = y u := by
  unfold inverseWeight
  calc
    _ = ∑ r ∈ D with u ⊆ r,
          ∑ d ∈ D with u ⊆ d ∧ d ⊆ r, mobiusSign (r \ d) * y r := by
      apply Finset.sum_comm'
      intro d r
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hd, hud⟩, hr, hdr⟩ => ⟨⟨hd, hud, hdr⟩, hr, hud.trans hdr⟩,
        fun ⟨⟨hd, hud, hdr⟩, hr, _⟩ => ⟨⟨hd, hud⟩, hr, hdr⟩⟩
    _ = ∑ r ∈ D with u ⊆ r, if r = u then y r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hfil : D.filter (fun d => u ⊆ d ∧ d ⊆ r) =
          r.powerset.filter (fun d => u ⊆ d) := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => ⟨h.2.2, h.2.1⟩,
          fun h => ⟨hD (Finset.mem_filter.mp hr).1 h.1, h.2, h.1⟩⟩
      rw [hfil, ← Finset.sum_mul, interval_sign _ _ (Finset.mem_filter.mp hr).2]
      split <;> simp
    _ = y u := by
      rw [Finset.sum_ite_eq']
      simp [hu]


/-- Explicit weights of normalization one attain the value 1/G
of the finite quadratic sieve. This theorem does not assert a density
bound for primes: the arithmetic and positivity inputs are separate. -/
theorem selberg_weights (D : Finset (Finset P)) (g : P → K)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D)
    (hg : ∀ p, g p ≠ 0)
    (hW : ∀ r ∈ D, sieveWeight g r ≠ 0)
    (hG : (∑ r ∈ D, (sieveWeight g r)⁻¹) ≠ 0) :
    ∃ w : Finset P → K, w ∅ = 1 ∧
      (∑ d ∈ D, ∑ e ∈ D, w d * w e * multDensity g (d ∪ e)) =
        (∑ r ∈ D, (sieveWeight g r)⁻¹)⁻¹ := by
  let W := sieveWeight g
  let G := ∑ r ∈ D, (W r)⁻¹
  let y := fun r : Finset P => G⁻¹ * (W r)⁻¹ * mobiusSign r
  let w := fun d : Finset P => inverseWeight D y d / multDensity g d
  have hdensity (d : Finset P) : multDensity g d ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x _ => hg x)
  have heq (d : Finset P) : w d * multDensity g d = inverseWeight D y d :=
    div_mul_cancel₀ _ (hdensity d)
  have hsquare (r : Finset P) : (mobiusSign r : K) * mobiusSign r = 1 := by
    unfold mobiusSign
    rw [← mul_pow]
    simp
  have hnorm : (∑ r ∈ D, mobiusSign r * y r) = 1 := by
    calc
      _ = ∑ r ∈ D, G⁻¹ * (W r)⁻¹ := by
        apply Finset.sum_congr rfl
        intro r _
        unfold y
        calc
          _ = (G⁻¹ * (W r)⁻¹) * ((mobiusSign r : K) * mobiusSign r) := by ring
          _ = _ := by rw [hsquare, mul_one]
      _ = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hG
  refine ⟨w, ?_, ?_⟩
  · have h := heq ∅
    unfold inverseWeight at h
    simpa [multDensity, hnorm] using h
  · rw [diagonalize D g w hD hg]
    simp_rw [heq]
    change (∑ r ∈ D, W r * (∑ d ∈ D with r ⊆ d, inverseWeight D y d)^2) = G⁻¹
    calc
      _ = ∑ r ∈ D, (G⁻¹)^2 * (W r)⁻¹ := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [sum_inverseWeight D y hD hr]
        unfold y
        calc
          _ = ((G⁻¹)^2 * (W r)⁻¹) * (W r * (W r)⁻¹) *
              ((mobiusSign r : K) * mobiusSign r) := by ring
          _ = _ := by rw [hsquare, mul_inv_cancel₀ (hW r hr), mul_one, mul_one]
      _ = G⁻¹ := by
        rw [← Finset.mul_sum, pow_two, mul_assoc]
        change G⁻¹ * (G⁻¹ * G) = G⁻¹
        rw [inv_mul_cancel₀ hG, mul_one]

#print axioms selberg_weights
#print axioms sum_inverseWeight
#print axioms squarefree_kernel
#print axioms diagonalize

end NexusCert.SelbergSquare

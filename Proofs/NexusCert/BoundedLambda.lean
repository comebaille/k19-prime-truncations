import NexusCert.SelbergSquare
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- Complément au module SelbergSquare (diagonalisation et inversion).
Le même choix canonique, maintenant majoré en valeur absolue, atteint l'optimum. -/

namespace NexusCert.SelbergSquare

open scoped BigOperators

variable {P : Type*} [DecidableEq P]

private noncomputable abbrev mass (g : P → ℝ) (s : Finset P) : ℝ := (sieveWeight g s)⁻¹

private theorem mass_pos (g : P → ℝ) (h0 : ∀ p : P, 0 < g p) (h1 : ∀ p : P, g p < 1)
    (s : Finset P) : 0 < mass g s := by
  apply inv_pos.mpr
  exact Finset.prod_pos (fun p _ => sub_pos.mpr ((one_lt_inv₀ (h0 p)).mpr (h1 p)))

private theorem mass_union (g : P → ℝ) (d t : Finset P) (h : Disjoint d t) :
    mass g (d ∪ t) = mass g d * mass g t := by
  unfold mass sieveWeight
  rw [Finset.prod_union h, mul_inv_rev, mul_comm]

private theorem mass_pack (D : Finset (Finset P)) (g : P → ℝ)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D)
    (h0 : ∀ p : P, 0 < g p) (h1 : ∀ p : P, g p < 1) (d : Finset P) :
    (∑ r ∈ D with d ⊆ r, mass g (r \ d)) * (∑ s ∈ d.powerset, mass g s) ≤ ∑ r ∈ D, mass g r := by
  let R := D.filter (fun r => d ⊆ r)
  let Q := R.sigma (fun _ => d.powerset)
  let F : (Σ _ : Finset P, Finset P) → Finset P := fun u => (u.1 \ d) ∪ u.2
  have hh (u : Σ _ : Finset P, Finset P) (hu : u ∈ Q) :
      u.1 ∈ D ∧ d ⊆ u.1 ∧ u.2 ⊆ d := by
    have H := Finset.mem_sigma.mp hu
    exact ⟨(Finset.mem_filter.mp H.1).1,(Finset.mem_filter.mp H.1).2,Finset.mem_powerset.mp H.2⟩
  have hsub : Q.image F ⊆ D := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd,hdu,hud⟩ := hh u hu
    apply hD hd
    exact Finset.union_subset Finset.sdiff_subset (hud.trans hdu)
  have hund (u : Σ _ : Finset P, Finset P) (hu : u ∈ Q) : d ∪ F u = u.1 := by
    obtain ⟨hd,hdu,hud⟩ := hh u hu
    ext x
    simp only [F,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (hx | (hx | hx))
      · exact hdu hx
      · exact hx.1
      · exact hdu (hud hx)
    · intro hx
      by_cases h : x ∈ d
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hx,h⟩)
  have hint (u : Σ _ : Finset P, Finset P) (hu : u ∈ Q) : F u ∩ d = u.2 := by
    have h := (hh u hu).2.2
    ext x
    simp only [F,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · rintro ⟨(hx|hx),hd⟩
      · exact (hx.2 hd).elim
      · exact hx
    · exact fun hx => ⟨Or.inr hx,h hx⟩
  have hinj : Set.InjOn F Q := by
    intro u hu v hv e
    have hu' : u ∈ Q := hu
    have hv' : v ∈ Q := hv
    have e1 : u.1 = v.1 := (hund u hu').symm.trans ((congrArg (d ∪ ·) e).trans (hund v hv'))
    have e2 : u.2 = v.2 := (hint u hu').symm.trans ((congrArg (· ∩ d) e).trans (hint v hv'))
    exact Sigma.ext e1 (heq_of_eq e2)
  calc
    _ = ∑ r ∈ R, ∑ s ∈ d.powerset, mass g (r \ d) * mass g s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    _ = ∑ u ∈ Q, mass g (F u) := by
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := Finset.mem_powerset.mp hs
      have hdis : Disjoint (r \ d) s := Finset.disjoint_left.mpr
        (fun p h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (hs' h₂))
      exact (mass_union g (r \ d) s hdis).symm
    _ = ∑ r ∈ Q.image F, mass g r := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun r _ _ => (mass_pos g h0 h1 r).le)

private theorem local_mass_identity (g : P → ℝ)
    (h0 : ∀ p : P, 0 < g p) (h1 : ∀ p : P, g p < 1) (d : Finset P) :
    mass g d = multDensity g d * ∑ s ∈ d.powerset, mass g s := by
  let u := fun p : P => ((g p)⁻¹ - 1)⁻¹
  have hu (s : Finset P) : mass g s = ∏ p ∈ s, u p := by
    unfold mass sieveWeight u
    rw [Finset.prod_inv_distrib]
  simp_rw [hu]
  rw [← Finset.prod_one_add]
  unfold multDensity
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hne : (g p)⁻¹ - 1 ≠ 0 := (sub_pos.mpr ((one_lt_inv₀ (h0 p)).mpr (h1 p))).ne'
  apply mul_right_cancel₀ hne
  have hinv := inv_mul_cancel₀ hne
  calc
    u p * ((g p)⁻¹-1) = 1 := hinv
    _ = g p * (g p)⁻¹ := (mul_inv_cancel₀ (h0 p).ne').symm
    _ = (g p * (1+u p)) * ((g p)⁻¹-1) := by
      rw [mul_assoc, add_mul, one_mul]
      change _ = g p * (((g p)⁻¹-1) + u p*((g p)⁻¹-1))
      rw [show u p*((g p)⁻¹-1) = 1 from hinv]
      ring

theorem selberg_upper_mass_bound (D : Finset (Finset P)) (g : P → ℝ)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D)
    (h0 : ∀ p : P, 0 < g p) (h1 : ∀ p : P, g p < 1) (d : Finset P) :
    (∑ r ∈ D with d ⊆ r, (sieveWeight g r)⁻¹) ≤
      multDensity g d * (∑ r ∈ D, (sieveWeight g r)⁻¹) := by
  let R := D.filter (fun r => d ⊆ r)
  have hg : 0 ≤ multDensity g d := (Finset.prod_pos (fun p _ => h0 p)).le
  calc
    _ = (∑ r ∈ R, mass g (r \ d)) * mass g d := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r hr
      have H : d ⊆ r := (Finset.mem_filter.mp hr).2
      have hd : Disjoint (r \ d) d := Finset.disjoint_left.mpr
        (fun p hp he => (Finset.mem_sdiff.mp hp).2 he)
      rw [← mass_union g (r \ d) d hd, Finset.sdiff_union_of_subset H]
    _ = multDensity g d * ((∑ r ∈ R, mass g (r \ d)) * (∑ s ∈ d.powerset, mass g s)) := by
      rw [local_mass_identity g h0 h1 d]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_pack D g hD h0 h1 d) hg

noncomputable def canonicalLambda (D : Finset (Finset P)) (g : P → ℝ) (d : Finset P) : ℝ :=
  (∑ r ∈ D with d ⊆ r, mobiusSign (r \ d) *
      ((∑ z ∈ D, (sieveWeight g z)⁻¹)⁻¹ * (sieveWeight g r)⁻¹ * mobiusSign r)) /
    multDensity g d

theorem canonicalLambda_abs_le_one (D : Finset (Finset P)) (g : P → ℝ)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D) (hne : D.Nonempty)
    (h0 : ∀ p : P, 0 < g p) (h1 : ∀ p : P, g p < 1) (d : Finset P) :
    |canonicalLambda D g d| ≤ 1 := by
  let G := ∑ r ∈ D, mass g r
  let v := multDensity g d
  have hG : 0 < G := Finset.sum_pos (fun r _ => mass_pos g h0 h1 r) hne
  have hv : 0 < v := Finset.prod_pos (fun p _ => h0 p)
  unfold canonicalLambda
  rw [abs_div, abs_of_pos hv, div_le_one hv]
  calc
    _ ≤ ∑ r ∈ D with d ⊆ r, G⁻¹ * mass g r := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum
      intro r hr
      have h : |(mobiusSign r : ℝ)| = 1 := by simp [mobiusSign,abs_pow]
      have h' : |(mobiusSign (r \ d) : ℝ)| = 1 := by simp [mobiusSign,abs_pow]
      change |(mobiusSign (r \ d) : ℝ) * (G⁻¹ * mass g r * mobiusSign r)| ≤ G⁻¹ * mass g r
      simp only [abs_mul, h, h', abs_of_pos (inv_pos.mpr hG), abs_of_pos (mass_pos g h0 h1 r), one_mul, mul_one, le_refl]
    _ = G⁻¹ * (∑ r ∈ D with d ⊆ r, mass g r) := (Finset.mul_sum _ _ _).symm
    _ ≤ G⁻¹ * (v*G) := mul_le_mul_of_nonneg_left
      (selberg_upper_mass_bound D g hD h0 h1 d) (inv_nonneg.mpr hG.le)
    _ = v := by rw [← mul_assoc, mul_comm G⁻¹ v, mul_assoc, inv_mul_cancel₀ hG.ne',mul_one]

/-- The same explicit bounded weights attain the diagonal sieve optimum. -/
theorem canonicalLambda_optimal (D : Finset (Finset P)) (g : P → ℝ)
    (hD : ∀ {d r}, d ∈ D → r ⊆ d → r ∈ D) (hne : D.Nonempty)
    (h0 : ∀ p : P, 0 < g p) (h1 : ∀ p : P, g p < 1) :
    canonicalLambda D g ∅ = 1 ∧
      (∑ d ∈ D, ∑ e ∈ D, canonicalLambda D g d * canonicalLambda D g e * multDensity g (d ∪ e)) =
        (∑ r ∈ D, (sieveWeight g r)⁻¹)⁻¹ := by
  let W := sieveWeight g
  let G := ∑ r ∈ D, (W r)⁻¹
  let y := fun r : Finset P => G⁻¹ * (W r)⁻¹ * mobiusSign r
  let a := fun d : Finset P => ∑ r ∈ D with d ⊆ r, mobiusSign (r \ d) * y r
  have hdensity (d : Finset P) : multDensity g d ≠ 0 :=
    (Finset.prod_pos (fun p _ => h0 p)).ne'
  have hG : G ≠ 0 := (Finset.sum_pos (fun r _ => mass_pos g h0 h1 r) hne).ne'
  have hW (r : Finset P) : W r ≠ 0 :=
    (inv_pos.mp (mass_pos g h0 h1 r)).ne'
  have heq (d : Finset P) : canonicalLambda D g d * multDensity g d = a d :=
    div_mul_cancel₀ _ (hdensity d)
  have hsquare (r : Finset P) : (mobiusSign r : ℝ) * mobiusSign r = 1 := by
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
          _ = (G⁻¹ * (W r)⁻¹) * ((mobiusSign r : ℝ) * mobiusSign r) := by ring
          _ = _ := by rw [hsquare, mul_one]
      _ = 1 := by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hG
  constructor
  · have H := heq ∅
    unfold a at H
    simpa [multDensity, hnorm] using H
  · rw [diagonalize D g (canonicalLambda D g) hD (fun p => (h0 p).ne')]
    simp_rw [heq]
    change (∑ r ∈ D, W r * (∑ d ∈ D with r ⊆ d, a d)^2) = G⁻¹
    calc
      _ = ∑ r ∈ D, (G⁻¹)^2 * (W r)⁻¹ := by
        apply Finset.sum_congr rfl
        intro r hr
        have hInv : (∑ d ∈ D with r ⊆ d, a d) = y r :=
          sum_inverseWeight D y hD hr
        rw [hInv]
        unfold y
        calc
          _ = ((G⁻¹)^2 * (W r)⁻¹) * (W r * (W r)⁻¹) *
              ((mobiusSign r : ℝ) * mobiusSign r) := by ring
          _ = _ := by rw [hsquare, mul_inv_cancel₀ (hW r), mul_one, mul_one]
      _ = G⁻¹ := by
        rw [← Finset.mul_sum, pow_two, mul_assoc]
        change G⁻¹ * (G⁻¹ * G) = G⁻¹
        rw [inv_mul_cancel₀ hG, mul_one]

#print axioms canonicalLambda_optimal

#print axioms selberg_upper_mass_bound
#print axioms canonicalLambda_abs_le_one

end NexusCert.SelbergSquare

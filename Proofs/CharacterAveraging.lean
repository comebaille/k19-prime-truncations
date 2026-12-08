import Mathlib.NumberTheory.LSeries.PrimesInAP
import FiniteUnsmoothing

open scoped BigOperators
open DirichletCharacter

namespace NexusFormalisation.Jalon2

open Classical in
noncomputable def finiteTwist {q : ℕ} (s : Finset ℕ) (w : ℕ → ℝ)
    (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  ∑ n ∈ s, ((w n * max (y-(n:ℝ)) 0 : ℝ) : ℂ) * χ (n:ZMod q)

open Classical in
theorem finiteTwist_orthogonality {q : ℕ} [NeZero q]
    (s : Finset ℕ) (w : ℕ → ℝ) (y : ℝ) {a : ZMod q} (ha : IsUnit a) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * finiteTwist s w χ y) =
      (q.totient : ℂ) * (triangle (s.filter (fun n => (n:ZMod q)=a)) w y : ℂ) := by
  simp only [finiteTwist, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold triangle
  rw [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  let M := ((w n * max (y-(n:ℝ)) 0 : ℝ) : ℂ)
  change ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (M * χ (n:ZMod q)) =
    (q.totient:ℂ) * ((if (n:ZMod q)=a then w n * max (y-(n:ℝ)) 0 else 0 : ℝ):ℂ)
  calc
    _ = M * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ (n:ZMod q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by
      rw [sum_char_inv_mul_char_eq ℂ ha]
      by_cases h : (n:ZMod q)=a
      · simp [M,h,mul_comm]
      · simp [M,h,Ne.symm h]

open Classical in
@[simp] theorem principal_character_weight {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) (M : ℂ) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * (if χ=1 then M else 0)) = M := by
  classical
  rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ q)]
  · have hi : IsUnit a⁻¹ := IsUnit.of_mul_eq_one a ((ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl)
    rw [if_pos rfl, MulChar.one_apply hi, one_mul]
  · intro χ _ hχ
    simp [hχ]
  · simp

open Classical in
/-- Uniform error over the twisted sums remains the same after the
character average: the number of characters is exactly φ(q). -/
theorem triangle_error_of_uniform_character {q : ℕ} [NeZero q]
    (s : Finset ℕ) (w : ℕ → ℝ) (y : ℝ) {a : ZMod q} (ha : IsUnit a)
    {t E : ℝ}
    (H : ∀ χ : DirichletCharacter ℂ q,
       ‖finiteTwist s w χ y - (if χ=1 then (t:ℂ) else 0)‖ ≤ E) :
    |triangle (s.filter (fun n => (n:ZMod q)=a)) w y - t/(q.totient:ℝ)| ≤ E := by
  classical
  let T := triangle (s.filter (fun n => (n:ZMod q)=a)) w y
  have hp : 0 < (q.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have heq : ((q.totient:ℝ)*T-t : ℝ) = 
      ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ *
        (finiteTwist s w χ y - (if χ=1 then (t:ℂ) else 0)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [finiteTwist_orthogonality s w y ha, principal_character_weight ha]
  have hnorm : |(q.totient:ℝ)*T-t| ≤ (q.totient:ℝ)*E := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, heq]
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖χ a⁻¹ *
          (finiteTwist s w χ y - (if χ=1 then (t:ℂ) else 0))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ q, E := by
        apply Finset.sum_le_sum
        intro χ _
        rw [norm_mul]
        apply (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
        simpa using H χ
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
          card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
  change |T - t/(q.totient:ℝ)| ≤ E
  have Hq : (q.totient:ℝ) * (T-t/(q.totient:ℝ)) = (q.totient:ℝ)*T-t := by
    field_simp
  rw [← Hq, abs_mul, abs_of_pos hp] at hnorm
  exact (mul_le_mul_iff_right₀ hp).mp hnorm

#print axioms finiteTwist_orthogonality
#print axioms principal_character_weight
#print axioms triangle_error_of_uniform_character
end NexusFormalisation.Jalon2

import SmoothedWindow
import CharacterAveraging
import PerronTriangleModern

open scoped BigOperators
open ArithmeticFunction
open NexusFormalisation.Jalon2

namespace NexusCert.Conj19

open K19Perron

theorem finiteTwist_eq_smoothedMangoldt {q X : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℝ} (hz : 0 ≤ z) (hzX : z ≤ 2*(X:ℝ)) :
    finiteTwist (Finset.range (2*X+1)) vonMangoldt χ z = smoothedMangoldt χ z := by
  classical
  have hfloor : ⌊z⌋₊ ≤ 2*X := by
    exact_mod_cast (Nat.floor_le hz).trans hzX
  have sub : Finset.Icc 1 ⌊z⌋₊ ⊆ Finset.range (2*X+1) := by
    intro n hn
    exact Finset.mem_range.mpr (((Finset.mem_Icc.mp hn).2.trans hfloor).trans_lt (by omega))
  unfold finiteTwist smoothedMangoldt
  have hf : ∀ n ∈ Finset.range (2*X+1), n ∉ Finset.Icc 1 ⌊z⌋₊ →
      ((vonMangoldt n * max (z-(n:ℝ)) 0 : ℝ):ℂ) * χ (n:ZMod q) = 0 := by
    intro n _ hn
    by_cases h : n=0
    · simp [h]
    · have hlt : ⌊z⌋₊ < n := by
        simp only [Finset.mem_Icc, not_and] at hn
        exact lt_of_not_ge (hn (by omega))
      have hlt' := Nat.lt_of_floor_lt hlt
      rw [max_eq_right (by linarith : z-(n:ℝ) ≤ 0)]
      simp
  rw [← Finset.sum_subset sub hf]
  apply Finset.sum_congr rfl
  intro n hn
  have hle : (n:ℝ) ≤ z := (Nat.le_floor_iff hz).mp (Finset.mem_Icc.mp hn).2
  rw [max_eq_left (sub_nonneg.mpr hle), Complex.ofReal_mul]
  unfold mangoldtTwist
  ring

theorem six_samples_pos_le {x y J : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hyx : y ≤ x) (hJ : 1 < J) {z : ℝ}
    (hz : z ∈ ({x-x/J^2,x,x+x/J^2,y-y/J^2,y,y+y/J^2} : Finset ℝ)) :
    0 < z ∧ z ≤ 2*x := by
  have hJp : 0 < J := by linarith
  have hJ2 : 1 < J^2 := by nlinarith
  have hXX : x/J^2 < x := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [mul_pos hx (sub_pos.mpr hJ2)]
  have hYY : y/J^2 < y := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [mul_pos hy (sub_pos.mpr hJ2)]
  have hX0 : 0 ≤ x/J^2 := by positivity
  have hY0 : 0 ≤ y/J^2 := by positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h|h|h|h|h|h <;> constructor <;> linarith

open Classical in
/-- Uniform per-character estimate at the six points actually used in the
window. The argument of the smoothed sum may be nonintegral.
The bound is assumed here; it is the target of the contour argument. -/
def LargePowerfulCharacterContourBound : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ B K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ,
    N ≤ j+1 → 20*(i+1) ≤ j+1 → B < b^(i+1) →
    ∀ χ : DirichletCharacter ℂ (b^(i+1)),
      let x : ℝ := (b:ℝ)^(j+1)
      let y : ℝ := (b:ℝ)^j
      let J : ℝ := (j:ℝ)+1
      ∀ z ∈ ({x-x/J^2,x,x+x/J^2,y-y/J^2,y,y+y/J^2} : Finset ℝ),
        ‖smoothedMangoldt χ z - (if χ=1 then ((z^2/2 : ℝ):ℂ) else 0)‖ ≤
          C * x^(31/16:ℝ) * Real.log x ^ K

theorem smoothed_psi_of_characterContourBound (H : LargePowerfulCharacterContourBound) :
    LargePowerfulSmoothedPsi := by
  classical
  intro b hb
  obtain ⟨B,K,N,C,hC,h⟩ := H b hb
  refine ⟨B,K,N,C,hC,?_⟩
  intro i j hJ hsep hB a ha
  dsimp only
  intro z hz
  let q := b^(i+1)
  let X := b^(j+1)
  let x : ℝ := (b:ℝ)^(j+1)
  let y : ℝ := (b:ℝ)^j
  let J : ℝ := (j:ℝ)+1
  let E := C * x^(31/16:ℝ) * Real.log x ^ K
  let s := Finset.range (2*X+1)
  obtain ⟨hq,hco,_,_,_,_,_⟩ := powerful_window_geometry b i j a hb hsep ha
  have hq0 : 0 < q := by omega
  letI : NeZero q := ⟨hq0.ne'⟩
  have hunit : IsUnit (a:ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hco
  have ha_lt : a < q := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hyx : y ≤ x := by
    have H : b^j ≤ b^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
    dsimp [y,x]
    exact_mod_cast H
  have hJ' : 1 < J := by
    have hj : 0 < j := by omega
    dsimp [J]
    exact lt_add_of_pos_left _ (Nat.cast_pos.mpr hj)
  obtain ⟨hzp,hz2⟩ := six_samples_pos_le hx hy hyx hJ' hz
  have hzX : z ≤ 2*(X:ℝ) := by simpa [X,x] using hz2
  have hf : s.filter (fun n : ℕ => (n:ZMod q)=(a:ZMod q)) = residueSupport q X a := by
    apply Finset.filter_congr
    intro n _
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha_lt]
  have he := triangle_error_of_uniform_character s vonMangoldt z hunit
    (t:=z^2/2) (E:=E) (fun χ => by
      rw [finiteTwist_eq_smoothedMangoldt χ hzp.le hzX]
      exact h i j hJ hsep hB χ z hz)
  rw [hf] at he
  change |NexusFormalisation.Jalon2.triangle (residueSupport q X a) vonMangoldt z -
    (q.totient:ℝ)⁻¹*z^2/2| ≤ E
  convert he using 2
  rw [div_eq_mul_inv]
  ring

theorem published_conjecture19_of_character_contour_bound (H : LargePowerfulCharacterContourBound) :
    ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      |var (population b L) (fun n => (publishedCount b n : ℝ)) -
        coefficient b * (Real.log L)^2| ≤ C * Real.log L :=
  published_conjecture19_of_smoothed_psi (smoothed_psi_of_characterContourBound H)

#print axioms finiteTwist_eq_smoothedMangoldt
#print axioms six_samples_pos_le
#print axioms smoothed_psi_of_characterContourBound
#print axioms published_conjecture19_of_character_contour_bound
end NexusCert.Conj19

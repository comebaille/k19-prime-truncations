import ElevenPerronShift
import ContourWindow

open Filter Set
open scoped Topology
namespace NexusFormalisation.N01.Jalon4

open NexusCert.Conj19
open NexusCert.Conj19.K19Perron
open NexusFormalisation.N00.StripPerronIntegration

private theorem six_samples_ge_one {x y J : ℝ} (hy : 2 ≤ y)
    (hyx : y ≤ x) (hJ : 2 ≤ J) {z : ℝ}
    (hz : z ∈ ({x-x/J^2,x,x+x/J^2,y-y/J^2,y,y+y/J^2} : Finset ℝ)) :
    1 ≤ z := by
  have hJ2 : 2 ≤ J^2 := by nlinarith
  have hJp : 0 < J := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hXX : x/J^2 ≤ x/2 := div_le_div_of_nonneg_left hx0 (by norm_num) hJ2
  have hYY : y/J^2 ≤ y/2 := div_le_div_of_nonneg_left hy0 (by norm_num) hJ2
  have hX0 : 0 ≤ x/J^2 := by positivity
  have hY0 : 0 ≤ y/J^2 := by positivity
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h|h|h|h|h|h <;> linarith

private theorem nat_le_base_pow {b : ℕ} (hb : 2 ≤ b) (j : ℕ) : j ≤ b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    have h1 : 0 < b^j := by positivity
    have h2 := Nat.mul_le_mul_left (b^j) hb
    omega

/-- All six samples required by the smoothed exact window have a uniform
estimate with one power of log x. Only the zero-free input remains. -/
theorem characterContourBound_of_zeroFreeElevenTwelfths (hzero : ZeroFreeElevenTwelfths) :
    LargePowerfulCharacterContourBound := by
  classical
  intro b hb
  obtain ⟨C,hC,H⟩ := perron_left_integral_bound_eleven hzero
  obtain ⟨L,hL⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ))
  obtain ⟨N,hN⟩ := exists_nat_ge L
  refine ⟨0,1,N,8*C,by positivity,?_⟩
  intro i j hJ hsep hB χ
  dsimp only
  intro z hz
  let x : ℝ := (b:ℝ)^(j+1)
  let y : ℝ := (b:ℝ)^j
  let J : ℝ := (j:ℝ)+1
  let q := b^(i+1)
  have hj : 1 ≤ j := by omega
  have hq0 : 0 < q := by omega
  letI : NeZero q := ⟨hq0.ne'⟩
  have hy2 : 2 ≤ y := by
    have H : b ≤ b^j := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < b) hj
    have H' : (2:ℝ) ≤ ((b^j:ℕ):ℝ) := by exact_mod_cast hb.trans H
    simpa [y] using H'
  have hxV : (N:ℝ) ≤ x := by
    have H : (N:ℝ) ≤ ((b^(j+1):ℕ):ℝ) := by exact_mod_cast hJ.trans (nat_le_base_pow hb (j+1))
    simpa [x] using H
  have hlogx : 1 ≤ Real.log x := hL _ (hN.trans hxV)
  have hyx : y ≤ x := by
    have H : b^j ≤ b^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have H' : ((b^j:ℕ):ℝ) ≤ ((b^(j+1):ℕ):ℝ) := by exact_mod_cast H
    simpa [y,x] using H'
  have hJ2 : 2 ≤ J := by
    have H : (1:ℝ) ≤ j := by exact_mod_cast hj
    dsimp [J]
    linarith
  have hz1 := six_samples_ge_one (x:=x) (y:=y) (J:=J) hy2 hyx hJ2 hz
  have hz2 := (six_samples_pos_le (x:=x) (y:=y) (J:=J)
    (by linarith [hy2,hyx]) (by linarith [hy2]) hyx (by linarith [hJ2]) hz).2
  have hqle : (q:ℝ) ≤ x := by
    have H : q ≤ b^(j+1) := by
      dsimp [q]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have H' : (q:ℝ) ≤ ((b^(j+1):ℕ):ℝ) := by exact_mod_cast H
    simpa [x] using H'
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq0
  have hlogq := Real.log_le_log hqpos hqle
  have hlog : 1+Real.log (q:ℝ) ≤ 2*Real.log x := by linarith
  have hconst : (2:ℝ)^(31/16:ℝ) ≤ 4 := by
    calc
      _ ≤ (2:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by rw [Real.rpow_two]; norm_num
  have hzpow : z^(31/16:ℝ) ≤ 4*x^(31/16:ℝ) := by
    calc
      _ ≤ (2*x)^(31/16:ℝ) := Real.rpow_le_rpow (by linarith) hz2 (by norm_num)
      _ = (2:ℝ)^(31/16:ℝ)*x^(31/16:ℝ) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)
  have hp := perron_shift_from_zeroFreeElevenTwelfths hzero χ hz1
  rw [hp,add_sub_cancel_right]
  calc
    _ ≤ C*(1+Real.log (q:ℝ))*z^(31/16:ℝ) := H χ hz1
    _ ≤ (C*(2*Real.log x))*(4*x^(31/16:ℝ)) := by
      have hq1 : (1:ℝ)≤q := by exact_mod_cast hq0
      have hlog0 : 0 ≤ 1+Real.log (q:ℝ) := by
        linarith [Real.log_nonneg hq1]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog hC) hzpow (by positivity)
        (by positivity)
    _ = _ := by
      change C*(2*Real.log x)*(4*x^(31/16:ℝ)) = 8*C*x^(31/16:ℝ)*Real.log x^1
      ring

theorem published_conjecture19_of_zeroFreeElevenTwelfths (hzero : ZeroFreeElevenTwelfths) :
    ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      |var (population b L) (fun n => (publishedCount b n : ℝ)) -
        coefficient b * (Real.log L)^2| ≤ C * Real.log L :=
  published_conjecture19_of_character_contour_bound (characterContourBound_of_zeroFreeElevenTwelfths hzero)

#print axioms characterContourBound_of_zeroFreeElevenTwelfths
#check published_conjecture19_of_zeroFreeElevenTwelfths
#print axioms published_conjecture19_of_zeroFreeElevenTwelfths

end NexusFormalisation.N01.Jalon4

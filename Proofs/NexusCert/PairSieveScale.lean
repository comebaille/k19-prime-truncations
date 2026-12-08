import NexusCert.PairSieveFinite
import Mathlib.Data.Nat.Log

/- Optimisation du niveau avec puissances entières. -/

namespace NexusCert.Conj19

open scoped BigOperators

/-- Only the dimension-two lower bound on the finite Selberg denominator
remains after the exact pair sieve has been established. -/
def PairSieveLogMass : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ z h : ℕ, 2 ≤ z → 0 < h →
    c * (Real.log (z : ℝ))^2 * ((h.totient : ℝ)/(h : ℝ)) ≤ pairSieveG z h (z^10)

private theorem choose_integral_level (X : ℕ) (hX : (2:ℕ)^100 ≤ X) :
    ∃ z : ℕ, 2 ≤ z ∧ z^100 ≤ X ∧ X < (2*z)^100 := by
  let n := Nat.log 2 X
  let k := n/100
  let z := (2:ℕ)^k
  have hpos : 0 < X := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^100) hX
  have hn : 100 ≤ n := Nat.le_log_of_pow_le (by decide) hX
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa using hn)
  have he : z^100 = (2:ℕ)^(k*100) := (pow_mul _ _ _).symm
  have le : k*100 ≤ n := Nat.div_mul_le_self _ _
  have lt : n+1 ≤ (k+1)*100 := by
    have H := Nat.mod_add_div n 100
    have hmod := Nat.mod_lt n (by decide : 0 < 100)
    dsimp [k]
    omega
  have em : (2*z)^100 = (2:ℕ)^((k+1)*100) := by
    have H : 2*z = (2:ℕ)^(k+1) := (pow_succ' 2 k).symm
    rw [pow_mul,H]
  refine ⟨z, ?_, ?_,?_⟩
  · have H := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simpa [z] using H
  · rw [he]
    exact (Nat.pow_le_pow_right (by decide : 0<2) le).trans (Nat.pow_le_of_le_log hpos.ne' (by change n≤n; exact le_rfl))
  · rw [em]
    exact (Nat.lt_pow_succ_log_self (by decide : 1<2) X).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) lt)

private theorem log_scale_bound {X z : ℕ} (hX : 2 ≤ X) (hz : 2 ≤ z) (hu : X < (2*z)^100) :
    Real.log (2*(X : ℝ)) ≤ 201*Real.log (z : ℝ) := by
  have hXR : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hzR : (0:ℝ) < z := by exact_mod_cast (show 0<z by omega)
  have hcast : (2:ℝ)*(X : ℝ) ≤ (2:ℝ)*(2*(z : ℝ))^100 := by
    have H : (X : ℝ) ≤ (2*(z : ℝ))^100 := by exact_mod_cast hu.le
    exact mul_le_mul_of_nonneg_left H (by norm_num)
  have hcmp : Real.log 2 ≤ Real.log (z : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hz)
  calc
    _ ≤ Real.log (2*(2*(z : ℝ))^100) := Real.log_le_log (by positivity) hcast
    _ = Real.log 2 + 100*(Real.log 2+Real.log (z:ℝ)) := by
      rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity),
        Real.log_pow, Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity)]
      norm_num
    _ ≤ _ := by linarith

private theorem scale_error_le {X z : ℕ} (hX : 2 ≤ X) (hz : 2 ≤ z)
    (hlo : z^100 ≤ X) (hu : X < (2*z)^100) :
    ((z : ℝ)^10)^4 + (z : ℝ)+1 ≤ (3*(201:ℝ)^2)*(X : ℝ)/(Real.log (2*(X : ℝ)))^2 := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hz2 : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hLx : 0 < Real.log (2*(X : ℝ)) := Real.log_pos (by linarith)
  have hzpos : 0 < (z : ℝ) := by linarith
  have hl := (log_scale_bound hX hz hu).trans
    (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hzpos).trans (by linarith : (z : ℝ)-1 ≤ z)) (by norm_num : (0:ℝ)≤201))
  have hl2 : (Real.log (2*(X : ℝ)))^2 ≤ (201*(z : ℝ))^2 :=
    pow_le_pow_left₀ hLx.le hl 2
  have hz40 : (z : ℝ) ≤ (z : ℝ)^40 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : (1:ℝ)≤z) (show 1≤40 by decide)
  have he : ((z : ℝ)^10)^4 + (z : ℝ)+1 ≤ 3*(z : ℝ)^40 := by
    rw [← pow_mul]
    norm_num
    linarith
  have hpow : (z : ℝ)^42 ≤ X :=
    (pow_le_pow_right₀ (by linarith : (1:ℝ)≤z) (show 42≤100 by decide)).trans (by exact_mod_cast hlo)
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (3*(z : ℝ)^40)*(201*(z : ℝ))^2 :=
      mul_le_mul he hl2 (by positivity) (by positivity)
    _ = (3*(201:ℝ)^2)*(z : ℝ)^42 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem small_scale_log_le (X : ℕ) (hX : 2 ≤ X) (hc : X < (2:ℕ)^100) :
    Real.log (2*(X : ℝ)) ≤ 202 := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hpow : (2:ℝ)*(X : ℝ) ≤ (2:ℝ)^101 := by
    rw [show (2:ℝ)^101 = 2*2^100 by rw [show 101=100+1 by decide,pow_succ']]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc.le) (by norm_num)
  calc
    _ ≤ Real.log ((2:ℝ)^101) := Real.log_le_log (by positivity) hpow
    _ = 101*Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- The uniform sieve bound follows, with explicit levels and no appeal to real
fractional power growth, from a logarithmic lower bound on G. -/
theorem shiftSieveEstimate_of_logMass (hM : PairSieveLogMass) : ShiftSieveEstimate := by
  obtain ⟨c,hc,h⟩ := hM
  let C₁ := (201:ℝ)^2/c
  let C₂ := 3*(201:ℝ)^2
  let C₃ := (202:ℝ)^2
  let C := C₁+C₂+C₃
  have c1 : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have c2 : 0 ≤ C₂ := by dsimp [C₂]; positivity
  have c3 : 0 ≤ C₃ := by dsimp [C₃]; positivity
  refine ⟨C, by dsimp [C]; positivity,?_⟩
  intro X h' hX hh
  let l := Real.log (2*(X : ℝ))
  let T := ((h' : ℝ)/(h'.totient : ℝ))
  let V := (X : ℝ)/l^2
  have hXR : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hl : 0 < l := Real.log_pos (by linarith)
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have ht : 0 < (h'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hf : 0 < (h' : ℝ) := by exact_mod_cast hh
  have ht1 : 1 ≤ T := (le_div_iff₀ ht).mpr (by simpa only [one_mul] using
    (show (h'.totient : ℝ) ≤ h' by exact_mod_cast Nat.totient_le h'))
  have hV : V ≤ V*T := by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 hv
  change ((shiftedPrimes X h').card : ℝ) ≤ C*(X : ℝ)/l^2*T
  rw [mul_div_assoc,mul_assoc]
  change ((shiftedPrimes X h').card : ℝ) ≤ C*(V*T)
  by_cases hb : (2:ℕ)^100 ≤ X
  · obtain ⟨z,hz,hlo,hu⟩ := choose_integral_level X hb
    let lz := Real.log (z : ℝ)
    let G := pairSieveG z h' (z^10)
    have hLz : 0 < lz := Real.log_pos (by exact_mod_cast (show 1<z by omega))
    have hbase : 0 < c*l^2*((h'.totient : ℝ)/h')/(201:ℝ)^2 := by positivity
    have hlg : l^2 ≤ (201*lz)^2 := pow_le_pow_left₀ hl.le (log_scale_bound hX hz hu) 2
    have hmin : c*l^2*((h'.totient : ℝ)/h')/(201:ℝ)^2 ≤ c*lz^2*((h'.totient : ℝ)/h') := by
      calc
        _ ≤ c*(201*lz)^2*((h'.totient : ℝ)/h')/(201:ℝ)^2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlg hc.le) (by positivity)) (by positivity)
        _ = _ := by ring
    have hmain : (X : ℝ)/G ≤ C₁*(V*T) := by
      calc
        _ ≤ (X : ℝ)/(c*l^2*((h'.totient : ℝ)/h')/(201:ℝ)^2) :=
          div_le_div_of_nonneg_left hX0 hbase (hmin.trans (h z h' hz hh))
        _ = _ := by
          dsimp only [C₁,V,T]
          field_simp [hc.ne',hl.ne',ht.ne',hf.ne']
    have herr := (scale_error_le hX hz hlo hu).trans (by
      change C₂*(X:ℝ)/l^2 ≤ C₂*(V*T)
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hV c2)
    have H := pairSieve_finite_bound X h' z (z^10) (Nat.pow_pos (by omega))
    calc
      _ ≤ (X : ℝ)/G + (((z : ℝ)^10)^4 + (z : ℝ)+1) := by
        simpa only [Nat.cast_pow,add_assoc] using H
      _ ≤ C₁*(V*T)+ C₂*(V*T) := add_le_add hmain herr
      _ ≤ _ := by rw [←add_mul]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right c3) (by positivity)
  · have hsmall : l^2 ≤ C₃ := pow_le_pow_left₀ hl.le (small_scale_log_le X hX (by omega)) 2
    have hcard : ((shiftedPrimes X h').card : ℝ) ≤ X := by
      have H := Finset.card_filter_le (Finset.range X) (fun r => Nat.Prime r ∧ Nat.Prime (r+h'))
      rw [Finset.card_range] at H
      exact_mod_cast H
    calc
      _ ≤ (X : ℝ) := hcard
      _ = V*l^2 := by dsimp only [V]; rw [div_mul_cancel₀ _ (by positivity)]
      _ ≤ V*C₃ := mul_le_mul_of_nonneg_left hsmall hv
      _ ≤ C₃*(V*T) := by rw [mul_comm V C₃]; exact mul_le_mul_of_nonneg_left hV c3
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg c1 c2)) (by positivity)

#print axioms shiftSieveEstimate_of_logMass

end NexusCert.Conj19

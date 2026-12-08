import NexusCert.FiniteEulerLower
import NexusCert.ElementarySieve
import NexusCert.FiniteSieveDenominator
import Mathlib.Tactic.NormNum

namespace NexusCert.PairSieveDenominator

open scoped BigOperators
open NexusCert.SelbergSquare
open NexusCert.FiniteSieveDenominator

def oddPrimes (z : ℕ) := (Finset.Icc 3 z).filter Nat.Prime
def roots (h p : ℕ) : ℕ := if p ∣ h then 1 else 2
noncomputable def density (P : Finset ℕ) (h p : ℕ) : ℝ :=
  if p ∈ P then (roots h p : ℝ)/p else 1/2

private theorem density_lt (z h p : ℕ) :
    0 < density (oddPrimes z) h p ∧ density (oddPrimes z) h p < 1 := by
  by_cases hp : p ∈ oddPrimes z
  · have H : (3 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have H0 : 0 < (p : ℝ) := by linarith
    simp only [density, if_pos hp, roots]
    by_cases hd : p ∣ h <;> simp only [hd, if_true, if_false, Nat.cast_ofNat, Nat.cast_one] <;>
      exact ⟨by positivity, (div_lt_one H0).mpr (by linarith)⟩
  · norm_num [density,hp]

private noncomputable def factor (p : ℕ) : ℝ := 1-(p : ℝ)⁻¹

private theorem factor_pos {p : ℕ} (hp : 2 ≤ p) : 0 < factor p := by
  unfold factor
  exact sub_pos.mpr ((inv_lt_one₀ (by exact_mod_cast (show 0 < p by omega))).mpr
    (by exact_mod_cast (show 1 < p by omega)))

private theorem odd_product_ge_half_log {z : ℕ} (hz : 2 ≤ z) :
    Real.log ((z : ℝ)+1)/2 ≤ ∏ p ∈ oddPrimes z, (factor p)⁻¹ := by
  have E : (Finset.Icc 1 z).filter Nat.Prime = insert 2 (oddPrimes z) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp0, hP⟩ := Finset.mem_filter.mp hp
      have h₂ := hP.two_le
      have hh := (Finset.mem_Icc.mp hp0).2
      by_cases e : p = 2
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hh⟩,hP⟩))
    · intro hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide,hz⟩,Nat.prime_two⟩
      · obtain ⟨hp0, hP⟩ := Finset.mem_filter.mp hp
        obtain ⟨h3,hh⟩ := Finset.mem_Icc.mp hp0
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hh⟩,hP⟩
  have h2 : (2 : ℕ) ∉ oddPrimes z := fun H => by
    have hp := (Finset.mem_Icc.mp (Finset.mem_filter.mp H).1).1
    omega
  have hE := NexusCert.FiniteEulerLower.log_lower_euler z
  rw [E, Finset.prod_insert h2] at hE
  norm_num at hE
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa [factor,mul_comm] using hE)

private theorem totient_product_real {h : ℕ} (hh : 0 < h) :
    (h.totient : ℝ)/h = ∏ p ∈ h.primeFactors, factor p := by
  have hr := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors h)
  push_cast at hr
  apply (div_eq_iff (by exact_mod_cast hh.ne' : (h : ℝ) ≠ 0)).2
  simpa only [factor,mul_comm (h : ℝ)] using hr

private theorem loss_ge_totient {z h : ℕ} (hh : 0 < h) :
    (h.totient : ℝ)/h ≤ ∏ p ∈ oddPrimes z, (if p ∣ h then factor p else 1) := by
  let S := (oddPrimes z).filter fun p => p ∣ h
  have hf : S ⊆ h.primeFactors := by
    intro p hp
    obtain ⟨hp0, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hp0).2,hd,hh.ne'⟩
  have hD (p : ℕ) (hp : p ∈ h.primeFactors) : 0 < factor p ∧ factor p ≤ 1 :=
    ⟨factor_pos (Nat.mem_primeFactors.mp hp).1.two_le,
      sub_le_self _ (by positivity)⟩
  rw [totient_product_real hh, ← Finset.prod_filter]
  change (∏ p ∈ h.primeFactors, factor p) ≤ ∏ p ∈ S, factor p
  have hr := Finset.prod_sdiff (f := factor) hf
  rw [← hr]
  have hX : (∏ p ∈ h.primeFactors \ S, factor p) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => (hD p (Finset.mem_sdiff.mp hp).1).1.le)
      (fun p hp => (hD p (Finset.mem_sdiff.mp hp).1).2)
  calc
    _ ≤ 1*(∏ p ∈ S, factor p) := mul_le_mul_of_nonneg_right hX
      (Finset.prod_nonneg (fun p hp => (hD p (hf hp)).1.le))
    _ = _ := one_mul _

private theorem local_product_lower (z h : ℕ) :
    ((∏ p ∈ oddPrimes z, (factor p)⁻¹)^2) *
        (∏ p ∈ oddPrimes z, if p ∣ h then factor p else 1) ≤
      ∏ p ∈ oddPrimes z, (1-density (oddPrimes z) h p)⁻¹ := by
  rw [pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hf := factor_pos (show 2 ≤ p by omega)
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
      (by split_ifs <;> positivity)
  · intro p hp
    have h3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
    have hpr0 : 0 < (p : ℝ) := by linarith
    have hf := factor_pos (show 2 ≤ p by omega)
    by_cases hd : p ∣ h
    · simp only [hd,if_true,density,hp,roots,Nat.cast_one,one_div]
      change (factor p)⁻¹*(factor p)⁻¹*factor p ≤ (factor p)⁻¹
      rw [mul_assoc, inv_mul_cancel₀ hf.ne',mul_one]
    · simp only [hd,if_false,density,hp,roots,Nat.cast_ofNat,mul_one]
      have h2p : 0 < (1:ℝ)-2/p := by rw [sub_pos,div_lt_one hpr0]; linarith
      rw [← mul_inv]
      apply inv_anti₀ h2p
      unfold factor
      rw [div_eq_mul_inv]
      nlinarith [sq_nonneg ((p : ℝ)⁻¹)]

private theorem expected_cost_le {z h : ℕ} (hz : 0 < z) :
    (∑ p ∈ oddPrimes z, Real.log (p : ℝ)*density (oddPrimes z) h p) ≤ 4*Real.log (z : ℝ) := by
  let P := (Finset.Icc 1 z).filter Nat.Prime
  have hs : oddPrimes z ⊆ P := by
    intro p hp
    obtain ⟨hp0, hP⟩ := Finset.mem_filter.mp hp
    obtain ⟨h3,hh⟩ := Finset.mem_Icc.mp hp0
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hh⟩,hP⟩
  have H (p : ℕ) (hp : p ∈ P) : 0 ≤ Real.log (p : ℝ)/p := by
    have h₁ := (Finset.mem_filter.mp hp).2.one_lt
    apply div_nonneg
    · exact Real.log_nonneg (by exact_mod_cast h₁.le)
    · positivity
  calc
    _ ≤ ∑ p ∈ oddPrimes z, 2*(Real.log (p : ℝ)/p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hP := (Finset.mem_filter.mp (hs hp)).2
      have hρ : density (oddPrimes z) h p ≤ (2:ℝ)/p := by
        unfold density roots
        rw [if_pos hp]
        apply div_le_div_of_nonneg_right _ (by positivity)
        split_ifs <;> norm_num
      rw [← mul_div_assoc, mul_comm 2, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hρ (Real.log_nonneg (by exact_mod_cast hP.one_lt.le))
    _ = 2 * ∑ p ∈ oddPrimes z, Real.log (p : ℝ)/p := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ∑ p ∈ P, Real.log (p : ℝ)/p :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs (fun p hp _ => H p hp)) (by norm_num)
    _ ≤ 2 * (2*Real.log (z : ℝ)) :=
      mul_le_mul_of_nonneg_left (NexusCert.ElementarySieve.sum_log_primes_div_le z hz) (by norm_num)
    _ = _ := by ring

private theorem prod_loss_bound {z h : ℕ} (hz : 2 ≤ z) (hh : 0 < h) :
    (Real.log ((z : ℝ)+1)/2)^2*((h.totient : ℝ)/h) ≤
      ∏ p ∈ oddPrimes z, (1-density (oddPrimes z) h p)⁻¹ := by
  have hz' : 0 ≤ Real.log ((z : ℝ)+1)/2 :=
    div_nonneg (Real.log_nonneg (by linarith [show (0:ℝ) ≤ (z:ℝ) by positivity])) (by norm_num)
  have hl := odd_product_ge_half_log hz
  have hL := loss_ge_totient (z := z) hh
  have hE := local_product_lower z h
  have hf : 0 ≤ ((h.totient : ℝ)/h) := by positivity
  have hP2 : (Real.log ((z : ℝ)+1)/2)^2 ≤ (∏ p ∈ oddPrimes z, (factor p)⁻¹)^2 :=
    (pow_le_pow_left₀ hz' hl 2)
  calc
    _ ≤ ((∏ p ∈ oddPrimes z, (factor p)⁻¹)^2)*((h.totient : ℝ)/h) :=
      mul_le_mul_of_nonneg_right hP2 hf
    _ ≤ ((∏ p ∈ oddPrimes z, (factor p)⁻¹)^2) * (∏ p ∈ oddPrimes z, if p ∣ h then factor p else 1) :=
      mul_le_mul_of_nonneg_left hL (sq_nonneg _)
    _ ≤ _ := hE

private theorem product_filter_eq_log_filter (z L : ℕ) (hL : 0 < L) :
    (oddPrimes z).powerset.filter (fun S => (∏ p ∈ S, p) ≤ L) =
      (oddPrimes z).powerset.filter (fun S => cost (fun p : ℕ => Real.log (p : ℝ)) S ≤ Real.log (L : ℝ)) := by
  ext S
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hS,h⟩ <;> refine ⟨hS, ?_⟩
  all_goals
    have H (p : ℕ) (hp : p ∈ S) : (0 : ℝ) < p := by
      exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2.pos
    have hne : 0 < (∏ p ∈ S, (p : ℝ)) := Finset.prod_pos H
    have hL' : 0 < (L : ℝ) := by exact_mod_cast hL
    have he := (Real.log_le_log_iff hne hL')
    rw [Real.log_prod (fun p hp => (H p hp).ne'), ← Nat.cast_prod] at he
  · exact he.mpr (by exact_mod_cast h)
  · have B := he.mp h
    exact_mod_cast B

/-- Elementary pair-sieve denominator with no Mertens dependency. -/
theorem pair_sieve_denominator_lower {z h L : ℕ} (hz : 2 ≤ z) (hh : 0 < h)
    (hL : 1 < L) (hcut : 8*Real.log (z : ℝ) ≤ Real.log (L : ℝ)) :
    (Real.log ((z : ℝ)+1))^2*((h.totient : ℝ)/h)/8 ≤
      ∑ S ∈ (oddPrimes z).powerset.filter (fun S => (∏ p ∈ S, p) ≤ L),
        (sieveWeight (density (oddPrimes z) h) S)⁻¹ := by
  have hLR : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast hL)
  have hk (p : ℕ) : 0 ≤ Real.log (p : ℝ) := by
    by_cases h : p = 0
    · simp [h]
    · apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ p by omega)
  have hM :
      (∑ p ∈ oddPrimes z, Real.log (p : ℝ)*density (oddPrimes z) h p) /
        Real.log (L : ℝ) ≤ (1/2 : ℝ) := by
    refine (div_le_iff₀ hLR).mpr ?_
    have hE := expected_cost_le (h := h) (show 0 < z by omega)
    linarith
  have hG := selberg_denominator_lower (oddPrimes z) (density (oddPrimes z) h)
    (fun p : ℕ => Real.log (p : ℝ)) (Real.log (L : ℝ)) (density_lt z h) hk hLR
  rw [← product_filter_eq_log_filter z L (by omega)] at hG
  calc
    _ = (1/2 : ℝ)*((Real.log ((z : ℝ)+1)/2)^2*((h.totient : ℝ)/h)) := by ring
    _ ≤ (1/2 : ℝ)*(∏ p ∈ oddPrimes z, (1-density (oddPrimes z) h p)⁻¹) :=
      mul_le_mul_of_nonneg_left (prod_loss_bound hz hh) (by norm_num)
    _ ≤ _ := le_trans (mul_le_mul_of_nonneg_right (by linarith [hM])
        (Finset.prod_nonneg (fun p _ => inv_nonneg.mpr (sub_nonneg.mpr (density_lt z h p).2.le)))) hG

#print axioms pair_sieve_denominator_lower
end NexusCert.PairSieveDenominator

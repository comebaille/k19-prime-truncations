import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace NexusCert.ElementarySieve

private def twoFactor (n : ℕ) : ℕ := if 2 ∣ n then 2 else 1

private theorem twoFactor_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    twoFactor (a*b) = twoFactor a * twoFactor b := by
  unfold twoFactor
  simp only [Nat.prime_two.dvd_mul]
  by_cases ha : 2 ∣ a
  · have hb : ¬ 2 ∣ b := by
      intro hb
      have hh := Nat.dvd_gcd ha hb
      rw [h.gcd_eq_one] at hh
      omega
    simp [ha, hb]
  · by_cases hb : 2 ∣ b <;> simp [ha, hb]

/-- A crude uniform lower bound for Euler's totient, sufficient for
summability of the singular-series factors in a pair sieve. -/
theorem le_twoFactor_totient_sq (n : ℕ) :
    n ≤ twoFactor n * (Nat.totient n)^2 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [twoFactor]
  | prime_pow p k hp =>
    cases k with
    | zero => norm_num [twoFactor]
    | succ k =>
      have hpow : p^k ≤ (p^k)^2 := by
        have hn : 1 ≤ p^k := Nat.pow_pos hp.pos
        nlinarith
      have hfactor : twoFactor (p^(k+1)) = if p = 2 then 2 else 1 := by
        unfold twoFactor
        by_cases Hp : p = 2
        · subst p
          simp [pow_succ]
        · have hd : ¬ 2 ∣ p^(k+1) := by
            intro hd
            have d := Nat.prime_two.dvd_of_dvd_pow hd
            exact Hp ((hp.dvd_iff_eq Nat.prime_two.ne_one).mp d)
          simp [Hp, hd]
      have hpbd : p ≤ (if p = 2 then 2 else 1) * (p - 1)^2 := by
        by_cases H : p = 2
        · simp [H]
        · simp only [H, if_false, one_mul]
          have hp2 := hp.two_le
          have hp3 : 3 ≤ p := by omega
          obtain ⟨t, rfl⟩ : ∃ t, p = t + 3 := ⟨p-3, by omega⟩
          have hsub : t + 3 - 1 = t + 2 := by omega
          rw [hsub]
          nlinarith
      rw [hfactor, Nat.totient_prime_pow_succ hp, pow_succ]
      calc
        _ ≤ (p^k)^2 * ((if p = 2 then 2 else 1) * (p - 1)^2) := Nat.mul_le_mul hpow hpbd
        _ = _ := by ring
  | coprime a b ha hb hco hA hB =>
    rw [twoFactor_mul_of_coprime hco, Nat.totient_mul hco]
    exact (Nat.mul_le_mul hA hB).trans_eq (by ring)

/-- Integer form of phi(n) ≥ sqrt(n/2). -/
theorem le_two_totient_sq (n : ℕ) : n ≤ 2 * (Nat.totient n)^2 := by
  apply (le_twoFactor_totient_sq n).trans
  apply Nat.mul_le_mul_right
  unfold twoFactor
  split <;> omega

#print axioms le_two_totient_sq


open scoped BigOperators

theorem reciprocal_nat_mul_totient_le_telescope {n : ℕ} (hn : 0 < n) :
    1 / ((n : ℝ) * (Nat.totient n : ℝ)) ≤
      8 * ((Real.sqrt (n : ℝ))⁻¹ - (Real.sqrt ((n : ℝ) + 1))⁻¹) := by
  let x := Real.sqrt (n : ℝ)
  let y := Real.sqrt ((n : ℝ)+1)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have hx : 0 < x := Real.sqrt_pos.2 hn'
  have hy : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hxy : 0 < x+y := add_pos hx hy
  have hx2 : x^2 = (n : ℝ) := Real.sq_sqrt hn'.le
  have hy2 : y^2 = (n : ℝ)+1 := Real.sq_sqrt (by linarith)
  have hf : 0 < (Nat.totient n : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hn)
  have hphi : x ≤ 2*(Nat.totient n : ℝ) := by
    have H : (n : ℝ) ≤ 2*(Nat.totient n : ℝ)^2 := by exact_mod_cast le_two_totient_sq n
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith only [H, sq_nonneg (Nat.totient n : ℝ)]⟩
  have hratio : y ≤ (3/2)*x := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by nlinarith only [hx2, hn1]⟩
  have hprod : y*(x+y) ≤ 4*(n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hratio hxy.le
    have h2 := mul_le_mul_of_nonneg_left hratio hx.le
    nlinarith only [h1,h2,hx2]
  have hdiff : x⁻¹-y⁻¹ = 1/(x*y*(x+y)) := by
    calc
      _ = (y-x)/(x*y) := by field_simp [hx.ne', hy.ne']
      _ = _ := by
        apply (div_eq_div_iff (mul_ne_zero hx.ne' hy.ne')
          (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hxy.ne')).2
        have H : (y-x)*(x+y) = 1 := by nlinarith only [hx2,hy2]
        calc
          _ = (1:ℝ)*(x*y) := by
            rw [← H]
            ring
          _ = _ := rfl
  change 1 / ((n : ℝ) * ↑n.totient) ≤ 8*(x⁻¹-y⁻¹)
  rw [hdiff]
  calc
    _ ≤ 2/((n : ℝ)*x) := by
      apply (div_le_div_iff₀ (mul_pos hn' hf) (mul_pos hn' hx)).2
      simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_left hphi hn'.le
    _ ≤ _ := by
      rw [← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ (mul_pos hn' hx) (mul_pos (mul_pos hx hy) hxy)).2
      have hh := mul_le_mul_of_nonneg_left hprod hx.le
      linarith only [show x*(y*(x+y)) ≤ x*(4*(n : ℝ)) from hh]

theorem sum_reciprocal_nat_mul_totient_le (L : ℕ) :
    (∑ i ∈ Finset.range L, 1 / ((↑(i+1) : ℝ) * (Nat.totient (i+1) : ℝ))) ≤ 8 := by
  let a := fun i : ℕ => (Real.sqrt ((i : ℝ)+1))⁻¹
  have hh : ∀ i ∈ Finset.range L,
      1 / ((↑(i+1) : ℝ) * (Nat.totient (i+1) : ℝ)) ≤ 8*(a i - a (i+1)) := by
    intro i hi
    simpa only [a, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
      reciprocal_nat_mul_totient_le_telescope (Nat.succ_pos i)
  calc
    _ ≤ ∑ i ∈ Finset.range L, (8 : ℝ)*(a i - a (i+1)) := Finset.sum_le_sum hh
    _ = 8*(a 0 - a L) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ 8 := by
      have hzero : a 0 = 1 := by simp [a]
      have hp : 0 ≤ a L := inv_nonneg.mpr (Real.sqrt_nonneg _)
      linarith only [hzero,hp]

#print axioms reciprocal_nat_mul_totient_le_telescope
#print axioms sum_reciprocal_nat_mul_totient_le


/-- The count of positive multiples up to X, used when swapping divisors in
elementary arithmetic averages. -/
theorem card_Icc_dvd_eq_div (p X : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 X).filter (fun n => p ∣ n)).card = X/p := by
  apply le_antisymm
  · have H := Finset.card_le_card_of_injOn (s := (Finset.Icc 1 X).filter (fun n => p ∣ n))
        (t := Finset.range (X/p)) (fun n => n/p - 1) ?_ ?_
    · simpa using H
    · intro n h
      have ⟨hI,hd⟩ := Finset.mem_filter.mp h
      have ⟨h1,hX⟩ := Finset.mem_Icc.mp hI
      have hq : 0 < n/p := Nat.div_pos (Nat.le_of_dvd h1 hd) hp
      have hbound : n/p ≤ X/p := Nat.div_le_div_right hX
      exact Finset.mem_range.mpr ((Nat.sub_lt hq (by decide : 0 < 1)).trans_le hbound)
    · intro n hn m hm he
      have ⟨hni,hnd⟩ := Finset.mem_filter.mp hn
      have ⟨hmi,hmd⟩ := Finset.mem_filter.mp hm
      have hn' : 1 ≤ n := (Finset.mem_Icc.mp hni).1
      have hm' : 1 ≤ m := (Finset.mem_Icc.mp hmi).1
      have hn'' : n = p*(n/p) := by simpa [Nat.mod_eq_zero_of_dvd hnd] using (Nat.mod_add_div n p).symm
      have hm'' : m = p*(m/p) := by simpa [Nat.mod_eq_zero_of_dvd hmd] using (Nat.mod_add_div m p).symm
      have hnpos : 1 ≤ n/p := Nat.div_pos (Nat.le_of_dvd hn' hnd) hp
      have hmpos : 1 ≤ m/p := Nat.div_pos (Nat.le_of_dvd hm' hmd) hp
      change n/p - 1 = m/p - 1 at he
      have hh := congrArg (fun u : ℕ => u+1) he
      change n/p - 1 + 1 = m/p - 1 + 1 at hh
      rw [Nat.sub_add_cancel hnpos, Nat.sub_add_cancel hmpos] at hh
      exact hn''.trans ((congrArg (fun u => p*u) hh).trans hm''.symm)
  · have H := Finset.card_le_card_of_injOn (s := Finset.range (X/p))
        (t := (Finset.Icc 1 X).filter (fun n => p ∣ n)) (fun i => p*(i+1)) ?_ ?_
    · simpa using H
    · intro i hi
      have h : i+1 ≤ X/p := by have := Finset.mem_range.mp hi; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hp (by omega), by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp h⟩,
          dvd_mul_right _ _⟩
    · intro i _ j _ he
      have hd := Nat.eq_of_mul_eq_mul_left hp he
      omega

#print axioms card_Icc_dvd_eq_div

/-- Weighted finite prime harmonic bound, proved by counting multiples.
No prime number theorem or Mertens theorem is used. -/
theorem sum_log_primes_div_le (X : ℕ) (hX : 0 < X) :
    (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ) / p) ≤
      2 * Real.log (X : ℝ) := by
  let I := Finset.Icc 1 X
  let P := I.filter Nat.Prime
  have H (n : ℕ) (hn : n ∈ I) :
      (∑ p ∈ P, if p ∣ n then Real.log (p : ℝ) else 0) ≤ Real.log (n : ℝ) := by
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    have Hsub : (P.filter fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p hp
      have hh := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp hh.1).2,hh.2,hn0.ne'⟩
    have hloginn (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < (p : ℝ) :=
      by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    calc
      _ = ∑ p ∈ P.filter (fun p => p ∣ n), Real.log (p : ℝ) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ p ∈ n.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Hsub (fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_lt.le))
      _ = Real.log (∏ p ∈ n.primeFactors, (p : ℝ)) :=
        (Real.log_prod (fun p hp => (hloginn p hp).ne')).symm
      _ ≤ _ := by
        apply Real.log_le_log (Finset.prod_pos (fun p hp => hloginn p hp))
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hn0 (Nat.prod_primeFactors_dvd n)
  have weighted :
      (∑ p ∈ P, ((X/p : ℕ) : ℝ) * Real.log (p : ℝ)) ≤ (X : ℝ)*Real.log (X : ℝ) := by
    calc
      _ = ∑ p ∈ P, ∑ n ∈ I, if p ∣ n then Real.log (p : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [← card_Icc_dvd_eq_div p X (Finset.mem_filter.mp hp).2.pos]
        rw [← Finset.sum_filter]
        simp only [I, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ n ∈ I, ∑ p ∈ P, if p ∣ n then Real.log (p : ℝ) else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ I, Real.log (n : ℝ) := Finset.sum_le_sum H
      _ ≤ ∑ n ∈ I, Real.log (X : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hI := Finset.mem_Icc.mp hn
        exact Real.log_le_log (by exact_mod_cast (show 0 < n from hI.1))
          (by exact_mod_cast hI.2)
      _ = _ := by simp [I, nsmul_eq_mul]
  have term (p : ℕ) (hp : p ∈ P) :
      ((X : ℝ)/2) * (Real.log (p : ℝ)/p) ≤ ((X/p : ℕ) : ℝ)*Real.log (p : ℝ) := by
    have ⟨hp0, hprime⟩ := Finset.mem_filter.mp hp
    have hple : p ≤ X := (Finset.mem_Icc.mp hp0).2
    have hpdiv : 1 ≤ X/p := Nat.div_pos hple hprime.pos
    have hmul : p ≤ p*(X/p) := by
      simpa using Nat.mul_le_mul_left p hpdiv
    have hfloor : X ≤ (X/p) * (2*p) := by
      calc
        X = X%p + p*(X/p) := (Nat.mod_add_div X p).symm
        _ ≤ p*(X/p) + p*(X/p) :=
          Nat.add_le_add (le_trans (Nat.mod_lt X hprime.pos).le hmul) (le_refl _)
        _ = _ := by ring
    have hreal : (X : ℝ)/(2*(p : ℝ)) ≤ ((X/p : ℕ) : ℝ) := by
      have hpr : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      apply (div_le_iff₀ (by positivity)).2
      exact_mod_cast hfloor
    have hz : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have h := mul_le_mul_of_nonneg_right hreal hz
    rw [div_mul_eq_mul_div, mul_comm (X : ℝ)] at h
    linarith only [h, show ((X : ℝ)/2) * (Real.log (p : ℝ)/p) =
                           Real.log (p : ℝ)*(X : ℝ)/(2*(p : ℝ)) by ring]
  have H' := (Finset.sum_le_sum term).trans weighted
  rw [← Finset.mul_sum] at H'
  have hx : 0 < (X : ℝ)/2 := by exact div_pos (by exact_mod_cast hX) (by norm_num)
  apply le_of_mul_le_mul_left _ hx
  calc
    _ ≤ (X : ℝ) * Real.log (X : ℝ) := H'
    _ = _ := by ring

#print axioms sum_log_primes_div_le

open scoped ArithmeticFunction.zeta

private noncomputable def invTotient : ArithmeticFunction ℝ :=
  ⟨fun n => (n.totient : ℝ)⁻¹, by simp⟩

private theorem invTotient_mult : invTotient.IsMultiplicative := by
  refine ⟨by simp [invTotient], ?_⟩
  intro m n h
  change (((m*n).totient : ℝ))⁻¹ = (m.totient : ℝ)⁻¹ * (n.totient : ℝ)⁻¹
  rw [Nat.totient_mul h, Nat.cast_mul, mul_inv]

private noncomputable def divisorInvTotient : ArithmeticFunction ℝ :=
  (↑ζ : ArithmeticFunction ℝ) * invTotient

private theorem divisorInvTotient_mult : divisorInvTotient.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul invTotient_mult

private theorem divisorInvTotient_eq_sum (n : ℕ) :
    divisorInvTotient n = ∑ d ∈ n.divisors, (d.totient : ℝ)⁻¹ :=
  ArithmeticFunction.coe_zeta_mul_apply

/-- Domination of the singular-series ratio by an elementary divisor sum.
It is enough to sum over all divisors; no Möbius inversion is required. -/
theorem totient_ratio_le_divisor_sum (n : ℕ) :
    (n : ℝ) / n.totient ≤ ∑ d ∈ n.divisors, (d.totient : ℝ)⁻¹ := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ k =>
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      have hp1 : 0 < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-1 from Nat.sub_pos_of_lt hp.one_lt)
      have Hs : ({1,p} : Finset ℕ) ⊆ (p^(k+1)).divisors := by
        intro a ha
        rcases Finset.mem_insert.mp ha with h | h
        · subst a
          exact Nat.mem_divisors.mpr ⟨one_dvd _, pow_ne_zero _ hp.ne_zero⟩
        · rw [Finset.mem_singleton] at h
          subst a
          exact Nat.mem_divisors.mpr ⟨by rw [pow_succ, mul_comm]; exact dvd_mul_right _ _,
            pow_ne_zero _ hp.ne_zero⟩
      have H := Finset.sum_le_sum_of_subset_of_nonneg Hs (fun d hd _ =>
        inv_nonneg.mpr (by positivity : 0 ≤ (d.totient : ℝ)))
      rw [Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton] at H
      simp only [Nat.totient_one, Nat.cast_one, inv_one, Nat.totient_prime hp] at H
      refine le_trans (le_of_eq ?_) H
      rw [Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, pow_succ]
      have hpn : (p : ℝ)^k ≠ 0 := pow_ne_zero _ hp0.ne'
      field_simp [hpn, hp1.ne']
      have hpo : 1 ≤ p := hp.one_lt.le
      rw [Nat.cast_sub hpo]
      ring
  | coprime a b _ha _hb hco hA hB =>
    rw [← divisorInvTotient_eq_sum a] at hA
    rw [← divisorInvTotient_eq_sum b] at hB
    rw [← divisorInvTotient_eq_sum (a*b), divisorInvTotient_mult.map_mul_of_coprime hco,
      Nat.totient_mul hco, Nat.cast_mul, Nat.cast_mul, ← div_mul_div_comm]
    exact mul_le_mul hA hB (by positivity) (hA.trans' (by positivity))

#print axioms totient_ratio_le_divisor_sum

/-- An explicit finite mean bound for Euler's totient ratio. -/
theorem sum_totient_ratio_Icc_le (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (n : ℝ) / n.totient) ≤ 8*(X : ℝ) := by
  let I := Finset.Icc 1 X
  have hdiv (n : ℕ) (hn : n ∈ I) :
      n.divisors = I.filter (fun d => d ∣ n) := by
    ext d
    have hI := Finset.mem_Icc.mp hn
    have hp : 0 < n := hI.1
    rw [Nat.mem_divisors, Finset.mem_filter]
    constructor
    · rintro ⟨hd,_⟩
      exact ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos hd hp, le_trans (Nat.le_of_dvd hp hd) hI.2⟩,hd⟩
    · rintro ⟨_,hd⟩
      exact ⟨hd,hp.ne'⟩
  have hi : I = (Finset.range X).image Nat.succ := by
    ext i
    simp only [I, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hi1,hiX⟩
      refine ⟨i-1, by omega, by omega⟩
    · rintro ⟨j,hj,rfl⟩
      omega
  have hsum : (∑ d ∈ I, 1/((d : ℝ)*(d.totient : ℝ))) ≤ 8 := by
    rw [hi, Finset.sum_image]
    · simpa only [Nat.succ_eq_add_one] using sum_reciprocal_nat_mul_totient_le X
    · intro a _ b _ hab
      exact Nat.succ.inj hab
  change (∑ n ∈ I, (n : ℝ)/n.totient) ≤ 8*(X : ℝ)
  calc
    _ ≤ ∑ n ∈ I, ∑ d ∈ n.divisors, (d.totient : ℝ)⁻¹ :=
      Finset.sum_le_sum (fun n _ => totient_ratio_le_divisor_sum n)
    _ = ∑ n ∈ I, ∑ d ∈ I, if d ∣ n then (d.totient : ℝ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [hdiv n hn, Finset.sum_filter]
    _ = ∑ d ∈ I, ∑ n ∈ I, if d ∣ n then (d.totient : ℝ)⁻¹ else 0 :=
      Finset.sum_comm
    _ = ∑ d ∈ I, ((X/d : ℕ) : ℝ) * (d.totient : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro d hd
      have hdp : 0 < d := (Finset.mem_Icc.mp hd).1
      rw [← Finset.sum_filter, ← card_Icc_dvd_eq_div d X hdp]
      simp only [I, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ I, (X : ℝ) * (1/((d : ℝ)*(d.totient : ℝ))) := by
      apply Finset.sum_le_sum
      intro d hd
      have dp : 0 < d := (Finset.mem_Icc.mp hd).1
      have dr : 0 < (d : ℝ) := by exact_mod_cast dp
      have hnat : (X/d)*d ≤ X := Nat.div_mul_le_self X d
      have H : ((X/d : ℕ) : ℝ) ≤ (X : ℝ)/d := by
        apply (le_div_iff₀ dr).2
        exact_mod_cast hnat
      calc
        _ ≤ ((X : ℝ)/d)*(d.totient : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right H (by positivity)
        _ = _ := by simp only [div_eq_mul_inv, mul_inv, one_mul, mul_assoc]
    _ = (X : ℝ) * (∑ d ∈ I, 1/((d : ℝ)*(d.totient : ℝ))) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      simpa only [mul_comm (X : ℝ) 8] using mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (X : ℝ))

theorem totient_ratio_mul_le (x t : ℕ) (hx : 0 < x) (ht : 0 < t) :
    ((x*t : ℕ) : ℝ) / (x*t).totient ≤
      ((x : ℝ)/x.totient) * ((t : ℝ)/t.totient) := by
  have hx' : 0 < (x.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hx
  have ht' : 0 < (t.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ht
  have H : (x.totient : ℝ)*(t.totient : ℝ) ≤ ((x*t).totient : ℝ) :=
    by exact_mod_cast Nat.totient_super_multiplicative x t
  calc
    _ ≤ ((x*t : ℕ) : ℝ) / ((x.totient : ℝ)*(t.totient : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hx' ht') H
    _ = _ := by rw [Nat.cast_mul, div_mul_div_comm]

#print axioms sum_totient_ratio_Icc_le
#print axioms totient_ratio_mul_le
end NexusCert.ElementarySieve

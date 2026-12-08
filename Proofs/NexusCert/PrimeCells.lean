import NexusCert.ConcreteCovariance

/- Entrées AP et crible explicitement laissées ouvertes. -/

namespace NexusCert.Conj19

open scoped BigOperators

theorem suffix_mod_mod (b n L j : ℕ) (h : j ≤ L) :
    (n % b^L) % b^j = n % b^j := by
  apply Nat.mod_mod_of_dvd
  exact pow_dvd_pow b h

theorem mod_mem_units (b L j n : ℕ) (hb : 0 < b) (hn : n ∈ units b L) :
    n % b^(j+1) ∈ units b (j+1) := by
  simp only [units, population, Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨Nat.mod_lt n (Nat.pow_pos hb), (suffix_gcd_eq n b j).trans hn.2⟩

theorem units_suffix_fiber_card (b L j a : ℕ) (hb : 0 < b) (hj : j+1 ≤ L)
    (ha : a ∈ units b (j+1)) :
    ((units b L).filter (fun n => n % b^(j+1) = a)).card = b^(L-(j+1)) := by
  have ha' : a < b^(j+1) ∧ a.gcd b = 1 := by
    simpa only [units, population, Finset.mem_filter, Finset.mem_range] using ha
  have hf : (units b L).filter (fun n => n % b^(j+1) = a) =
      (population b L).filter (fun n => n % b^(j+1) = a) := by
    ext n
    simp only [units, Finset.mem_filter, and_assoc]
    constructor
    · exact fun H => ⟨H.1, H.2.2⟩
    · intro H
      refine ⟨H.1, ?_, H.2⟩
      rw [← suffix_gcd_eq n b j, H.2, ha'.2]
  rw [hf]
  nth_rw 1 [show L = (j+1)+(L-(j+1)) by omega]
  exact suffix_fiber_card b (j+1) (L-(j+1)) a hb ha'.1

theorem units_card_lifts (b L j : ℕ) (hb : 0 < b) (hj : j+1 ≤ L) :
    (units b L).card = (units b (j+1)).card * b^(L-(j+1)) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun n => n % b^(j+1))
    (t := units b (j+1)) (fun n hn => mod_mem_units b L j n hb hn)]
  exact Finset.sum_const_nat (fun a ha => units_suffix_fiber_card b L j a hb hj ha)

theorem avg_suffix_projection (b L j : ℕ) (hb : 0 < b) (hj : j+1 ≤ L)
    (f : ℕ → ℝ) :
    avg (units b L) (fun n => f (n % b^(j+1))) = avg (units b (j+1)) f := by
  have hs : (∑ n ∈ units b L, f (n % b^(j+1))) =
      (b : ℝ)^(L-(j+1)) * ∑ a ∈ units b (j+1), f a := by
    rw [← Finset.sum_fiberwise_of_maps_to'
      (s := units b L) (t := units b (j+1))
      (g := fun n => n % b^(j+1)) (fun n hn => mod_mem_units b L j n hb hn) f,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_const, nsmul_eq_mul, units_suffix_fiber_card _ _ _ _ hb hj ha, Nat.cast_pow]
  unfold avg
  rw [hs, units_card_lifts _ _ _ hb hj, Nat.cast_mul, Nat.cast_pow, mul_comm ((b : ℝ)^_),
    mul_div_mul_right _ _ (by positivity : (b : ℝ)^(L-(j+1)) ≠ 0)]

theorem event_suffix_projection (b n L i : ℕ) (hi : i+1 ≤ L) :
    Event b (n % b^L) i ↔ Event b n i := by
  unfold Event
  rw [suffix_mod_mod b n L (i+1) hi]

end NexusCert.Conj19


namespace NexusCert.Conj19

open scoped BigOperators

/-- Primes of true length j+1 with residue coprime to the base. -/
def unitPrimeSection (b j : ℕ) : Finset ℕ :=
  (units b (j+1)).filter (fun n => Event b n j)

def primeCell (b i j a : ℕ) : Finset ℕ :=
  (unitPrimeSection b j).filter (fun n => n % b^(i+1) = a)

/-- This counts exactly the ordinary primes in [b^j,b^(j+1)) in the class a. -/
theorem mem_primeCell {b i j a p : ℕ} (ha : a ∈ units b (i+1)) :
    p ∈ primeCell b i j a ↔
      b^j ≤ p ∧ p < b^(j+1) ∧ Nat.Prime p ∧ p % b^(i+1) = a := by
  have ha' : a.gcd b = 1 := (Finset.mem_filter.mp ha).2
  simp only [primeCell, unitPrimeSection, units, population, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h
    have e : p % b^(j+1) = p := Nat.mod_eq_of_lt h.1.1.1
    have hp := h.1.2
    unfold Event at hp
    rw [e] at hp
    exact ⟨hp.1, h.1.1.1, hp.2, h.2⟩
  · rintro ⟨hlo, hhi, hp, hmod⟩
    refine ⟨⟨⟨hhi, ?_⟩, ?_⟩, hmod⟩
    · rw [← suffix_gcd_eq p b i, hmod, ha']
    · unfold Event
      rw [Nat.mod_eq_of_lt hhi]
      exact ⟨hlo, hp⟩

noncomputable def cellProb (b i j a : ℕ) : ℝ :=
  ((primeCell b i j a).card : ℝ) / (b : ℝ)^(j-i)

noncomputable def marginal (b L j : ℕ) : ℝ := avg (units b L) (truncationIndicator b j)

noncomputable def joint (b L i j : ℕ) : ℝ :=
  avg (units b L) (fun n => truncationIndicator b i n * truncationIndicator b j n)

theorem indicator_suffix_projection (b n L i : ℕ) (h : i+1 ≤ L) :
    truncationIndicator b i (n % b^L) = truncationIndicator b i n := by
  unfold truncationIndicator
  by_cases hn : Event b n i
  · have hn' := (event_suffix_projection b n L i h).mpr hn
    simp [hn, hn']
  · have hn' : ¬Event b (n % b^L) i := fun hi => hn ((event_suffix_projection b n L i h).mp hi)
    simp [hn, hn']

theorem marginal_projection (b L j : ℕ) (hb : 0 < b) (h : j+1 ≤ L) :
    marginal b L j = marginal b (j+1) j := by
  unfold marginal
  have H := avg_suffix_projection b L j hb h (truncationIndicator b j)
  simp_rw [indicator_suffix_projection b _ (j+1) j (by omega)] at H
  exact H

theorem joint_projection (b L i j : ℕ) (hb : 0 < b) (hij : i ≤ j) (h : j+1 ≤ L) :
    joint b L i j = joint b (j+1) i j := by
  unfold joint
  have H := avg_suffix_projection b L j hb h (fun n => truncationIndicator b i n * truncationIndicator b j n)
  simp_rw [indicator_suffix_projection b _ (j+1) i (by omega),
    indicator_suffix_projection b _ (j+1) j (by omega)] at H
  exact H

/-- Exact averaging over all admissible classes of an earlier suffix. -/
theorem avg_prime_lifts (b i j : ℕ) (hb : 0 < b) (hij : i ≤ j) (f : ℕ → ℝ) :
    avg (units b (j+1)) (fun n => f (n % b^(i+1)) * truncationIndicator b j n) =
      avg (units b (i+1)) (fun a => f a * cellProb b i j a) := by
  have hsection : (∑ n ∈ units b (j+1), f (n % b^(i+1)) * truncationIndicator b j n) =
      ∑ n ∈ unitPrimeSection b j, f (n % b^(i+1)) := by
    rw [unitPrimeSection, Finset.sum_filter]
    simp_rw [truncationIndicator, mul_ite, mul_one, mul_zero]
  have hcount : (∑ n ∈ unitPrimeSection b j, f (n % b^(i+1))) =
      ∑ a ∈ units b (i+1), f a * ((primeCell b i j a).card : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to' (s := unitPrimeSection b j) (t := units b (i+1))
      (g := fun n => n % b^(i+1))
      (fun n hn => mod_mem_units b (j+1) i n hb (Finset.mem_filter.mp hn).1) f]
    exact Finset.sum_congr rfl (fun a _ => by simp [primeCell, nsmul_eq_mul, mul_comm])
  have hnorm := units_card_lifts b (j+1) i hb (by omega)
  rw [show j+1-(i+1) = j-i by omega] at hnorm
  unfold avg cellProb
  rw [hsection, hcount, hnorm, Nat.cast_mul, Nat.cast_pow, div_mul_eq_div_div_swap,
    Finset.sum_div]
  simp_rw [mul_div_assoc]

theorem marginal_cells (b L i j : ℕ) (hb : 0 < b) (hij : i ≤ j) (hj : j+1 ≤ L) :
    marginal b L j = avg (units b (i+1)) (cellProb b i j) := by
  rw [marginal_projection b L j hb hj]
  simpa only [one_mul, marginal] using avg_prime_lifts b i j hb hij (fun _ => 1)

theorem joint_cells (b L i j : ℕ) (hb : 0 < b) (hij : i ≤ j) (hj : j+1 ≤ L) :
    joint b L i j =
      avg (units b (i+1)) (fun a => truncationIndicator b i a * cellProb b i j a) := by
  rw [joint_projection b L i j hb hij hj]
  simpa only [indicator_suffix_projection b _ (i+1) i le_rfl, joint] using
    avg_prime_lifts b i j hb hij (truncationIndicator b i)

theorem truncationIndicator_nonneg (b j n : ℕ) : 0 ≤ truncationIndicator b j n := by
  unfold truncationIndicator
  split <;> norm_num

theorem truncationIndicator_le_one (b j n : ℕ) : truncationIndicator b j n ≤ 1 := by
  unfold truncationIndicator
  split <;> norm_num

theorem marginal_interval (b L j : ℕ) : 0 ≤ marginal b L j ∧ marginal b L j ≤ 1 :=
  avg_in_unit_interval _ _ (fun n _ => ⟨truncationIndicator_nonneg b j n, truncationIndicator_le_one b j n⟩)

theorem indicator_eq_general (b j : ℕ) :
    truncationIndicator b j = indicator (fun n => Event b n j) := by
  funext n
  by_cases h : Event b n j <;> simp [truncationIndicator, indicator, h]

theorem eventCov_raw_moments (b L i j : ℕ) (hb : 2 ≤ b) (hL : 0 < L) :
    eventCov b L i j = joint b L i j - marginal b L i * marginal b L j := by
  unfold eventCov joint marginal
  rw [weightedCov_raw _ _ ?_, weightedMean_eq_avg, weightedMean_eq_avg, weightedMean_eq_avg]
  simpa only [one_div] using uniform_weight_norm (units b L) (units_nonempty b L hb hL)

theorem eventProb_eq_marginal (b L j : ℕ) :
    eventProb (units b L) (fun _ => ((units b L).card : ℝ)⁻¹) (fun n => Event b n j)
      = marginal b L j := by
  rw [eventProb, weightedMean_eq_avg, ← indicator_eq_general, marginal]

theorem eventProb_pair_eq_joint (b L i j : ℕ) :
    eventProb (units b L) (fun _ => ((units b L).card : ℝ)⁻¹)
        (fun n => Event b n i ∧ Event b n j) = joint b L i j := by
  rw [eventProb, weightedMean_eq_avg, joint]
  congr 1
  funext n
  by_cases hi : Event b n i <;> by_cases hj : Event b n j <;>
    simp [indicator, truncationIndicator, hi, hj]

end NexusCert.Conj19


namespace NexusCert.Conj19

open scoped BigOperators

theorem avg_constant_real (s : Finset ℕ) (hs : s.Nonempty) (c : ℝ) :
    avg s (fun _ => c) = c := by
  have hh : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  simp [avg, nsmul_eq_mul, mul_div_cancel_left₀, mul_comm, hh]

theorem avg_sub_real (s : Finset ℕ) (f g : ℕ → ℝ) :
    avg s (fun a => f a - g a) = avg s f - avg s g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_mul_constant (s : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    avg s (fun a => f a * c) = avg s f * c := by
  rw [avg, avg, ← Finset.sum_mul]
  ring

theorem avg_abs_le_weighted (s : Finset ℕ) (w f : ℕ → ℝ) (D : ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (hf : ∀ a ∈ s, |f a| ≤ D) :
    |avg s (fun a => w a * f a)| ≤ D * avg s w := by
  have hh : (0 : ℝ) ≤ s.card := by positivity
  unfold avg
  rw [abs_div, abs_of_nonneg hh, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hh
  calc
    _ ≤ ∑ a ∈ s, |w a * f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ s, D * w a := by
      apply Finset.sum_le_sum
      intro a ha
      rw [abs_mul, abs_of_nonneg (hw a ha), mul_comm D (w a)]
      exact mul_le_mul_of_nonneg_left (hf a ha) (hw a ha)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem avg_abs_le_const (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℝ) (c D : ℝ)
    (h : ∀ a ∈ s, |f a - c| ≤ D) :
    |avg s f - c| ≤ D := by
  have H := avg_abs_le_weighted s (fun _ => 1) (fun a => f a - c) D (fun _ _ => zero_le_one) h
  simpa only [one_mul, avg_sub_real, avg_constant_real s hs, mul_one] using H

/-- Uniform prime-count estimate in a genuine suffix class.
This is the AP input, not a conclusion of this file. -/
def FarCellEstimate : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ E : ℝ, 0 ≤ E ∧
    ∀ i j : ℕ, 20*(i+1) ≤ j+1 → ∀ a ∈ units b (i+1),
      |cellProb b i j a - mainMean b / ((j : ℝ)+1)| ≤ E / (((j : ℝ)+1)^2)

/-- Finite set of the longer primes with a shorter true prime suffix. -/
def primeSuffixPairs (b i j : ℕ) : Finset ℕ :=
  (unitPrimeSection b j).filter (fun n => Event b n i)

/-- Upper bound on the number of near prime pairs.
This is the sieve input, not a conclusion of this file. -/
def NearPairCountEstimate : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ B : ℝ, 0 ≤ B ∧
    ∀ i j : ℕ, i < j → j+1 < 20*(i+1) →
      ((primeSuffixPairs b i j).card : ℝ) ≤
        (units b (j+1)).card * (B / (((i : ℝ)+1)^2))

theorem numerator_joint (b L i j : ℕ) (hb : 0 < b) (hij : i ≤ j) (hj : j+1 ≤ L) :
    joint b L i j = ((primeSuffixPairs b i j).card : ℝ) / (units b (j+1)).card := by
  have hip := eventProb_uniform_eq_card (units b (j+1)) (fun n => Event b n i ∧ Event b n j)
  simp only [one_div] at hip
  rw [joint_projection b L i j hb hij hj, ← eventProb_pair_eq_joint, hip]
  have hset : ((units b (j+1)).filter (fun n => Event b n i ∧ Event b n j)) =
      primeSuffixPairs b i j := by
    ext n
    simp only [primeSuffixPairs, unitPrimeSection, Finset.mem_filter]
    tauto
  rw [hset]

theorem marginal_asymp_of_far (hf : FarCellEstimate) :
    ∀ b : ℕ, 2 ≤ b → ∃ D : ℝ, 0 ≤ D ∧ ∀ L j : ℕ, j < L →
      |marginal b L j - mainMean b / ((j : ℝ)+1)| ≤ D / (((j : ℝ)+1)^2) := by
  intro b hb
  obtain ⟨E,hE,hap⟩ := hf b hb
  let D := E + 400*(1+|mainMean b|)
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro L j hj
  have hpos : 0 < (j : ℝ)+1 := by positivity
  have hge : 1 ≤ (j : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  by_cases h : 20 ≤ j+1
  · rw [marginal_cells b L 0 j (by omega) (by omega) (by omega)]
    have hac := avg_abs_le_const (units b (0+1)) (units_nonempty b (0+1) hb (by decide))
      (cellProb b 0 j) (mainMean b / ((j : ℝ)+1)) (E / (((j : ℝ)+1)^2))
      (hap 0 j (by simpa using h))
    exact hac.trans (div_le_div_of_nonneg_right (by dsimp [D]; exact le_add_of_nonneg_right (by positivity) : E ≤ D) (by positivity))
  · have hsmall : (j : ℝ)+1 ≤ 20 := by
      exact_mod_cast (show j+1 ≤ 20 by omega)
    have hsq : ((j : ℝ)+1)^2 ≤ 400 := by
      nlinarith [mul_nonneg (show 0 ≤ 20-((j : ℝ)+1) by linarith) (show 0 ≤ 20+((j : ℝ)+1) by positivity)]
    obtain ⟨p0,p1⟩ := marginal_interval b L j
    have hab : |marginal b L j - mainMean b / ((j : ℝ)+1)| ≤ 1+|mainMean b| := by
      calc
        _ ≤ |marginal b L j| + |mainMean b / ((j : ℝ)+1)| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le (marginal b L j) (-(mainMean b / ((j : ℝ)+1)))
        _ ≤ _ := by
          rw [abs_of_nonneg p0, abs_div, abs_of_pos hpos]
          exact add_le_add p1 (div_le_self (abs_nonneg _) hge)
    refine hab.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (by dsimp [D]; linarith)

theorem marginal_le_envelope (b L j : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : |marginal b L j - mainMean b / ((j : ℝ)+1)| ≤ D / (((j : ℝ)+1)^2)) :
    marginal b L j ≤ (|mainMean b| + D) / ((j : ℝ)+1) := by
  have h₁ := (abs_le.mp h).2
  have hp : 0 < (j : ℝ)+1 := by positivity
  have h₂ : mainMean b / ((j : ℝ)+1) ≤ |mainMean b| / ((j : ℝ)+1) :=
    div_le_div_of_nonneg_right (le_abs_self _) hp.le
  have h₃ : D / (((j : ℝ)+1)^2) ≤ D / ((j : ℝ)+1) := by
    refine div_le_div_of_nonneg_left hD hp ?_
    nlinarith [sq_nonneg (j : ℝ), show 0 ≤ (j : ℝ) by positivity]
  rw [add_div]
  linarith

theorem unit_mean_of_far (hf : FarCellEstimate) : UnitMeanBound := by
  intro b hb
  obtain ⟨D,hD,ha⟩ := marginal_asymp_of_far hf b hb
  refine ⟨|mainMean b|+2*D, by positivity, 1, ?_⟩
  intro L hL
  have H := weighted_mean_events_log (units b L) (fun _ => ((units b L).card : ℝ)⁻¹)
    (fun j n => Event b n j) (mainMean b) D hD L (by omega)
    (fun j hj => by rw [eventProb_eq_marginal]; exact ha L j hj)
  simpa only [← indicator_eq_general, ← count_indicator_sum, weightedMean_eq_avg] using H

theorem abs_far_covariance (b L i j : ℕ) (hb : 2 ≤ b) (hij : i ≤ j) (hj : j < L)
    (P : ℝ) (hP : ∀ a ∈ units b (i+1), |cellProb b i j a - marginal b L j| ≤ P) :
    |eventCov b L i j| ≤ P * marginal b L i := by
  rw [eventCov_raw_moments b L i j hb (by omega), joint_cells b L i j (by omega) hij (by omega),
    marginal_projection b L i (by omega) (by omega)]
  let s := units b (i+1)
  let w := truncationIndicator b i
  let f := cellProb b i j
  let c := marginal b L j
  change |avg s (fun a => w a * f a) - avg s w * c| ≤ P * avg s w
  rw [← avg_mul_constant, ← avg_sub_real]
  simp_rw [← mul_sub]
  exact avg_abs_le_weighted s w (fun a => f a-c) P (fun a _ => truncationIndicator_nonneg b i a) hP

/-- Full finite-probabilistic step from two concrete statements about ordinary primes. -/
theorem event_estimates_of_cell_and_pair (hf : FarCellEstimate) (hn : NearPairCountEstimate) :
    EventCovarianceEstimates := by
  intro b hb
  obtain ⟨E,hE,hfar⟩ := hf b hb
  obtain ⟨B,hB,hnear⟩ := hn b hb
  obtain ⟨D,hD,hmarg⟩ := marginal_asymp_of_far hf b hb
  let A := |mainMean b| + D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm : ∀ L i : ℕ, i < L → marginal b L i ≤ A / ((i : ℝ)+1) :=
    fun L i hi => marginal_le_envelope b L i D hD (hmarg L i hi)
  refine ⟨A,B+A^2,(E+D)*A,hA,by positivity,by positivity,1,?_⟩
  intro L hL
  let s := units b L
  let w : ℕ → ℝ := fun _ => ((units b L).card : ℝ)⁻¹
  have hw : ∀ n ∈ s, 0 ≤ w n := fun _ _ => by dsimp [w]; positivity
  have hs : s.Nonempty := units_nonempty b L hb (by omega)
  have hnorm : (∑ n ∈ s, w n) = 1 := by simpa only [s, w, one_div] using uniform_weight_norm s hs
  constructor
  · intro i hi
    have hd := weighted_indicator_diagonal_le s w hnorm (fun n => Event b n i)
    simp only [← indicator_eq_general, eventProb_eq_marginal, s, w] at hd
    exact hd.trans (hm L i hi)
  constructor
  · intro i j hij hj hnj
    have hp : 0 < ((units b (j+1)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (units_nonempty b (j+1) hb (by omega))
    have hjoint : joint b L i j ≤ B / (((i : ℝ)+1)^2) := by
      rw [numerator_joint b L i j (by omega) hij.le (by omega)]
      exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using hnear i j hij hnj)
    have H := event_cov_near_of_joint s w hw (fun n => Event b n i) (fun n => Event b n j)
      i j hij.le A B hA (by simpa only [s,w,eventProb_eq_marginal] using hm L i (by omega))
      (by simpa only [s,w,eventProb_eq_marginal] using hm L j hj)
      (by simpa only [s,w,eventProb_pair_eq_joint] using hjoint)
    rw [eventCov_raw_moments b L i j hb (by omega)]
    simpa only [s,w,eventProb_pair_eq_joint,eventProb_eq_marginal] using H
  · intro i j hij hj hfj
    have hc : ∀ a ∈ units b (i+1), |cellProb b i j a - marginal b L j| ≤ (E+D) / (((j : ℝ)+1)^2) := by
      intro a ha
      let c := mainMean b / ((j : ℝ)+1)
      calc
        _ = |(cellProb b i j a-c) - (marginal b L j-c)| := by congr 1; ring
        _ ≤ |cellProb b i j a-c| + |marginal b L j-c| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (cellProb b i j a-c) (-(marginal b L j-c))
        _ ≤ _ := by rw [add_div]; exact add_le_add (hfar i j hfj a ha) (hmarg L j hj)
    calc
      _ ≤ ((E+D)/(((j : ℝ)+1)^2)) * marginal b L i :=
        abs_far_covariance b L i j hb hij.le hj _ hc
      _ ≤ ((E+D)/(((j : ℝ)+1)^2)) * (A / ((i : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (hm L i (by omega)) (by positivity)
      _ = _ := by rw [div_mul_div_comm]; ring

/-- Conditional only as a Lean theorem: both explicit arithmetic inputs remain to be formalized. -/
theorem conjecture19_of_far_ap_and_near_pairs (hfar : FarCellEstimate) (hnear : NearPairCountEstimate) :
    Statement :=
  statement_of_prime_inputs (unit_mean_of_far hfar) (event_estimates_of_cell_and_pair hfar hnear)

#print axioms units_suffix_fiber_card
#print axioms avg_suffix_projection
#print axioms mem_primeCell
#print axioms avg_prime_lifts
#print axioms numerator_joint
#print axioms unit_mean_of_far
#print axioms abs_far_covariance
#print axioms conjecture19_of_far_ap_and_near_pairs

end NexusCert.Conj19

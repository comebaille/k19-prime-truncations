import NexusCert.LargePowerfulWindow
import NexusCert.PublishedConvention

/-!
# K19: small powers need no independent analytic PNT
Refine a reduced class modulo `b^(i+1)` into all lifts modulo a power
above the large-modulus threshold. The refinement preserves the relative
error constant. Only the threshold in the second exponent is increased.
-/

namespace NexusCert.Conj19

open scoped BigOperators

/-- All reduced lifts of one canonical residue class. -/
def unitProgressionLifts (b i k a : ℕ) : Finset ℕ :=
  (units b (k+1)).filter (fun c => c % b^(i+1) = a)

/-- Exact partition: each prime in the coarser progression is assigned
to its own reduced residue modulo the finer power. -/
theorem primeCell_log_eq_sum_lifts {b i k j a : ℕ} (hb : 0 < b) (hik : i ≤ k) :
    (∑ p ∈ primeCell b i j a, Real.log (p : ℝ)) =
      ∑ c ∈ unitProgressionLifts b i k a, ∑ p ∈ primeCell b k j c, Real.log (p : ℝ) := by
  let s := primeCell b i j a
  let t := unitProgressionLifts b i k a
  have hmaps : ∀ p ∈ s, p % b^(k+1) ∈ t := by
    intro p hp
    have hu : p ∈ units b (j+1) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    refine Finset.mem_filter.mpr ⟨mod_mem_units b (j+1) k p hb hu, ?_⟩
    rw [suffix_mod_mod b p (k+1) (i+1) (by omega)]
    exact (Finset.mem_filter.mp hp).2
  change (∑ p ∈ s, Real.log (p : ℝ)) =
    ∑ c ∈ t, ∑ p ∈ primeCell b k j c, Real.log (p : ℝ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun p : ℕ => Real.log (p : ℝ))]
  apply Finset.sum_congr rfl
  intro c hc
  suffices hh : s.filter (fun p => p % b^(k+1) = c) = primeCell b k j c by rw [hh]
  ext p
  simp only [s, primeCell, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, hmod⟩
    exact ⟨hp,hmod⟩
  · rintro ⟨hp,hmod⟩
    refine ⟨⟨hp, ?_⟩,hmod⟩
    have hcmod : c % b^(i+1) = a := (Finset.mem_filter.mp hc).2
    rw [← suffix_mod_mod b p (k+1) (i+1) (by omega),hmod,hcmod]

/-- The expected prime mass is exactly multiplied by the number of lifts.
In `weighted_ap_normalization` this is Euler's totient identity for powers. -/
theorem progressionWindowMain_eq_mul_lift {b i k j : ℕ} (hb : 2 ≤ b)
    (hik : i ≤ k) (hkj : k ≤ j) :
    progressionWindowMain b i j = (b : ℝ)^(k-i) * progressionWindowMain b k j := by
  have hj : i ≤ j := hik.trans hkj
  have hA : progressionWindowMain b i j / (b : ℝ)^(j-i) = weightedMain b :=
    weighted_ap_normalization b i j hb hj
  have hB : progressionWindowMain b k j / (b : ℝ)^(j-k) = weightedMain b :=
    weighted_ap_normalization b k j hb hkj
  have hA' := (div_eq_iff (by positivity : (b : ℝ)^(j-i) ≠ 0)).mp hA
  have hB' := (div_eq_iff (by positivity : (b : ℝ)^(j-k) ≠ 0)).mp hB
  have hpow : (b : ℝ)^(j-i) = (b : ℝ)^(k-i) * (b : ℝ)^(j-k) := by
    rw [← pow_add, show k-i+(j-k) = j-i by omega]
  rw [hA',hB',hpow]
  ring

theorem sum_progressionWindowMain_lifts {b i k j a : ℕ} (hb : 2 ≤ b)
    (hik : i ≤ k) (hkj : k ≤ j) (ha : a ∈ units b (i+1)) :
    (∑ _c ∈ unitProgressionLifts b i k a, progressionWindowMain b k j) =
      progressionWindowMain b i j := by
  unfold unitProgressionLifts
  rw [Finset.sum_const, nsmul_eq_mul, units_suffix_fiber_card b (k+1) i a (by omega)
    (by omega) ha, Nat.cast_pow, show k+1-(i+1) = k-i by omega]
  exact (progressionWindowMain_eq_mul_lift hb hik hkj).symm

/-- A common relative error (here any `R`) survives coarsening unchanged. -/
theorem progressionWindowError_of_lifts {b i k j a : ℕ} (hb : 2 ≤ b)
    (hik : i ≤ k) (hkj : k ≤ j) (ha : a ∈ units b (i+1)) (R : ℝ)
    (H : ∀ c ∈ unitProgressionLifts b i k a,
       |(∑ p ∈ primeCell b k j c, Real.log (p : ℝ)) - progressionWindowMain b k j|
         ≤ R * progressionWindowMain b k j) :
    |(∑ p ∈ primeCell b i j a, Real.log (p : ℝ)) - progressionWindowMain b i j|
      ≤ R * progressionWindowMain b i j := by
  let t := unitProgressionLifts b i k a
  let w := fun c => ∑ p ∈ primeCell b k j c, Real.log (p : ℝ)
  let m := progressionWindowMain b k j
  have hw : (∑ p ∈ primeCell b i j a, Real.log (p : ℝ)) = ∑ c ∈ t, w c :=
    primeCell_log_eq_sum_lifts (by omega) hik
  have hm : (∑ _c ∈ t, m) = progressionWindowMain b i j :=
    sum_progressionWindowMain_lifts hb hik hkj ha
  calc
    _ = |∑ c ∈ t, (w c - m)| := by rw [Finset.sum_sub_distrib, hw, hm]
    _ ≤ ∑ c ∈ t, |w c - m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ t, R * m := Finset.sum_le_sum H
    _ = _ := by rw [← Finset.mul_sum, hm]

/-- Any fixed-base estimate valid on large enough modulus powers yields
the historic analytic contract on *all* powers, with the same E_b.
The coarsening threshold depends on the fixed base, as permitted by the type. -/
theorem powerfulProgressionWindow_of_large (H : LargePowerfulWindowRelative) :
    PowerfulProgressionWindow := by
  intro b hb
  obtain ⟨B,E,hE,N,hLarge⟩ := H b hb
  let K := Nat.log b B
  have hK : B < b^(K+1) := Nat.lt_pow_succ_log_self (by omega) B
  refine ⟨E,hE,max N (20*(K+1)),?_⟩
  intro i j hN hsep a ha
  let k := max i K
  have hKj : 20*(K+1) ≤ j+1 := (le_max_right _ _).trans hN
  have hik : i ≤ k := le_max_left _ _
  have hKk : K ≤ k := le_max_right _ _
  have hksep : 20*(k+1) ≤ j+1 := by
    by_cases hel : i ≤ K
    · simpa only [k,max_eq_right hel] using hKj
    · simpa only [k,max_eq_left (le_of_lt (lt_of_not_ge hel))] using hsep
  have hkJ : k ≤ j := by omega
  have hq : B < b^(k+1) :=
    hK.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  apply progressionWindowError_of_lifts hb hik hkJ ha (E/((j : ℝ)+1))
  intro c hc
  exact hLarge k j ((le_max_left _ _).trans hN) hksep hq c (Finset.mem_filter.mp hc).1

/-- The restriction to sufficiently large powers loses no information
about the eventual, relative, fixed-base estimate. -/
theorem largePowerfulWindowRelative_iff :
    LargePowerfulWindowRelative ↔ PowerfulProgressionWindow := by
  constructor
  · exact powerfulProgressionWindow_of_large
  · intro H b hb
    obtain ⟨E,hE,N,h⟩ := H b hb
    exact ⟨0,E,hE,N,fun i j hN hsep _ a ha => h i j hN hsep a ha⟩

/-- This is still a conditional Lean theorem: it does not prove the
large-power relative prime estimate from Thorner–Zaman. -/
theorem conjecture19_of_large_powerful_window (H : LargePowerfulWindowRelative) :
    Statement :=
  conjecture19_of_raw_relative_only (powerfulProgressionWindow_of_large H)

/-- The same conditional conclusion written with the literal convention of
formulas (2), (4) and Definition 1.1 in the preprint. -/
theorem published_conjecture19_of_large_powerful_window (H : LargePowerfulWindowRelative) :
    ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      |var (population b L) (fun n => (publishedCount b n : ℝ)) -
        coefficient b * (Real.log L)^2| ≤ C * Real.log L := by
  intro b hb
  obtain ⟨C,hC,L₀,hL₀⟩ := conjecture19_of_large_powerful_window H b hb
  refine ⟨C,hC,L₀,?_⟩
  intro L hL
  rw [← variance_eq_published_population b L hb]
  exact hL₀ L hL

#print axioms primeCell_log_eq_sum_lifts
#print axioms progressionWindowMain_eq_mul_lift
#print axioms sum_progressionWindowMain_lifts
#print axioms progressionWindowError_of_lifts
#print axioms powerfulProgressionWindow_of_large
#print axioms largePowerfulWindowRelative_iff
#print axioms conjecture19_of_large_powerful_window
#print axioms published_conjecture19_of_large_powerful_window
#check conjecture19_of_large_powerful_window

end NexusCert.Conj19

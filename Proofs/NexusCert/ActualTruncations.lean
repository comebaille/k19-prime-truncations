import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace NexusCert.Conj19

/-- At index j, the suffix has true length j+1. -/
def Event (b n j : ℕ) : Prop :=
  b^j ≤ n % b^(j+1) ∧ Nat.Prime (n % b^(j+1))

instance (b n j : ℕ) : Decidable (Event b n j) := by
  unfold Event
  infer_instance

/-- Count actual prime suffixes; do not count zero padding as additional events. -/
def count (b n L : ℕ) : ℕ :=
  ((Finset.range L).filter (Event b n)).card

theorem suffix_gcd_eq (n b j : ℕ) :
    Nat.gcd (n % b^(j+1)) b = Nat.gcd n b := by
  have hd : b ∣ b^(j+1) := by
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  rw [Nat.gcd_comm (n % b^(j+1)) b, Nat.gcd_rec b (n % b^(j+1)),
    Nat.mod_mod_of_dvd n hd, ← Nat.gcd_rec b n, Nat.gcd_comm b n]

theorem suffix_of_nonunit {b n j : ℕ} (h : Nat.gcd n b ≠ 1) (hj : Event b n j) :
    n % b^(j+1) = Nat.gcd n b := by
  have hd : Nat.gcd n b ∣ n % b^(j+1) := by
    rw [← suffix_gcd_eq n b j]
    exact Nat.gcd_dvd_left _ _
  exact ((hj.2.eq_one_or_self_of_dvd _ hd).resolve_left h).symm

theorem length_unique {b j k r : ℕ} (hb : 0 < b)
    (hj : b^j ≤ r ∧ r < b^(j+1)) (hk : b^k ≤ r ∧ r < b^(k+1)) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · have hpow : b^(j+1) ≤ b^k := Nat.pow_le_pow_right hb (Nat.succ_le_of_lt h)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hpow hk.1) hj.2)
  · exact h
  · have hpow : b^(k+1) ≤ b^j := Nat.pow_le_pow_right hb (Nat.succ_le_of_lt h)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hpow hj.1) hk.2)

/-- The nonunit stratum contains at most one prime truncation, for any length. -/
theorem count_nonunit_le_one {b n L : ℕ} (hb : 0 < b) (h : Nat.gcd n b ≠ 1) :
    count b n L ≤ 1 := by
  unfold count
  rw [Finset.card_le_one]
  intro j hj k hk
  have ej := (Finset.mem_filter.mp hj).2
  have ek := (Finset.mem_filter.mp hk).2
  have eqj := suffix_of_nonunit h ej
  have eqk := suffix_of_nonunit h ek
  have bp (i : ℕ) : 0 < b^(i+1) := Nat.pow_pos hb
  apply length_unique (b := b) (r := Nat.gcd n b) hb
  · exact ⟨eqj ▸ ej.1, eqj ▸ Nat.mod_lt n (bp j)⟩
  · exact ⟨eqk ▸ ek.1, eqk ▸ Nat.mod_lt n (bp k)⟩

open scoped BigOperators

def population (b L : ℕ) := Finset.range (b^L)

def units (b L : ℕ) := (population b L).filter (fun n => n.gcd b = 1)
def nonunits (b L : ℕ) := (population b L).filter (fun n => n.gcd b ≠ 1)

theorem card_units_eq_totient (b L : ℕ) (hL : 0 < L) :
    (units b L).card = (b^L).totient := by
  unfold units population
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  have dvd : b ∣ b^L := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  rw [← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hn
    exact ⟨hn.1, (hn.2.pow_right L).symm⟩
  · intro hn
    exact ⟨hn.1, hn.2.symm.of_dvd_right dvd⟩

theorem totient_power_succ (b k : ℕ) (hb : 0 < b) :
    (b^(k+1)).totient = b^k * b.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : b ∣ b^(k+1) := by
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left _ _
    have hg : (b^(k+1)).gcd b = b := Nat.gcd_eq_right_iff_dvd.mpr hd
    have H := Nat.totient_gcd_mul_totient_mul (b^(k+1)) b
    rw [hg, ← Nat.pow_succ, ih] at H
    apply Nat.eq_of_mul_eq_mul_left ((Nat.totient_pos).mpr hb)
    calc
      _ = (b^k * b.totient) * b.totient * b := H
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem units_prob (b L : ℕ) (hb : 0 < b) (hL : 0 < L) :
    ((units b L).card : ℝ) / (population b L).card = (b.totient : ℝ) / b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  have br : (b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb
  rw [card_units_eq_totient _ _ (Nat.succ_pos _), totient_power_succ _ _ hb]
  simp only [population, Finset.card_range, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp [br]

theorem units_nonempty (b L : ℕ) (hb : 2 ≤ b) (hL : 0 < L) :
    (units b L).Nonempty := by
  have hp : b ≤ b^L := by
    calc b = b^1 := (pow_one b).symm
         _ ≤ b^L := Nat.pow_le_pow_right (by omega) hL
  exact ⟨1, by simp [units, population, show 1 < b^L by omega]⟩

theorem nonunits_nonempty (b L : ℕ) (hb : 2 ≤ b) :
    (nonunits b L).Nonempty := by
  exact ⟨0, by simp [nonunits, population, Nat.pow_pos (by omega : 0 < b), show b ≠ 1 by omega]⟩

/-- The actual sample has exactly b^k lifts of every suffix a below b^j. -/
theorem suffix_fiber_card (b j k a : ℕ) (hb : 0 < b) (ha : a < b^j) :
    ((population b (j+k)).filter (fun n => n % b^j = a)).card = b^k := by
  let d := b^j
  let N := b^k
  have hd : 0 < d := Nat.pow_pos hb
  have ha' : a < d := ha
  have hpop : population b (j+k) = Finset.range (N*d) := by
    simp [population, d, N, Nat.pow_add, Nat.mul_comm]
  rw [hpop]
  suffices hh : ((Finset.range (N*d)).filter (fun n => n % d = a)).card = (Finset.range N).card by
    simpa [N] using hh
  apply Finset.card_bij (fun n _ => n/d)
  · intro n hn
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (Finset.mem_range.mp (Finset.mem_filter.mp hn).1))
  · intro m hm n hn he
    have hm' := (Finset.mem_filter.mp hm).2
    have hn' := (Finset.mem_filter.mp hn).2
    calc
      m = m%d + d*(m/d) := (Nat.mod_add_div _ _).symm
      _ = n%d + d*(n/d) := by rw [hm', hn', he]
      _ = n := Nat.mod_add_div _ _
  · intro t ht
    have ht' := Finset.mem_range.mp ht
    have hs : (t+1)*d ≤ N*d := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt ht')
    refine ⟨a + d*t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
    · calc
        a + d*t < d + d*t := Nat.add_lt_add_iff_right.mpr ha'
        _ = (t+1)*d := by ring
        _ ≤ N*d := hs
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha']
    · rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt ha', zero_add]

noncomputable def avg (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ s, f n) / (s.card : ℝ)

noncomputable def var (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  avg s (fun n => (f n - avg s f)^2)

theorem avg_in_unit_interval (s : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ n ∈ s, 0 ≤ f n ∧ f n ≤ 1) :
    0 ≤ avg s f ∧ avg s f ≤ 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun n hn => (hf n hn).1) (by positivity)
  · by_cases h : s.Nonempty
    · have hpos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr h
      rw [avg, div_le_iff₀ hpos, one_mul]
      calc
        _ ≤ ∑ _n ∈ s, (1 : ℝ) := Finset.sum_le_sum fun n hn => (hf n hn).2
        _ = _ := by simp
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp [avg]

theorem nonunit_moments (b L : ℕ) (hb : 0 < b) :
    let f := fun n => (count b n L : ℝ)
    (0 ≤ avg (nonunits b L) f ∧ avg (nonunits b L) f ≤ 1) ∧
    (0 ≤ var (nonunits b L) f ∧ var (nonunits b L) f ≤ 1) := by
  dsimp only
  let f := fun n => (count b n L : ℝ)
  have hf : ∀ n ∈ nonunits b L, 0 ≤ f n ∧ f n ≤ 1 := by
    intro n hn
    have h := (Finset.mem_filter.mp hn).2
    exact ⟨by positivity, by change (count b n L : ℝ) ≤ 1; exact_mod_cast count_nonunit_le_one (L := L) hb h⟩
  have ha := avg_in_unit_interval (nonunits b L) f hf
  refine ⟨ha, avg_in_unit_interval _ _ ?_⟩
  intro n hn
  have hn' := hf n hn
  constructor
  · positivity
  · have hh : |f n - avg (nonunits b L) f| ≤ 1 := abs_le.mpr ⟨by linarith [hn'.1, ha.2], by linarith [hn'.2, ha.1]⟩
    calc
      _ = |f n - avg (nonunits b L) f| ^ 2 := (sq_abs _).symm
      _ ≤ 1^2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
      _ = _ := by norm_num

noncomputable def coefficient (b : ℕ) : ℝ :=
  ((1 - (b : ℝ)⁻¹) / Real.log b)^2 * ((b : ℝ) / b.totient - 1)

/-- The exact target of the integer dossier, stated separately from proved lemmas. -/
def Statement : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
    |var (population b L) (fun n => (count b n L : ℝ)) -
      coefficient b * (Real.log L)^2| ≤ C * Real.log L

#print axioms suffix_of_nonunit
#print axioms count_nonunit_le_one
#print axioms card_units_eq_totient
#print axioms totient_power_succ
#print axioms units_prob
#print axioms units_nonempty
#print axioms nonunits_nonempty
#print axioms nonunit_moments
#print axioms suffix_fiber_card
#print axioms Statement

end NexusCert.Conj19

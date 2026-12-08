import NexusCert.ActualTruncations
import Mathlib.Data.Nat.Log

namespace NexusCert.Conj19

open scoped BigOperators

/-- Literal congruence formulation from §2 of the published preprint. -/
def publishedCount (b n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => Nat.Prime d ∧ d % b^(Nat.log b d+1) = n % b^(Nat.log b d+1))).card

theorem count_eq_publishedCount (b L n : ℕ) (hb : 2 ≤ b) (hn : n < b^L) :
    count b n L = publishedCount b n := by
  unfold count publishedCount
  have hb' : 0 < b := by omega
  apply Finset.card_bij (fun j _ => n % b^(j+1))
  · intro j hj
    have H := (Finset.mem_filter.mp hj).2
    unfold Event at H
    have hlt : n % b^(j+1) < b^(j+1) := Nat.mod_lt _ (Nat.pow_pos hb')
    have hlog := Nat.log_eq_of_pow_le_of_lt_pow H.1 hlt
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨H.2.pos, Nat.mod_le _ _⟩,H.2,?_⟩
    rw [hlog,Nat.mod_eq_of_lt hlt]
  · intro i hi j hj he
    have Hi := (Finset.mem_filter.mp hi).2
    have Hj := (Finset.mem_filter.mp hj).2
    unfold Event at Hi Hj
    have Ei := Nat.log_eq_of_pow_le_of_lt_pow Hi.1 (Nat.mod_lt n (Nat.pow_pos hb' : 0 < b^(i+1)))
    have Ej := Nat.log_eq_of_pow_le_of_lt_pow Hj.1 (Nat.mod_lt n (Nat.pow_pos hb' : 0 < b^(j+1)))
    change n % b^(i+1) = n % b^(j+1) at he
    rw [he] at Ei
    exact Ei.symm.trans Ej
  · intro d hd
    have Hd := Finset.mem_filter.mp hd
    have hle : d ≤ n := (Finset.mem_Icc.mp Hd.1).2
    let j := Nat.log b d
    have hj : j < L := Nat.log_lt_of_lt_pow Hd.2.1.ne_zero (hle.trans_lt hn)
    have hlt : d < b^(j+1) := Nat.lt_pow_succ_log_self (by omega) d
    have hlo : b^j ≤ d := Nat.pow_le_of_le_log Hd.2.1.ne_zero le_rfl
    have he : n % b^(j+1) = d := by
      have hh := Hd.2.2
      change d % b^(j+1) = n % b^(j+1) at hh
      rw [Nat.mod_eq_of_lt hlt] at hh
      exact hh.symm
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,
      (show b^j ≤ n % b^(j+1) ∧ Nat.Prime (n % b^(j+1)) by rw [he]; exact ⟨hlo,Hd.2.1⟩)⟩,he⟩

theorem variance_eq_published_population (b L : ℕ) (hb : 2 ≤ b) :
    var (population b L) (fun n => (count b n L : ℝ)) =
      var (population b L) (fun n => (publishedCount b n : ℝ)) := by
  have h (n : ℕ) (hn : n ∈ population b L) :
      count b n L = publishedCount b n := count_eq_publishedCount b L n hb (Finset.mem_range.mp hn)
  have cong (f g : ℕ → ℝ) (H : ∀ n ∈ population b L, f n = g n) :
      avg (population b L) f = avg (population b L) g := by
    unfold avg
    exact congrArg (fun x : ℝ => x / (population b L).card) (Finset.sum_congr rfl H)
  have he : avg (population b L) (fun n => (count b n L : ℝ)) =
      avg (population b L) (fun n => (publishedCount b n : ℝ)) :=
    cong _ _ (fun n hn => by simp only [h n hn])
  unfold var
  rw [he]
  apply cong
  intro n hn
  simp only [h n hn]

#print axioms count_eq_publishedCount
#print axioms variance_eq_published_population

end NexusCert.Conj19

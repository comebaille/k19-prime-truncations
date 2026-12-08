import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace NexusCert.FiniteEulerLower

open scoped BigOperators

private theorem prime_mem_of_factorization {X n p : ℕ} (hI : n ∈ Finset.Icc 1 X)
    (hn : n.factorization p ≠ 0) : p ∈ (Finset.Icc 1 X).filter Nat.Prime := by
  have hp := Nat.mem_primeFactors.mp (show p ∈ n.primeFactors by
    rwa [← Nat.support_factorization, Finsupp.mem_support_iff])
  have hNX := Finset.mem_Icc.mp hI
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hp.1.pos, (Nat.le_of_dvd hNX.1 hp.2.1).trans hNX.2⟩,hp.1⟩

private theorem weight_sum_le_euler_prop (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹) ≤
      ∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1-(p : ℝ)⁻¹)⁻¹ := by
  classical
  let I := Finset.Icc 1 X
  let P := I.filter Nat.Prime
  let A := Fintype.piFinset (fun _ : P => Finset.range (X+1))
  let v (n : ℕ) (p : P) := n.factorization p.val
  let w (a : P → ℕ) := ∏ p : P, ((p.val : ℝ)⁻¹)^(a p)
  have hIn {n : ℕ} (h : n ∈ I) : 0 < n := (Finset.mem_Icc.mp h).1
  have hImage : I.image v ⊆ A := by
    intro a ha
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
    rw [show A = Fintype.piFinset (fun _ : P => Finset.range (X+1)) from rfl, Fintype.mem_piFinset]
    intro p
    apply Finset.mem_range.mpr
    have H := Nat.factorization_lt p.val (hIn hn).ne'
    have hX := (Finset.mem_Icc.mp hn).2
    change n.factorization p.val < X+1
    omega
  have hinj : ∀ a ∈ I, ∀ b ∈ I, v a = v b → a = b := by
    intro a ha b hb hv
    apply Nat.factorization_inj (hIn ha).ne' (hIn hb).ne'
    ext p
    by_cases hp : p ∈ P
    · exact congrFun hv ⟨p,hp⟩
    · have hza : a.factorization p = 0 := by
        by_contra h
        exact hp (prime_mem_of_factorization ha h)
      have hzb : b.factorization p = 0 := by
        by_contra h
        exact hp (prime_mem_of_factorization hb h)
      rw [hza,hzb]
  have hWeight {n : ℕ} (hn : n ∈ I) : w (v n) = (n : ℝ)⁻¹ := by
    change (∏ p : P, ((p.val : ℝ)⁻¹)^(n.factorization p.val)) = _
    simp_rw [inv_pow, ← Nat.cast_pow]
    rw [Finset.prod_inv_distrib]
    have hN : (∏ p : P, p.val^(n.factorization p.val)) = n := by
      rw [Finset.univ_eq_attach]
      calc
        _ = ∏ p ∈ P, p^n.factorization p := Finset.prod_attach P (fun p => p^n.factorization p)
        _ = n := by
          conv_rhs => rw [← Nat.factorization_prod_pow_eq_self (hIn hn).ne']
          apply (Finset.prod_subset ?_ ?_).symm
          · intro p hp
            exact prime_mem_of_factorization hn (Finsupp.mem_support_iff.mp hp)
          · intro p _ hp
            have hnp : n.factorization p = 0 := by
              by_contra h
              exact hp (Finsupp.mem_support_iff.mpr h)
            simp [hnp]
    rw [← Nat.cast_prod,hN]
  have hGeom (p : P) :
      (∑ j ∈ Finset.range (X+1), ((p.val : ℝ)⁻¹)^j) ≤
        (1-(p.val : ℝ)⁻¹)⁻¹ := by
    let x := (p.val : ℝ)⁻¹
    have hp : Nat.Prime p.val := (Finset.mem_filter.mp p.prop).2
    have hx : 0 < x := by dsimp [x]; exact inv_pos.mpr (by exact_mod_cast hp.pos)
    have hxb : x < 1 := (inv_lt_one₀ (by exact_mod_cast hp.pos)).2 (by exact_mod_cast hp.one_lt)
    change (∑ j ∈ Finset.range (X+1), x^j) ≤ (1-x)⁻¹
    rw [geom_sum_eq hxb.ne]
    calc
      _ = (1-x^(X+1))/(1-x) := by
        rw [← neg_div_neg_eq]; ring_nf
      _ ≤ 1/(1-x) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        have h := pow_nonneg hx.le (X+1)
        linarith
      _ = _ := one_div _
  change (∑ n ∈ I, (n : ℝ)⁻¹) ≤ _
  calc
    _ = ∑ n ∈ I, w (v n) := Finset.sum_congr rfl (fun n hn => (hWeight hn).symm)
    _ = ∑ a ∈ I.image v, w a := (Finset.sum_image hinj).symm
    _ ≤ ∑ a ∈ A, w a := Finset.sum_le_sum_of_subset_of_nonneg hImage
      (fun a _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    _ = ∏ p : P, ∑ j ∈ Finset.range (X+1), ((p.val : ℝ)⁻¹)^j :=
      Finset.sum_prod_piFinset _ _
    _ ≤ ∏ p : P, (1-(p.val : ℝ)⁻¹)⁻¹ := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun p _ => hGeom p)
    _ = _ := by
      rw [Finset.univ_eq_attach]
      exact Finset.prod_attach P (fun p => (1-(p : ℝ)⁻¹)⁻¹)

theorem log_lower_euler (X : ℕ) :
    Real.log ((X : ℝ)+1) ≤
      ∏ p ∈ (Finset.Icc 1 X).filter Nat.Prime, (1-(p : ℝ)⁻¹)⁻¹ := by
  have H (N : ℕ) : Real.log ((N : ℝ)+1) ≤
      ∑ n ∈ Finset.range N, (((n : ℝ)+1)⁻¹) := by
    induction N with
    | zero => simp
    | succ N IH =>
      have hp : 0 < (N : ℝ)+1 := by positivity
      have hpp : 0 < (N : ℝ)+1+1 := by positivity
      have HL : Real.log (((N : ℝ)+1+1)/((N : ℝ)+1)) ≤ ((N : ℝ)+1)⁻¹ := by
        have H := Real.log_le_sub_one_of_pos (div_pos hpp hp)
        refine H.trans_eq ?_
        field_simp <;> ring
      rw [Real.log_div hpp.ne' hp.ne'] at HL
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith
  have E : (Finset.range X).image Nat.succ = Finset.Icc 1 X := by
    ext d
    constructor
    · intro hd
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hd
      have ho := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr (by omega)
    · intro hd
      have h := Finset.mem_Icc.mp hd
      exact Finset.mem_image.mpr ⟨d-1,Finset.mem_range.mpr (by omega),by omega⟩
  have E' :
      (∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹) =
        ∑ n ∈ Finset.range X, ((n : ℝ)+1)⁻¹ := by
    rw [← E, Finset.sum_image]
    · simp [Nat.cast_succ]
    · intro a _ b _ hab
      exact Nat.succ.inj hab
  have hx := H X
  rw [← E'] at hx
  exact hx.trans (weight_sum_le_euler_prop X)

#print axioms log_lower_euler
end NexusCert.FiniteEulerLower

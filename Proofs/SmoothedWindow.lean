import QuantitativeWindow
import FiniteUnsmoothing
import NexusCert.RawAPLifting

open scoped BigOperators
open ArithmeticFunction
open NexusFormalisation.Jalon2

namespace NexusCert.Conj19

def residueSupport (q X a : ℕ) : Finset ℕ :=
  (Finset.range (2*X+1)).filter (fun n => n % q = a)

theorem strictMass_window {b i j a : ℕ} (h : b^j ≤ b^(j+1)) :
    let s := residueSupport (b^(i+1)) (b^(j+1)) a
    strictMass s vonMangoldt ((b^(j+1):ℕ):ℝ) -
        strictMass s vonMangoldt ((b^j:ℕ):ℝ) =
      psiMass (residueWindow b i j a) := by
  dsimp only
  unfold strictMass psiMass
  rw [← Finset.sum_sub_distrib]
  have H : (residueSupport (b^(i+1)) (b^(j+1)) a).filter
      (fun n => b^j ≤ n ∧ n < b^(j+1)) = residueWindow b i j a := by
    ext n
    simp only [residueSupport, residueWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← H, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Nat.cast_lt]
  by_cases h₁ : n < b^j
  · have h₂ : n < b^(j+1) := h₁.trans_le h
    simp [h₁,h₂,show ¬ b^j ≤ n by omega]
  · simp [h₁,show b^j ≤ n by omega]

/-- At the six points actually used by positive desmoothing, require a
smoothed von Mangoldt estimate. The log power and constant may depend on
the fixed base, but not the residue or relative size of q in the window.
The contour shift that would yield this estimate is not proved here. -/
def LargePowerfulSmoothedPsi : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ B K N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i j : ℕ,
    N ≤ j+1 → 20*(i+1) ≤ j+1 → B < b^(i+1) → ∀ a ∈ units b (i+1),
      let x : ℝ := (b:ℝ)^(j+1)
      let y : ℝ := (b:ℝ)^j
      let J : ℝ := (j:ℝ)+1
      let q := b^(i+1)
      let s := residueSupport q (b^(j+1)) a
      ∀ z ∈ ({x-x/J^2,x,x+x/J^2,y-y/J^2,y,y+y/J^2} : Finset ℝ),
        |triangle s vonMangoldt z - ((q.totient:ℝ)⁻¹)*z^2/2| ≤
          C * x^(31/16:ℝ) * Real.log x ^ K

theorem psiMixedError_of_smoothed (H : LargePowerfulSmoothedPsi) :
    LargePowerfulPsiMixedError := by
  intro b hb
  obtain ⟨B,K,N,C,hC,h⟩ := H b hb
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hbpos : 0 < (b:ℝ) := by linarith
  have hlogb : 0 < Real.log (b:ℝ) := Real.log_pos (by linarith)
  refine ⟨B,K+2,N,2*C*((b:ℝ)+1)/(Real.log (b:ℝ))^2, 2, by positivity, by norm_num, ?_⟩
  intro i j hJ hsep hB a ha
  let x : ℝ := (b:ℝ)^(j+1)
  let y : ℝ := (b:ℝ)^j
  let J : ℝ := (j:ℝ)+1
  let q := b^(i+1)
  let A : ℝ := (q.totient:ℝ)⁻¹
  let s := residueSupport q (b^(j+1)) a
  let E := C * x^(31/16:ℝ) * Real.log x ^ K
  let dx := x/J^2
  let dy := y/J^2
  have hx : 0 < x := by dsimp [x]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hJ1 : 1 ≤ J := by dsimp [J]; exact le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hJp : 0 < J := by linarith
  have hdx : 0 < dx := by dsimp [dx]; positivity
  have hdy : 0 < dy := by dsimp [dy]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hxy : x = (b:ℝ)*y := by dsimp [x,y]; rw [pow_succ, mul_comm]
  have hlogx : Real.log x = J*Real.log (b:ℝ) := by
    dsimp [x,J]
    rw [Real.log_pow]
    push_cast
    ring
  have hS := h i j hJ hsep hB a ha
  change ∀ z ∈ ({x-dx,x,x+dx,y-dy,y,y+dy} : Finset ℝ),
    |triangle s vonMangoldt z - A*z^2/2| ≤ E at hS
  have eX := strictMass_error_of_triangle (s:=s) (w:=vonMangoldt)
    (fun _ _ => vonMangoldt_nonneg) hdx (hS (x-dx) (by simp))
    (hS x (by simp)) (hS (x+dx) (by simp))
  have eY := strictMass_error_of_triangle (s:=s) (w:=vonMangoldt)
    (fun _ _ => vonMangoldt_nonneg) hdy (hS (y-dy) (by simp))
    (hS y (by simp)) (hS (y+dy) (by simp))
  have hs : strictMass s vonMangoldt x - strictMass s vonMangoldt y =
      psiMass (residueWindow b i j a) := by
    have H := strictMass_window (b:=b) (i:=i) (j:=j) (a:=a)
      (Nat.pow_le_pow_right (by omega : 0 < b) (by omega : j ≤ j+1))
    simpa [x,y,s,q] using H
  have hm : progressionWindowMain b i j = A*(x-y) := by
    dsimp [progressionWindowMain,A,x,y,q]
    rw [div_eq_mul_inv, mul_comm]
  have hsum : |psiMass (residueWindow b i j a) - progressionWindowMain b i j| ≤
      A*(dx+dy)/2 + (2*E/dx+2*E/dy) := by
    rw [← hs, hm, show strictMass s vonMangoldt x - strictMass s vonMangoldt y - A*(x-y)
      = (strictMass s vonMangoldt x-A*x) - (strictMass s vonMangoldt y-A*y) by ring]
    exact (abs_sub_le _ 0 _).trans (by
      simp only [sub_zero, zero_sub, abs_neg]
      linarith only [eX,eY])
  have hwin : 0 ≤ x-y := by nlinarith [mul_nonneg (by linarith : 0 ≤ (b:ℝ)-1) hy.le]
  have hthree : x+y ≤ 3*(x-y) := by nlinarith [mul_nonneg (by linarith : 0 ≤ (b:ℝ)-2) hy.le]
  have hbias : A*(dx+dy)/2 ≤ (2/J)*progressionWindowMain b i j := by
    rw [hm, show dx+dy=(x+y)/J^2 by simp [dx,dy,add_div]]
    have h₁ : (x+y)/J^2 ≤ 3*(x-y)/J^2 :=
      div_le_div_of_nonneg_right hthree (by positivity)
    have h₂ : 3*(x-y)/J^2 ≤ 4*(x-y)/J := by
      apply (div_le_div_iff₀ (by positivity : 0 < J^2) hJp).mpr
      have hh : 3*(x-y) ≤ 4*(x-y)*J := by
        nlinarith only [mul_nonneg (by linarith : 0 ≤ 4*J-3) hwin]
      convert mul_le_mul_of_nonneg_right hh hJp.le using 1; ring
    have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁.trans h₂) hA)
      (show (0:ℝ) ≤ 2 by norm_num)
    exact h₃.trans_eq (by ring)
  have he : 2*E/dx+2*E/dy =
      (2*C*((b:ℝ)+1)/(Real.log (b:ℝ))^2) * x^(15/16:ℝ) * Real.log x ^ (K+2) := by
    have H : x^(31/16:ℝ) = x^(15/16:ℝ)*x := by
      rw [show (31/16:ℝ) = 15/16+1 by norm_num, Real.rpow_add hx, Real.rpow_one]
    have U : (Real.log x)^2 = J^2*(Real.log (b:ℝ))^2 := by rw [hlogx,mul_pow]
    rw [pow_add (Real.log x) K 2, U]
    dsimp only [E,dx,dy]
    rw [H]
    field_simp
    rw [hxy]
    ring
  change |psiMass (residueWindow b i j a) - progressionWindowMain b i j| ≤
    (2/J)*progressionWindowMain b i j +
      (2*C*((b:ℝ)+1)/(Real.log (b:ℝ))^2) * x^(15/16:ℝ) * Real.log x ^ (K+2)
  exact hsum.trans (add_le_add hbias he.le)

theorem published_conjecture19_of_smoothed_psi (H : LargePowerfulSmoothedPsi) :
    ∀ b : ℕ, 2 ≤ b → ∃ C : ℝ, 0 ≤ C ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      |var (population b L) (fun n => (publishedCount b n : ℝ)) -
        coefficient b * (Real.log L)^2| ≤ C * Real.log L :=
  published_conjecture19_of_large_powerful_window
    (largePowerfulWindow_of_psiMixedError (psiMixedError_of_smoothed H))

#print axioms strictMass_window
#print axioms psiMixedError_of_smoothed
#print axioms published_conjecture19_of_smoothed_psi
end NexusCert.Conj19

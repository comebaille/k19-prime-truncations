import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.BigOperators

/-! Exact local root counts for a pair of prime-suffix forms. -/

namespace NexusSuffixAudit

section Ring

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]

/-- Forbidden residues of the free variable before applying the sieve. -/
def roots (a q h : F) : Finset F :=
  Finset.univ.filter (fun u => a + q * u = 0 ∨ a + q * u + h = 0)

omit [Fintype F] [DecidableEq F] in
private theorem affine_zero_iff (a u : F) (q : Fˣ) :
    a + (q : F) * u = 0 ↔ u = (↑q⁻¹ : F) * -a := by
  constructor
  · intro h
    have e : (q : F) * u = -a := eq_neg_of_add_eq_zero_right h
    have ee := congrArg (fun x : F => (↑q⁻¹ : F) * x) e
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using ee
  · intro h
    rw [h, ← mul_assoc, Units.mul_inv, one_mul, add_neg_cancel]

theorem roots_eq_empty (a : F) (ha : a ≠ 0) :
    roots a 0 0 = ∅ := by
  ext x
  simp [roots, ha]

theorem roots_eq_pair (a h : F) (q : Fˣ) :
    roots a q h = {(↑q⁻¹ : F) * -a, (↑q⁻¹ : F) * -(a + h)} := by
  ext u
  have hrew : a + (q : F) * u + h = (a + h) + (q : F) * u := by ac_rfl
  simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, hrew, affine_zero_iff]

theorem root_count_unit (a h : F) (q : Fˣ) :
    (roots a q h).card = if h = 0 then 1 else 2 := by
  rw [roots_eq_pair]
  by_cases hh : h = 0
  · simp [hh]
  · have hne : (↑q⁻¹ : F) * -a ≠ (↑q⁻¹ : F) * -(a + h) := by
      intro he
      have hm := congrArg (fun x : F => ↑q * x) he
      simp only [← mul_assoc, Units.mul_inv, one_mul, neg_inj] at hm
      exact hh (add_left_cancel (show a + h = a + 0 by simpa using hm.symm))
    rw [if_neg hh, Finset.card_pair hne]

end Ring

section PrimeModulus

/-- Prime-modulus counts for (a + b^d u, a + b^d u + b^i t), 1 ≤ d ≤ i.
This gives no bound on primes: it identifies exactly the local sifting densities. -/
theorem suffix_root_count (p b a d i t : ℕ) [pp : Fact p.Prime]
    (hd : 0 < d) (hdi : d ≤ i) (ha : a.Coprime b) :
    (roots (a : ZMod p) ((b : ZMod p)^d) ((b : ZMod p)^i * (t : ZMod p))).card =
    if p ∣ b then 0 else if p ∣ t then 1 else 2 := by
  classical
  by_cases hb : p ∣ b
  · have ha₀ : (a : ZMod p) ≠ 0 := by
      intro haz
      have hpa := (ZMod.natCast_eq_zero_iff a p).mp haz
      have hh := Nat.dvd_gcd hpa hb
      rw [ha.gcd_eq_one] at hh
      exact pp.out.not_dvd_one hh
    have hb₀ : (b : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff b p).mpr hb
    have hi : 0 < i := hd.trans_le hdi
    rw [hb₀, zero_pow hd.ne', zero_pow hi.ne', zero_mul, roots_eq_empty _ ha₀,
        Finset.card_empty, if_pos hb]
  · let B := ZMod.unitOfCoprime b ((pp.out.coprime_iff_not_dvd.mpr hb).symm)
    have hB (k : ℕ) : (↑(B^k) : ZMod p) = (b : ZMod p)^k := by
      rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
    rw [if_neg hb, ← hB d, ← hB i, root_count_unit]
    simp only [(B^i).mul_right_eq_zero, ZMod.natCast_eq_zero_iff]

end PrimeModulus

section CRT

/-- Product-zero at a composite modulus. A different factor may vanish at
different prime divisors, so the global disjunction in `roots` is not used. -/
def productRoots (m a q h : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.filter (fun u =>
    ((a : ZMod m) + (q : ZMod m) * u) *
    ((a : ZMod m) + (q : ZMod m) * u + (h : ZMod m)) = 0)

private theorem prime_mul_zero_iff (p : ℕ) [pp : Fact p.Prime] (x y : ZMod p) :
    x * y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro hm
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
      have hk : ¬ p ∣ k := fun he => hx ((ZMod.natCast_eq_zero_iff k p).mpr he)
      let K := ZMod.unitOfCoprime k ((pp.out.coprime_iff_not_dvd.mpr hk).symm)
      have hK : (↑K : ZMod p) = (k : ZMod p) := ZMod.coe_unitOfCoprime _ _
      rw [← hK] at hm
      exact K.mul_right_eq_zero.mp hm
  · rintro (rfl | rfl) <;> simp

theorem product_root_count_prime (p b a d i t : ℕ) [Fact p.Prime]
    (hd : 0 < d) (hdi : d ≤ i) (ha : a.Coprime b) :
    (productRoots p a (b^d) (b^i*t)).card =
    if p ∣ b then 0 else if p ∣ t then 1 else 2 := by
  have E : productRoots p a (b^d) (b^i*t) =
      roots (a : ZMod p) ((b : ZMod p)^d) ((b : ZMod p)^i * (t : ZMod p)) := by
    ext x
    simp only [productRoots, roots, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.cast_mul, Nat.cast_pow, prime_mul_zero_iff]
  rw [E, suffix_root_count _ _ _ _ _ _ hd hdi ha]

/-- Compatibility of exact product-root counts with a coprime CRT merge. -/
theorem product_roots_coprime_count (m n a q h : ℕ)
    [NeZero m] [NeZero n] [NeZero (m*n)] (hc : m.Coprime n) :
    (productRoots (m*n) a q h).card =
      (productRoots m a q h).card * (productRoots n a q h).card := by
  let e := ZMod.chineseRemainder hc
  have E : (productRoots (m*n) a q h).map e.toEquiv.toEmbedding =
      productRoots m a q h ×ˢ productRoots n a q h := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [Finset.mem_map_equiv]
    change e.symm (e x) ∈ _ ↔ _
    rw [e.symm_apply_apply]
    simp only [productRoots, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← map_eq_zero_iff e e.injective]
    simp only [map_mul, map_add, map_natCast, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul,
        Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
        Prod.fst_natCast, Prod.snd_natCast]
  rw [← Finset.card_map e.toEquiv.toEmbedding, E, Finset.card_product]

/-- Root count extended by zero at modulus 0, avoiding dependent rewriting
when building a squarefree modulus as a product of distinct primes. -/
def productCount (m a q h : ℕ) : ℕ :=
  if hm : m = 0 then 0
  else letI : NeZero m := ⟨hm⟩; (productRoots m a q h).card

theorem product_count_ne_zero (m a q h : ℕ) [NeZero m] :
    productCount m a q h = (productRoots m a q h).card := by
  simp only [productCount, dif_neg (NeZero.ne m)]

theorem product_count_one (a q h : ℕ) : productCount 1 a q h = 1 := by
  rw [product_count_ne_zero]
  have E : productRoots 1 a q h = {0} := by
    ext x
    simp only [productRoots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  rw [E, Finset.card_singleton]

theorem product_count_multiplicative (m n a q h : ℕ) (hm : m ≠ 0) (hn : n ≠ 0)
    (hc : m.Coprime n) :
    productCount (m*n) a q h = productCount m a q h * productCount n a q h := by
  letI : NeZero m := ⟨hm⟩
  letI : NeZero n := ⟨hn⟩
  letI : NeZero (m*n) := ⟨Nat.mul_ne_zero hm hn⟩
  simp only [product_count_ne_zero, product_roots_coprime_count _ _ _ _ _ hc]

/-- Exact composite root count on any finite set of distinct prime factors. -/
theorem squarefree_suffix_count (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (a b d i t : ℕ) (hd : 0 < d) (hdi : d ≤ i) (ha : a.Coprime b) :
    productCount (∏ p ∈ S, p) a (b^d) (b^i*t) =
      ∏ p ∈ S, if p ∣ b then 0 else if p ∣ t then 1 else 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, product_count_one]
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self _ _)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ S, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      apply hp.coprime_iff_not_dvd.mpr
      intro hpr
      have h := (Nat.prime_dvd_prime_iff_eq hp (hS' r hr)).mp hpr
      exact hpS (h ▸ hr)
    have hsz : (∏ r ∈ S, r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r hr => (hS' r hr).ne_zero)
    letI : Fact p.Prime := ⟨hp⟩
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS,
        product_count_multiplicative _ _ _ _ _ hp.ne_zero hsz hc, ih hS',
        product_count_ne_zero, product_root_count_prime _ _ _ _ _ _ hd hdi ha]

end CRT

#print axioms roots_eq_pair
#print axioms root_count_unit
#print axioms suffix_root_count
#print axioms product_root_count_prime
#print axioms product_roots_coprime_count
#print axioms squarefree_suffix_count

end NexusSuffixAudit

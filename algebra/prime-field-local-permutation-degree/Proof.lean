import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The sharp degree of a prime-field local permutation polynomial

The public theorem `PrimeFieldLPP.sharp_degree` combines two statements.
`FullTheorem` gives an attaining polynomial in every positive arity, with
coefficients in the prime subfield of the chosen finite field. `UpperBound`
bounds every reduced local permutation polynomial over that field.

The odd-characteristic proof adds two inverse-permutation inputs and compares
two choices of output relabeling. Characteristic two uses a switch on the
binary subcube. The interpolation argument constructs the polynomial and
carries its coefficients into the prime subfield.
-/
namespace PrimeFieldLPP
open Finset Function Classical
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators
variable {K : Type} [Field K] [Fintype K]
local notation "q" => Fintype.card K
abbrev Grid (K : Type) (n : ℕ) := Fin n → K
/-- Bijective on each line obtained by varying one coordinate. -/
def Local {n : ℕ} (f : Grid K n → K) : Prop :=
  ∀ (i : Fin n) (x : Grid K n), Bijective fun a => f (update x i a)

def moment {n : ℕ} (f : Grid K n → K) (h : K → K) : K :=
  ∑ x : Grid K n, (∏ i, x i) * h (f x)

private theorem sum_split {n : ℕ} (i : Fin (n+1)) (f : Grid K (n+1) → K) :
    ∑ x, f x = ∑ y : Grid K n, ∑ a : K, f (i.insertNth a y) := by
  classical
  rw [← (i.insertNthEquiv (fun _ => K)).sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem sum_one (hq : 3 < q) : ∑ x : K, x = 0 := by
  simpa using FiniteField.sum_pow_lt_card_sub_one K 1 (by omega : 1 < q-1)

private def swap [DecidableEq K] := Equiv.swap (0 : K) 1
private def dif [DecidableEq K] (x : K) : K :=
  (if x = 0 then 1 else 0) - (if x = 1 then 1 else 0)

private theorem swap_diff [DecidableEq K] (h : K → K) (a : K) :
    h (swap a) - h a = dif a * (h 1 - h 0) := by
  by_cases h0 : a = 0
  · subst a; simp [swap, dif]
  by_cases h1 : a = 1
  · subst a; simp [swap, dif]
  simp [swap, dif, Equiv.swap_apply_of_ne_of_ne h0 h1, h0, h1]

private theorem moment_swap [DecidableEq K] {n} (f : Grid K n → K) (h : K → K) :
    moment (fun x => swap (f x)) h - moment f h =
      moment f dif * (h 1 - h 0) := by
  classical
  simp only [moment, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_sub, swap_diff, mul_assoc]

/-- Weighted convolution of two copies of inversion, with zero inverse equal to zero. -/
private def kernel (s : K) := ∑ u : K, u⁻¹ * (s-u)⁻¹

private theorem kernel_zero (hq : 3 < q) : kernel (0 : K) = 0 := by
  classical
  have hi : Bijective (fun x : K => x⁻¹) := inv_involutive.bijective
  have hs := hi.sum_comp (fun x : K => x^2)
  simp only [kernel, zero_sub, inv_neg, mul_neg, ← sq, Finset.sum_neg_distrib]
  rw [hs, FiniteField.sum_pow_lt_card_sub_one K 2 (by omega), neg_zero]

private theorem kernel_mul (hq : 3 < q) (s : K) (hs : s ≠ 0) :
    s * kernel s = -(s⁻¹ + s⁻¹) := by
  classical
  have hi : Bijective (fun x : K => x⁻¹) := inv_involutive.bijective
  have hinv : (∑ x : K, x⁻¹) = 0 := (hi.sum_comp id).trans (sum_one hq)
  have hb : Bijective (fun x : K => s-x) :=
    (show Involutive (fun x : K => s-x) by intro x; simp).bijective
  have hsuminv := hb.sum_comp (fun x : K => x⁻¹)
  have pt (u : K) : s * (u⁻¹ * (s-u)⁻¹) =
      u⁻¹ + (s-u)⁻¹ - (if u = 0 then s⁻¹ else 0) - (if u = s then s⁻¹ else 0) := by
    by_cases hu : u = 0
    · subst u; simp [hs, Ne.symm hs]
    by_cases he : u = s
    · subst u; simp [hs]
    have hv : s-u ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    simp only [if_neg hu, if_neg he, sub_zero]
    field_simp
  simp only [kernel, Finset.mul_sum, pt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [hsuminv, hinv]
  ring

private theorem one_fiber [DecidableEq K] (s y : K) :
    (∑ z : K, z * (if y⁻¹ + z⁻¹ = s then (1:K) else 0)) = (s-y⁻¹)⁻¹ := by
  classical
  have he (z : K) : y⁻¹ + z⁻¹ = s ↔ z = (s-y⁻¹)⁻¹ := by
    conv_rhs => rw [← inv_inj, inv_inv]
    constructor <;> intro h <;> linear_combination h
  simp [he, mul_ite]

private theorem two_fiber [DecidableEq K] (s : K) :
    (∑ y : K, ∑ z : K, (y*z) * (if y⁻¹ + z⁻¹ = s then (1:K) else 0)) = kernel s := by
  classical
  simp_rw [mul_assoc, ← Finset.mul_sum, one_fiber]
  simpa [kernel] using ((inv_involutive.bijective : Bijective (fun x : K => x⁻¹)).sum_comp
    (fun u : K => u⁻¹*(s-u)⁻¹))

private def response [DecidableEq K] (b : K) : K :=
  ∑ y : K, ∑ z : K, (y*z) * dif (b+(y⁻¹+z⁻¹))

private theorem response_eq [DecidableEq K] (b : K) :
    response b = kernel (-b) - kernel (1-b) := by
  classical
  have h0 (v : K) : b+v = 0 ↔ v = -b := by constructor <;> intro h <;> linear_combination h
  have h1 (v : K) : b+v = 1 ↔ v = 1-b := by constructor <;> intro h <;> linear_combination h
  simp only [response, dif, h0, h1, mul_sub, Finset.sum_sub_distrib, two_fiber]

private def extend {n} (f : Grid K n → K) (x : Grid K (n+1)) : K :=
  f (Fin.tail x) + (x 0)⁻¹

private theorem local_extend {n} {f : Grid K n → K} (hf : Local f) : Local (extend f) := by
  intro i x
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [extend, Fin.tail_update_zero] using
      (Equiv.addLeft (f (Fin.tail x))).bijective.comp ((inv_involutive.bijective : Bijective (fun z : K => z⁻¹)))
  · simpa [extend, Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm] using
      (Equiv.addRight (x 0)⁻¹).bijective.comp (hf j (Fin.tail x))

private theorem moment_extend {n} (f : Grid K n → K) (h : K → K) :
    moment (extend f) h = moment f (fun b => ∑ y : K, y * h (b+y⁻¹)) := by
  classical
  unfold moment
  rw [sum_split 0]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [Fin.insertNth_zero, extend, Fin.prod_univ_succ, mul_left_comm, mul_assoc, mul_comm]

private theorem moment_twice [DecidableEq K] {n} (f : Grid K n → K) :
    moment (extend (extend f)) dif = moment f response := by
  rw [moment_extend, moment_extend]
  congr 1
  funext b
  simp [response, Finset.mul_sum, mul_assoc, add_assoc]


/-! Interpolation in the tensor product of the one-variable monomial bases. -/
/-- Coefficient of degree j in the univariate indicator at a. The geometric
sum identity below proves its interpolation property. -/
private def weight (a : K) (j : ℕ) : K :=
  (if j = 0 then 1 else 0) - a^(q-1-j)

private theorem expand_point (x a : K) :
    (∑ j : Fin q, weight a j.val * x^j.val) = if x=a then 1 else 0 := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun j => weight a j * x^j)]
  simp only [weight, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  have hq : 0 < q := Fintype.card_pos
  have hfirst : (∑ j ∈ Finset.range q, if j=0 then x^j else 0) = 1 := by simp [hq]
  rw [hfirst]
  simp_rw [mul_comm (a^_) (x^_)]
  by_cases h : x=a
  · subst x
    simp [geom_sum₂_self, FiniteField.cast_card_eq_zero]
  · rw [if_neg h]
    have hh := geom_sum₂_mul x a q
    rw [FiniteField.pow_card, FiniteField.pow_card] at hh
    have hc : (∑ j ∈ Finset.range q, x^j*a^(q-1-j)) = 1 :=
      mul_right_cancel₀ (sub_ne_zero.mpr h) (hh.trans (one_mul _).symm)
    rw [hc, sub_self]

private def entry {n} (f : Grid K n → K) (d : Fin n → Fin q) : K :=
  ∑ x : Grid K n, f x * ∏ i, weight (x i) (d i).val

private theorem reconstruct {n} (f : Grid K n → K) (x : Grid K n) :
    (∑ d : Fin n → Fin q, entry f d * ∏ i, (x i)^(d i).val) = f x := by
  classical
  simp only [entry, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  have h (a : Grid K n) :
      (∑ d : Fin n → Fin q, ∏ i, weight (a i) (d i).val * x i ^ (d i).val) =
        if x = a then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i (j : Fin q) => weight (a i) j.val * x i ^ j.val)]
    simp_rw [expand_point]
    by_cases he : x=a
    · subst a; simp
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ a i := Function.ne_iff.mp he
      rw [if_neg he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp [h, mul_ite]

private theorem entry_high (hq : 3 < q) {n} {f : Grid K (n+1) → K} (hf : Local f)
    (d : Fin (n+1) → Fin q) (i : Fin (n+1)) (hi : (d i).val = q-1) : entry f d = 0 := by
  classical
  unfold entry
  rw [sum_split i]
  apply Finset.sum_eq_zero
  intro y _
  have hz : (∑ a : K, f (i.insertNth a y)) = 0 := by
    have hb := hf i (i.insertNth 0 y)
    simp only [Fin.update_insertNth] at hb
    exact (hb.sum_comp id).trans (sum_one hq)
  have hw (a : K) : weight a (d i).val = -1 := by simp [weight, hi, show q-1 ≠ 0 by omega]
  simp_rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hw,
    ← Finset.sum_mul, hz, zero_mul]

private theorem entry_top (hq : 3 < q) {n} (f : Grid K n → K) :
    entry f (fun _ => ⟨q-2, by omega⟩) = (-1)^n * moment f id := by
  classical
  have wt (x : K) : weight x (q-2) = -x := by
    simp [weight, show q-2 ≠ 0 by omega, show q-1-(q-2)=1 by omega]
  have wr (x : K) : weight x (q-2) = (-1) * x := by rw [wt, neg_one_mul]
  simp only [entry, wr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, moment,
    id_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

/-- Equivariance under field automorphisms, used below with Frobenius. -/
def Stable {n} (f : Grid K n → K) : Prop :=
  ∀ (e : K ≃+* K) (x : Grid K n), f (fun i => e (x i)) = e (f x)

private theorem entry_stable {n} {f : Grid K n → K} (hf : Stable f) (e : K ≃+* K)
    (d : Fin n → Fin q) : e (entry f d) = entry f d := by
  classical
  let E : Grid K n ≃ Grid K n := Equiv.piCongrRight (fun _ => e.toEquiv)
  have hw (a : K) (j : ℕ) : e (weight a j) = weight (e a) j := by
    by_cases hj : j=0 <;> simp [weight, hj]
  unfold entry
  rw [map_sum]
  apply Fintype.sum_equiv E
  intro x
  simp only [map_mul, map_prod, hw, ← hf e]
  rfl


private theorem stable_extend {n} {f : Grid K n → K} (hf : Stable f) : Stable (extend f) := by
  intro e x
  simpa [extend, Fin.tail, map_add, map_inv₀] using
    congrArg (fun z => z + (e (x 0))⁻¹) (hf e (Fin.tail x))

private theorem stable_swap [DecidableEq K] {n} {f : Grid K n → K} (hf : Stable f) :
    Stable (fun x => swap (f x)) := by
  intro e x
  change swap (f (fun i => e (x i))) = e (swap (f x))
  rw [hf]
  by_cases h : f x = 0
  · simp [h, swap]
  by_cases h' : f x = 1
  · simp [h', swap]
  have e0 : e (f x) ≠ 0 := by simpa using h
  have e1 : e (f x) ≠ 1 := by simpa using h'
  simp [swap, Equiv.swap_apply_of_ne_of_ne, h, h', e0, e1]

private theorem local_swap [DecidableEq K] {n} {f : Grid K n → K} (hf : Local f) :
    Local (fun x => swap (f x)) := fun i x => (swap (K := K)).bijective.comp (hf i x)

private def Live [DecidableEq K] (n : ℕ) := ∃ f : Grid K n → K,
  Local f ∧ Stable f ∧ moment f dif ≠ 0

private theorem live_all [DecidableEq K] (hq : 3 < q) (h2 : (2 : K) ≠ 0) (n : ℕ) :
    Live (K := K) n := by
  let z : Grid K 0 → K := fun _ => 0
  have zl : Local z := fun i => Fin.elim0 i
  have zs : Stable z := by intro e x; simp [z]
  have mz (h : K → K) : moment z h = h 0 := by simp [moment, z]
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨z, zl, zs, by simp [mz, dif]⟩
  | one =>
    refine ⟨extend z, local_extend zl, stable_extend zs, ?_⟩
    rw [moment_extend, mz]
    simp [dif, mul_sub, mul_ite, Finset.sum_sub_distrib]
  | more n hn _ =>
    obtain ⟨f, hl, hs, hd⟩ := hn
    let g := fun x => swap (f x)
    have hresp : response (1:K) - response (0:K) = -((2:K)*2) := by
      have ha := kernel_mul hq (1:K) one_ne_zero
      have hb := kernel_mul hq (-1:K) (neg_ne_zero.mpr one_ne_zero)
      simp only [one_mul, inv_one] at ha
      simp only [neg_mul, one_mul, inv_neg, inv_one] at hb
      rw [response_eq, response_eq]
      simp only [sub_self, neg_zero, sub_zero, kernel_zero hq]
      linear_combination ha - hb
    have hdif : moment (extend (extend g)) dif - moment (extend (extend f)) dif ≠ 0 := by
      rw [moment_twice, moment_twice, moment_swap, hresp]
      exact mul_ne_zero hd (neg_ne_zero.mpr (mul_ne_zero h2 h2))
    by_cases h : moment (extend (extend f)) dif = 0
    · refine ⟨extend (extend g), local_extend (local_extend (local_swap hl)),
        stable_extend (stable_extend (stable_swap hs)), ?_⟩
      simpa [h] using hdif
    · exact ⟨_, local_extend (local_extend hl), stable_extend (stable_extend hs), h⟩

private def bit (a : K) : K := if a=0 ∨ a=1 then 1 else 0

private theorem char_two_witness (h2 : (2 : K) = 0) (n : ℕ) :
    ∃ f : Grid K n → K, Local f ∧ Stable f ∧ moment f id ≠ 0 := by
  classical
  let s : Grid K n → K := fun x => ∑ i, x i
  let g : Grid K n → K := fun x => s x + ∏ i, bit (x i)
  have ls : Local s := by
    intro i x
    simpa [s, Finset.sum_update_of_mem (Finset.mem_univ i)] using
      (Equiv.addRight (∑ j ∈ (Finset.univ \ {i}), x j)).bijective
  have ss : Stable s := by intro e x; simp [s]
  have lg : Local g := by
    intro i x
    let c := ∑ j ∈ (Finset.univ \ {i}), x j
    let b := ∏ j ∈ (Finset.univ \ {i}), bit (x j)
    have re (a : K) : g (update x i a) = (a + bit a * b) + c := by
      have up : (fun j => bit (update x i a j)) = update (fun j => bit (x j)) i (bit a) := by
        funext j
        by_cases h : j=i
        · subst j
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne h, Function.update_of_ne h]
      simp only [g, s, up, Finset.sum_update_of_mem (Finset.mem_univ i),
        Finset.prod_update_of_mem (Finset.mem_univ i), c, b]
      ring
    simp_rw [re]
    by_cases hb : ∀ j ∈ (Finset.univ \ {i}), x j=0 ∨ x j=1
    · have bv : b = 1 := Finset.prod_eq_one (fun j hj => if_pos (hb j hj))
      have sw (a : K) : a + bit a * b = swap a := by
        rw [bv, mul_one]
        by_cases h : a=0
        · simp [h, bit, swap]
        by_cases h' : a=1
        · simpa [h', bit, swap, ← one_add_one_eq_two] using h2
        simp [bit, h, h', swap, Equiv.swap_apply_of_ne_of_ne h h']
      simp_rw [sw]
      exact (Equiv.addRight c).bijective.comp (swap (K := K)).bijective
    · push_neg at hb
      obtain ⟨j, hj, h0, h1⟩ := hb
      have bv : b=0 := Finset.prod_eq_zero hj (by simp [bit, h0, h1])
      simpa [bv] using (Equiv.addRight c).bijective
  have sg : Stable g := by
    intro e x
    have hb (a : K) : bit (e a) = e (bit a) := by
      by_cases h : a=0 ∨ a=1 <;> simp [bit, h]
    simp [g, ss e, hb]
  have del : moment g id - moment s id = 1 := by
    simp only [moment, id_eq, ← Finset.sum_sub_distrib]
    have pt (x : Grid K n) :
        (∏ i, x i) * g x - (∏ i, x i) * s x = ∏ i, x i * bit (x i) := by
      rw [Finset.prod_mul_distrib]
      dsimp [g]; ring
    simp_rw [pt]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : K) => a * bit a)]
    have hb (a : K) : a * bit a = if a=1 then 1 else 0 := by
      by_cases h : a=0 <;> by_cases h' : a=1 <;> simp [bit, h, h']
    simp [hb]
  by_cases h : moment s id=0
  · exact ⟨g, lg, sg, by simpa [h] using del.trans_ne one_ne_zero⟩
  · exact ⟨s, ls, ss, h⟩

private theorem witness (hq : 3 < q) (n : ℕ) :
    ∃ f : Grid K n → K, Local f ∧ Stable f ∧ moment f id ≠ 0 := by
  classical
  by_cases h2 : (2:K) = 0
  · exact char_two_witness h2 n
  obtain ⟨f, hl, hs, hd⟩ := live_all hq h2 n
  by_cases h : moment f id = 0
  · refine ⟨_, local_swap hl, stable_swap hs, ?_⟩
    have hh := moment_swap f id
    simp [h] at hh
    exact hh.trans_ne hd
  · exact ⟨f, hl, hs, h⟩


/-! Interpret the finite coefficient array as an actual mathlib polynomial. -/
private def exponent {m n : ℕ} (d : Fin n → Fin m) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (d i).val

private theorem exponent_inj {m n : ℕ} : Injective (@exponent m n) := by
  intro d b h
  funext i
  exact Fin.ext (DFunLike.congr_fun h i)

private def assemble {R : Type} [CommSemiring R] {m n : ℕ} (c : (Fin n → Fin m) → R) :
    MvPolynomial (Fin n) R := ∑ d, MvPolynomial.monomial (exponent d) (c d)

private theorem assemble_coeff {R : Type} [CommSemiring R] {m n : ℕ}
    (c : (Fin n → Fin m) → R) (d : Fin n → Fin m) :
    (assemble c).coeff (exponent d) = c d := by
  classical
  simp [assemble, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, exponent_inj.eq_iff]

private theorem assemble_support {R : Type} [CommSemiring R] {m n : ℕ}
    (c : (Fin n → Fin m) → R) {u : Fin n →₀ ℕ} (hu : u ∈ (assemble c).support) :
    ∃ d, u=exponent d ∧ c d ≠ 0 := by
  classical
  have h := MvPolynomial.mem_support_iff.mp hu
  by_contra! hh
  apply h
  rw [assemble, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro d _
  by_cases he : u=exponent d
  · simp [MvPolynomial.coeff_monomial, he, hh d he]
  · simp [MvPolynomial.coeff_monomial, Ne.symm he]

private theorem assemble_eval {R : Type} [CommSemiring R] {m n : ℕ}
    (c : (Fin n → Fin m) → R) (phi : R →+* K) (x : Grid K n) :
    (assemble c).eval₂ phi x = ∑ d, phi (c d) * ∏ i, (x i) ^ (d i).val := by
  classical
  change (MvPolynomial.eval₂Hom phi x) _ = _
  simp only [assemble, map_sum, MvPolynomial.eval₂Hom_monomial]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- Polynomials with coefficients in the prime subfield of K.  Each exponent
is at most |K|-2, so these are already reduced polynomial representatives. -/
def FullTheorem : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], 3 < Fintype.card K →
    ∀ n : ℕ, 1 ≤ n → ∃ P : MvPolynomial (Fin n) (⊥ : Subfield K),
      (∀ i, P.degreeOf i ≤ Fintype.card K-2) ∧
      P.totalDegree = n * (Fintype.card K-2) ∧
      Local (fun x : Grid K n => P.eval₂ (⊥ : Subfield K).subtype x)

theorem primeField_local_permutation : FullTheorem := by
  classical
  unfold FullTheorem
  intro K _ _ hq n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨f, hl, hs, hm⟩ := witness hq (m+1)
  let p := ringChar K
  letI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let c (d : Fin (m+1) → Fin (Fintype.card K)) : (⊥ : Subfield K) :=
    ⟨entry f d, (Subfield.mem_bot_iff_pow_eq_self K p).2 (entry_stable hs (frobeniusEquiv K p) d)⟩
  let P := assemble c
  have bound {u : Fin (m+1) →₀ ℕ} (hu : u ∈ P.support) (i : Fin (m+1)) :
      u i ≤ Fintype.card K-2 := by
    obtain ⟨d,rfl,hd⟩ := assemble_support c hu
    change (d i).val ≤ _
    by_contra! hh
    have hi := (d i).isLt
    have he := entry_high hq hl d i (by omega)
    apply hd
    exact Subtype.ext he
  have degsum (u : Fin (m+1) →₀ ℕ) :
      (u.sum fun _ e => e) = ∑ i, u i :=
    Finsupp.sum_fintype _ _ (fun _ => rfl)
  let d : Fin (m+1) → Fin (Fintype.card K) := fun _ => ⟨Fintype.card K-2, by omega⟩
  have htop : exponent d ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, assemble_coeff]
    intro h
    have he : entry f d = 0 := congrArg Subtype.val h
    change entry f (fun _ => ⟨Fintype.card K-2, _⟩) = 0 at he
    rw [entry_top hq] at he
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hm) he
  refine ⟨P, fun i => MvPolynomial.degreeOf_le_iff.mpr (fun u hu => bound hu i), le_antisymm ?_ ?_, ?_⟩
  · apply Finset.sup_le
    intro u hu
    rw [degsum]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound hu i))
  · have hh := MvPolynomial.le_totalDegree htop
    rw [degsum] at hh
    simpa [exponent, d] using hh
  · have he (x : Grid K (m+1)) : P.eval₂ (⊥ : Subfield K).subtype x = f x := by
      rw [assemble_eval]
      exact reconstruct f x
    simpa only [he] using hl



/-- The bound applies even to reduced local permutations with unrestricted
coefficients in the extension field. -/
def UpperBound : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], 3 < Fintype.card K →
    ∀ n : ℕ, 1 ≤ n → ∀ P : MvPolynomial (Fin n) K,
      (∀ i, P.degreeOf i < Fintype.card K) →
      Local (fun x : Grid K n => MvPolynomial.eval x P) →
      P.totalDegree ≤ n * (Fintype.card K-2)

theorem reduced_local_degree_le : UpperBound := by
  classical
  unfold UpperBound
  intro K _ _ hq n hn P hred hl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let f (x : Grid K (m+1)) := MvPolynomial.eval x P
  let Q := assemble (entry f)
  have hQ {u : Fin (m+1) →₀ ℕ} (hu : u ∈ Q.support) (i : Fin (m+1)) :
      u i ≤ Fintype.card K-2 := by
    obtain ⟨d,rfl,hd⟩ := assemble_support (entry f) hu
    change (d i).val ≤ _
    by_contra! hh
    have hi := (d i).isLt
    exact hd (entry_high hq hl d i (by omega))
  have hPmem : P ∈ MvPolynomial.restrictDegree (Fin (m+1)) K (Fintype.card K-1) := by
    rw [MvPolynomial.mem_restrictDegree]
    intro u hu i
    have hh := MvPolynomial.degreeOf_le_iff.mp (le_refl (P.degreeOf i)) u hu
    have := hred i
    omega
  have hQmem : Q ∈ MvPolynomial.restrictDegree (Fin (m+1)) K (Fintype.card K-1) := by
    rw [MvPolynomial.mem_restrictDegree]
    intro u hu i
    exact (hQ hu i).trans (by omega)
  have he : P = Q := by
    apply sub_eq_zero.mp
    apply MvPolynomial.eq_zero_of_eval_eq_zero
    · intro x
      rw [map_sub, sub_eq_zero]
      change f x = Q.eval₂ (RingHom.id K) x
      rw [assemble_eval]
      exact (reconstruct f x).symm
    · exact (MvPolynomial.restrictDegree (Fin (m+1)) K (Fintype.card K-1)).sub_mem hPmem hQmem
  rw [he]
  apply Finset.sup_le
  intro u hu
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hQ hu i))

/-- The attained degree and the universal upper bound on reduced local permutations. -/
def SharpDegreeTheorem : Prop := FullTheorem ∧ UpperBound

theorem sharp_degree : SharpDegreeTheorem :=
  ⟨primeField_local_permutation, reduced_local_degree_le⟩

end
end PrimeFieldLPP

#print axioms PrimeFieldLPP.sharp_degree

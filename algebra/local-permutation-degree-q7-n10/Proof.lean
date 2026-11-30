import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Exact reduced degree in equation (3) of Gutiérrez and Jiménez Urroz
(DOI 10.1007/s13370-025-01247-3), specialized to q = 7 and n = 10. -/
namespace SevenCounterexample
open Finset Function
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev F := ZMod 7
abbrev Grid (n : ℕ) := Fin n → F
abbrev Poly := MvPolynomial (Fin 10) F

def transpose01 (s : F) : F := if s = 0 then 1 else if s = 1 then 0 else s
def combine (a b : F) : F := transpose01 (a^5 + b^5)

/-- m counts recurrence steps after the initial variable. Thus f₁₀ is recurrence 9. -/
def recurrence : (m : ℕ) → Grid (m+1) → F
  | 0, x => x 0
  | m+1, x => combine (recurrence m (Fin.init x)) (x (Fin.last (m+1)))

/-- Exactly the usual reduced representative modulo the relations Xᵢ⁷ = Xᵢ. -/
def Represents (P : Poly) : Prop :=
  (∀ i, P.degreeOf i ≤ 6) ∧ ∀ x, MvPolynomial.eval x P = recurrence 9 x

private def Local {n} (f : Grid n → F) :=
  ∀ (i : Fin n) (x : Grid n), Bijective (fun b => f (update x i b))

private theorem combine_right (a : F) : Bijective (combine a) := by
  have hi : ∀ a x y : F, combine a x = combine a y → x=y := by decide
  exact (Finite.injective_iff_bijective).mp (fun _ _ => hi a _ _)

private theorem local_recurrence (m : ℕ) : Local (recurrence m) := by
  induction m with
  | zero =>
    intro i x
    have hi : i=0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
    subst i
    simpa only [recurrence, update_self] using (bijective_id : Bijective (id : F → F))
  | succ m ih =>
    intro i x
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [recurrence, Fin.init_update_last] using combine_right (recurrence m (Fin.init x))
    · have hc (b : F) : Bijective (fun a : F => combine a b) := by
        simpa [combine, add_comm] using combine_right b
      simpa [recurrence, Fin.init_update_castSucc, Function.update_of_ne
        (Ne.symm (Fin.castSucc_ne_last j)), Function.comp_def] using
        (hc (x (Fin.last (m+1)))).comp (ih j (Fin.init x))

/-- Degree-j coefficient of the point indicator at b over F₇. -/
private def weight (b : F) (j : ℕ) : F := (if j=0 then 1 else 0) - b^(6-j)

private theorem dual_basis : ∀ k j : Fin 7,
    (∑ b : F, b^k.val * weight b j.val) = if k=j then 1 else 0 := by
  decide +kernel

private def entry {n} (f : Grid n → F) (d : Fin n → ℕ) : F :=
  ∑ x : Grid n, f x * ∏ i, weight (x i) (d i)

private theorem extract_coeff {n} (P : MvPolynomial (Fin n) F)
    (hr : ∀ i, P.degreeOf i ≤ 6) (d : Fin n →₀ ℕ) (hd : ∀ i, d i ≤ 6) :
    entry (fun x => MvPolynomial.eval x P) d = P.coeff d := by
  classical
  have mono (u : Fin n →₀ ℕ) (hu : u ∈ P.support) :
      (∑ x : Grid n, ∏ i, (x i)^(u i) * weight (x i) (d i)) =
        if u=d then 1 else 0 := by
    rw [← Fintype.prod_sum (fun i (a : F) => a^(u i) * weight a (d i))]
    have ortho (i : Fin n) : (∑ a : F, a^(u i) * weight a (d i)) =
        if u i=d i then 1 else 0 := by
      have h := MvPolynomial.degreeOf_le_iff.mp (hr i) u hu
      let a : Fin 7 := ⟨u i, by omega⟩
      let b : Fin 7 := ⟨d i, by have := hd i; omega⟩
      have hh := dual_basis a b
      have he : a = b ↔ u i = d i := Fin.ext_iff
      by_cases hval : u i = d i
      · simpa only [if_pos hval, if_pos (he.mpr hval)] using hh
      · simpa only [if_neg hval, if_neg (fun h' => hval (he.mp h'))] using hh
    simp_rw [ortho]
    by_cases h : u=d
    · subst u; simp
    · have hx : ∃ i, u i ≠ d i := Classical.not_forall.mp (fun he => h (Finsupp.ext he))
      obtain ⟨i,hi⟩ := hx
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp only [entry, MvPolynomial.eval_eq', Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
  calc
    _ = ∑ u ∈ P.support, if u=d then P.coeff u else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [mono u hu]
      split_ifs <;> simp
    _ = P.coeff d := by
      by_cases h : d ∈ P.support
      · simp [h]
      · simp [h, show P.coeff d = 0 by simpa [MvPolynomial.mem_support_iff] using h]

section Tensor
variable {A R : Type} [Fintype A] [CommRing R]

/-- Split a tensor-product sum into a line sum and a sum over the other inputs. -/
private theorem split_line {n} (i : Fin (n+1)) (v : (Fin (n+1) → A) → R) :
    ∑ x, v x = ∑ y : Fin n → A, ∑ a : A, v (i.insertNth a y) := by
  classical
  rw [← (i.insertNthEquiv (fun _ => A)).sum_comp v, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem constant_factor {n} (i : Fin (n+1))
    (f : (Fin (n+1) → A) → R) (w : Fin (n+1) → A → R) (c : R)
    (hc : ∀ a, w i a = c) (hz : ∀ y, ∑ a : A, f (i.insertNth a y) = 0) :
    (∑ x, f x * ∏ j, w j (x j)) = 0 := by
  classical
  rw [split_line i (fun x => f x * ∏ j, w j (x j))]
  apply Finset.sum_eq_zero
  intro y _
  simp_rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    hc, ← Finset.sum_mul, hz, zero_mul]

private theorem integrate_last {n} (v : (Fin n → A) → A → R) (w : Fin (n+1) → A → R) :
    (∑ x : Fin (n+1) → A, v (Fin.init x) (x (Fin.last n)) * ∏ i, w i (x i)) =
    ∑ y : Fin n → A, (∑ a, v y a * w (Fin.last n) a) * ∏ i, w i.castSucc (y i) := by
  classical
  let z := fun x : Fin (n+1) → A => v (Fin.init x) (x (Fin.last n)) * ∏ i, w i (x i)
  change (∑ x, z x) = _
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => A)).sum_comp z, Fintype.sum_prod_type,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  let x : Fin (n+1) → A := Fin.snoc (α := fun _ => A) y a
  change v (Fin.init x) (x (Fin.last n)) * (∏ i, w i (x i)) = _
  rw [Fin.prod_univ_castSucc (fun i => w i (x i))]
  dsimp only [x]
  simp only [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]
  ac_rfl

end Tensor

private theorem high_zero {n} {f : Grid (n+1) → F} (hl : Local f)
    (d : Fin (n+1) → ℕ) (i : Fin (n+1)) (hi : d i = 6) : entry f d = 0 := by
  change (∑ x, f x * ∏ j, weight (x j) (d j)) = 0
  apply constant_factor i f (fun j b => weight b (d j)) (-1)
  · intro a
    simp [hi, weight]
  · intro y
    have hb := hl i (i.insertNth 0 y)
    simp only [Fin.update_insertNth] at hb
    exact (hb.sum_comp id).trans (by decide +kernel : (∑ a : F, a) = 0)

/-- Exponents j,5,...,5. Index zero is the original x₁. -/
def shape (m j : ℕ) (i : Fin (m+1)) : ℕ := if i.val=0 then j else 5

private def pull (h : F → F) (a : F) : F := ∑ b : F, h (combine a b) * weight b 5

private theorem strip_last (m j : ℕ) (h : F → F) :
    entry (fun x => h (recurrence (m+1) x)) (shape (m+1) j) =
    entry (fun x => pull h (recurrence m x)) (shape m j) := by
  exact integrate_last (fun x a => h (combine (recurrence m x) a))
    (fun i a => weight a (shape (m+1) j i))

private def rows : Fin 10 → Fin 7 → F :=
  ![![0,1,2,3,4,5,6],
    ![2,2,5,2,4,2,4],
    ![0,2,4,1,2,5,0],
    ![2,2,2,4,2,6,3],
    ![0,2,1,0,4,0,0],
    ![2,2,1,1,6,0,2],
    ![0,3,4,2,2,3,0],
    ![3,3,0,4,1,5,5],
    ![0,6,0,6,0,2,0],
    ![6,6,2,0,1,1,5]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem checked_rows : ∀ k : Fin 9, ∀ a : F,
    pull (rows k.castSucc) a = rows k.succ a := by decide +kernel

private theorem coefficient_table (m k j : ℕ) (hk : m+k=9) :
    entry (fun x => rows ⟨k,by omega⟩ (recurrence m x)) (shape m j) =
      ∑ a : F, rows 9 a * weight a j := by
  classical
  induction m generalizing k with
  | zero =>
    have he : k=9 := by omega
    subst k
    change (∑ x : Grid 1, rows 9 (x 0) * ∏ i, weight (x i) (shape 0 j i)) = _
    apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) F)
    intro x
    rw [Fin.prod_univ_one]
    rfl
  | succ m ih =>
    rw [strip_last]
    have hh : pull (rows ⟨k,by omega⟩) = rows ⟨k+1,by omega⟩ :=
      funext (checked_rows ⟨k,by omega⟩)
    rw [hh]
    exact ih (k+1) (by omega)

private theorem first_row : ∀ a : F, rows 0 a = a := by decide +kernel

private theorem endpoints :
    (∑ a : F, rows 9 a * weight a 5) = 0 ∧
    (∑ a : F, rows 9 a * weight a 4) = 3 := by decide +kernel

noncomputable def powers (j : ℕ) : Fin 10 →₀ ℕ := Finsupp.equivFunOnFinite.symm (shape 9 j)

private theorem extreme_coeffs {P : Poly} (hP : Represents P) :
    P.coeff (powers 5) = 0 ∧ P.coeff (powers 4) = 3 := by
  have hc (j : ℕ) (hj : j ≤ 6) :
      P.coeff (powers j) = ∑ a : F, rows 9 a * weight a j := by
    rw [← extract_coeff P hP.1 (powers j) (by intro i; change (if i.val=0 then j else 5) ≤ 6; split <;> omega)]
    simp_rw [hP.2]
    change entry (recurrence 9) (shape 9 j) = _
    have hrow : (fun x => rows ⟨0, by decide⟩ (recurrence 9 x)) = recurrence 9 := funext fun x => first_row _
    exact (congrArg (fun v => entry v (shape 9 j)) hrow).symm.trans (coefficient_table 9 0 j rfl)
  exact ⟨(hc 5 (by decide)).trans endpoints.1, (hc 4 (by decide)).trans endpoints.2⟩

private theorem degree_exact {P : Poly} (hP : Represents P) : P.totalDegree = 49 := by
  classical
  have h := extreme_coeffs hP
  have hb (u : Fin 10 →₀ ℕ) (hu : u ∈ P.support) (i : Fin 10) : u i ≤ 5 := by
    have hr (j) := MvPolynomial.degreeOf_le_iff.mp (hP.1 j) u hu
    by_contra! hbad
    have hz := high_zero (local_recurrence 9) u i (by have := hr i; omega)
    have hc := extract_coeff P hP.1 u hr
    simp_rw [hP.2] at hc
    exact (MvPolynomial.mem_support_iff.mp hu) (hc.symm.trans hz)
  have deg (u : Fin 10 →₀ ℕ) : (u.sum fun _ e => e) = ∑ i, u i :=
    Finsupp.sum_fintype _ _ (fun _ => rfl)
  apply le_antisymm
  · apply Finset.sup_le
    intro u hu
    rw [deg]
    obtain ⟨i,hi⟩ : ∃ i, u i < 5 := by
      by_contra! he
      have eq : u = powers 5 := by
        ext i
        have e := le_antisymm (hb u hu i) (he i)
        simpa [powers, shape] using e
      exact (MvPolynomial.mem_support_iff.mp hu) (eq ▸ h.1)
    have lt := Finset.sum_lt_sum (s := Finset.univ)
      (fun i _ => hb u hu i) ⟨i, Finset.mem_univ i, hi⟩
    have hlt : (∑ i, u i) < 50 := by simpa using lt
    omega
  · have hs : powers 4 ∈ P.support := MvPolynomial.mem_support_iff.mpr
      (h.2.trans_ne (by decide : (3:F) ≠ 0))
    have hl := MvPolynomial.le_totalDegree hs
    rw [deg] at hl
    have hw : (∑ i : Fin 10, shape 9 4 i) = 49 := by decide +kernel
    change (∑ i : Fin 10, shape 9 4 i) ≤ _ at hl
    rwa [hw] at hl

private theorem exists_rep : ∃ P, Represents P := by
  have hh : recurrence 9 ∈ (MvPolynomial.restrictDegree (Fin 10) F (Fintype.card F-1)).map
      (MvPolynomial.evalₗ F (Fin 10)) := by rw [MvPolynomial.map_restrict_dom_evalₗ F (Fin 10)]; trivial
  obtain ⟨P,hP,he⟩ := hh
  refine ⟨P, fun i => MvPolynomial.degreeOf_le_iff.mpr (fun u hu => ?_), fun x => congrFun he x⟩
  have hb := (MvPolynomial.mem_restrictDegree (Fin 10) P _).mp hP u hu i
  exact hb

private theorem rep_unique {P Q : Poly} (hp : Represents P) (hq : Represents Q) : P = Q := by
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_eq_zero (Fin 10) F (P-Q)
  · intro x
    simp [hp.2, hq.2]
  · have mem {R : Poly} (h : Represents R) :
        R ∈ MvPolynomial.restrictDegree (Fin 10) F (Fintype.card F-1) := by
      apply (MvPolynomial.mem_restrictDegree (Fin 10) R _).mpr
      intro u hu i
      exact MvPolynomial.degreeOf_le_iff.mp (h.1 i) u hu
    exact (MvPolynomial.restrictDegree (Fin 10) F _).sub_mem (mem hp) (mem hq)

/-- The canonical reduced polynomial representing equation (3) in ten variables. -/
noncomputable def fTen : Poly := exists_rep.choose

def ExactDegree : Prop :=
  Represents fTen ∧ (∀ P, Represents P → P = fTen) ∧
  fTen.totalDegree = 49 ∧ fTen.coeff (powers 5) = 0 ∧ fTen.coeff (powers 4) = 3

theorem exact_degree : ExactDegree := by
  have hr : Represents fTen := exists_rep.choose_spec
  exact ⟨hr, fun _ hp => rep_unique hp hr, degree_exact hr, extreme_coeffs hr⟩

end SevenCounterexample

#print axioms SevenCounterexample.exact_degree

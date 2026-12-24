import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- A 0 = 1, so A m = a_{m+1} in Archer, Diaz-Lopez, Glass and Louwsma. -/
namespace CriticalGroups
open Finset
set_option maxHeartbeats 900000
noncomputable section

def S (x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, x i
def P (x : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, x i
lemma Ssucc (x : ℕ → ℝ) (n : ℕ) : S x (n+1) = S x n + x n :=
  sum_range_succ _ _
lemma Psucc (x : ℕ → ℝ) (n : ℕ) : P x (n+1) = P x n * x n :=
  prod_range_succ _ _
lemma Ppos {x : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, 0 < x i) : 0 < P x n :=
  Finset.prod_pos fun i hi => h i (mem_range.mp hi)

lemma log_term {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x-y) / x ≤ Real.log x - Real.log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  rw [sub_div, div_self hx.ne']
  linarith

lemma log_prefix (x y : ℕ → ℝ) (k : ℕ)
    (hx : ∀ i ≤ k, 0 < x i) (hy : ∀ i ≤ k, 0 < y i)
    (hs : ∀ i < k, x (i+1) ≤ x i)
    (hpr : ∀ j ≤ k, S x j ≤ S y j) :
    (S x (k+1)-S y (k+1))/x k ≤ Real.log (P x (k+1)) - Real.log (P y (k+1)) := by
  induction k with
  | zero =>
    simpa [S,P] using log_term (hx 0 le_rfl) (hy 0 le_rfl)
  | succ k ih =>
    have h1 := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
      (fun i hi => hs i (by omega)) (fun j hj => hpr j (by omega))
    have h2 := log_term (hx (k+1) le_rfl) (hy (k+1) le_rfl)
    have h3 : (S x (k+1) - S y (k+1)) / x (k+1) ≤ (S x (k+1) - S y (k+1)) / x k := by
      rw [div_le_div_iff₀ (hx _ le_rfl) (hx k (by omega))]
      exact mul_le_mul_of_nonpos_left (hs k (by omega)) (sub_nonpos.mpr (hpr _ le_rfl))
    rw [Ssucc x (k+1), Ssucc y (k+1), Psucc x (k+1), Psucc y (k+1)]
    rw [Real.log_mul (Ppos (n:=k+1) (x:=x) (fun i hi => hx i (by omega))).ne'
          (hx _ le_rfl).ne',
        Real.log_mul (Ppos (n:=k+1) (x:=y) (fun i hi => hy i (by omega))).ne'
          (hy _ le_rfl).ne']
    rw [show S x (k+1) + x (k+1) - (S y (k+1) + y (k+1)) =
            S x (k+1) - S y (k+1) + (x (k+1) - y (k+1)) by ring, add_div]
    linarith

theorem product_compare (x y : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i < n, 0 < x i) (hy : ∀ i < n, 0 < y i)
    (hs : ∀ i, i+1 < n → x (i+1) ≤ x i)
    (hpr : ∀ j < n, S x j ≤ S y j)
    (ht : S y n ≤ S x n) : P y n ≤ P x n := by
  cases n with
  | zero => simp [P]
  | succ k =>
    have h := log_prefix x y k (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
      (fun i hi => hs i (by omega)) (fun j hj => hpr j (by omega))
    have ha : 0 ≤ (S x (k+1)-S y (k+1)) / x k :=
      div_nonneg (sub_nonneg.mpr ht) (hx k (by omega)).le
    exact (Real.log_le_log_iff (Ppos hy) (Ppos hx)).mp (by linarith)

def A (g : ℝ) : ℕ → ℝ
  | 0 => g
  | j+1 => A g j * (A g j + 1)

def beta (g : ℝ) (j : ℕ) : ℝ := 1 / (A g j + 1)

lemma Ap {g : ℝ} (hg : 0 < g) (n : ℕ) : 0 < A g n := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [A]; positivity

lemma Ainc (g : ℝ) (n : ℕ) : A g n ≤ A g (n+1) := by
  rw [A]
  nlinarith [sq_nonneg (A g n)]

lemma Amono (g : ℝ) : Monotone (A g) := monotone_nat_of_le_succ (Ainc g)

lemma bp {g : ℝ} (hg : 0 < g) (n : ℕ) : 0 < beta g n := by
  unfold beta
  have := Ap hg n
  positivity

lemma beta_identity {g : ℝ} (hg : 0 < g) (n : ℕ) :
    S (beta g) n = 1/g-1/A g n ∧ P (beta g) n = g/A g n := by
  induction n with
  | zero => simp [S,P,A,hg.ne']
  | succ n ih =>
    have hn := Ap hg n
    rw [Ssucc, Psucc, ih.1, ih.2, A, beta]
    constructor
    · field_simp
      ring
    · field_simp

/-- The generalized Curtiss prefix inequality from the product-sum inequalities. -/
theorem curtiss (g : ℝ) (hg : 0 < g) (x : ℕ → ℝ) (m : ℕ) (hx : ∀ i < m, 0 < x i)
    (hs : ∀ i, i+1 < m → x (i+1) ≤ x i)
    (hr : ∀ j ≤ m, P x j ≤ g*(1/g-S x j)) : ∀ j ≤ m, S x j ≤ S (beta g) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_contra! hb
    have hp := product_compare x (beta g) j (fun i hi => hx i (by omega)) (fun i hi => bp hg i)
      (fun i hi => hs i (by omega)) (fun k hk => ih k hk (by omega)) hb.le
    have hn := mul_lt_mul_of_pos_left hb hg
    rw [(beta_identity hg j).1] at hn
    rw [(beta_identity hg j).2] at hp
    linarith [hr j hj, show g * (1 / A g j) = g / A g j by ring]

/-- Compare with a sequence in which only the last term has been decreased. -/
theorem lower_product (x z : ℕ → ℝ) (k : ℕ) (d : ℝ)
    (hx : ∀ i < k+1, 0 < x i) (hz : ∀ i < k, 0 < z i)
    (hl : d < z k)
    (hs : ∀ i, i+1 < k+1 → x (i+1) ≤ x i)
    (hpr : ∀ j ≤ k, S x j ≤ S z j)
    (ht : S z (k+1) - d ≤ S x (k+1)) :
    P z (k+1) - P z k * d ≤ P x (k+1) := by
  let y : ℕ → ℝ := fun i => if i = k then z k - d else z i
  have hyy : y k = z k - d := if_pos rfl
  have he : ∀ i < k, y i = z i := fun i hi => if_neg hi.ne
  have hsum (j : ℕ) (hj : j ≤ k) : S y j = S z j := by
    apply Finset.sum_congr rfl
    intro i hi
    exact he i (lt_of_lt_of_le (mem_range.mp hi) hj)
  have hprod : P y k = P z k := by
    apply Finset.prod_congr rfl
    intro i hi
    exact he i (mem_range.mp hi)
  have hy : ∀ i < k+1, 0 < y i := by
    intro i hi
    by_cases heq : i = k
    · rw [heq, hyy]
      exact sub_pos.mpr hl
    · rw [he i (by omega)]
      exact hz i (by omega)
  have hty : S y (k+1) ≤ S x (k+1) := by
    rw [Ssucc y, hsum k le_rfl, hyy, ← add_sub_assoc, ← Ssucc]
    exact ht
  have h := product_compare x y (k+1) hx hy hs
      (fun j hj => (hsum j (by omega)).symm ▸ hpr j (by omega)) hty
  rw [Psucc y, hprod, hyy, mul_sub, ← Psucc] at h
  exact h

/-- Redistribute the first three greedy terms, preserving their sum 41/42. -/
def Z (i : ℕ) : ℝ := if i < 2 then 1/3 else if i = 2 then 13/42 else beta 1 i

lemma Zp (i : ℕ) : 0 < Z i := by
  unfold Z
  split_ifs
  · norm_num
  · norm_num
  · exact bp (by norm_num : (0:ℝ) < 1) i

lemma Zidentity (n : ℕ) (hn : 3 ≤ n) :
    S Z n = S (beta 1) n ∧ P Z n = (13/9)*P (beta 1) n := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [S, P, Finset.sum_range_succ, Finset.prod_range_succ, Z, beta, A]
  | succ n hn ih =>
    have he : Z n = beta 1 n := by simp [Z, show ¬ n < 2 by omega, show n ≠ 2 by omega]
    rw [Ssucc, Ssucc, Psucc, Psucc, ih.1, ih.2, he, mul_assoc]
    exact ⟨rfl,rfl⟩

lemma Zprefix (x : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k)
    (hx : ∀ i < k+1, 0 < x i)
    (hs : ∀ i, i+1 < k+1 → x (i+1) ≤ x i)
    (hr : ∀ j ≤ k+1, P x j ≤ 1-S x j)
    (h0 : x 0 ≤ 1/3) : ∀ j ≤ k, S x j ≤ S Z j := by
  have h := curtiss 1 (by norm_num) x (k+1) hx hs (by simpa using hr)
  intro j hj
  by_cases hj3 : 3 ≤ j
  · rw [(Zidentity j hj3).1]
    exact h j (by omega)
  have h1 := hs 0 (by omega)
  have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hc with h|h|h <;> subst j <;> norm_num [S, Finset.sum_range_succ, Z] at * <;> linarith

lemma Zproduct (k : ℕ) (hk : 2 ≤ k) : P Z k ≤ 1/9 := by
  by_cases hk2 : k = 2
  · subst k
    norm_num [P, Finset.prod_range_succ, Z]
  have ha : 42 ≤ A 1 k := by
    have ha3 : A 1 3 = 42 := by norm_num [A]
    rw [← ha3]
    exact Amono 1 (by omega : 3 ≤ k)
  rw [(Zidentity k (by omega)).2, (beta_identity (by norm_num : (0:ℝ) < 1) k).2]
  have hp := Ap (by norm_num : (0:ℝ) < 1) k
  rw [mul_one_div, div_le_div_iff₀ hp (by norm_num : (0:ℝ) < 9)]
  linarith

/-- The exceptional cyclic case with two maximal labels. -/
theorem cyclic_core (x : ℕ → ℝ) (k : ℕ) (L : ℝ)
    (hk : 2 ≤ k)
    (hx : ∀ i < k+1, 0 < x i)
    (hs : ∀ i, i+1 < k+1 → x (i+1) ≤ x i)
    (hr : ∀ j ≤ k+1, P x j ≤ 1-S x j)
    (h0 : x 0 ≤ 1/3) (ht : S x (k+1) = 1-2/L)
    (hp : P x (k+1) = 1/L) : L < A 1 (k+1) := by
  by_contra! hL'
  have ha := Ap (by norm_num : (0:ℝ) < 1) (k+1)
  have hd := one_div_le_one_div_of_le ha hL'
  have hd0 := one_div_pos.mpr ha
  obtain ⟨hsz,hpz⟩ := Zidentity (k+1) (by omega)
  obtain ⟨hsb,hpb⟩ := beta_identity (by norm_num : (0:ℝ) < 1) (k+1)
  rw [hsb, div_one] at hsz
  rw [hpb] at hpz
  have hzk := mul_le_mul_of_nonneg_right (Zproduct k hk) hd0.le
  have hl : 1/A 1 (k+1) < Z k := by
    by_contra! h
    have hz := mul_le_mul_of_nonneg_left h (Ppos (n:=k) (x:=Z) (fun i _ => Zp i)).le
    rw [← Psucc, hpz] at hz
    linarith
  have ht' : S Z (k+1) - 1/A 1 (k+1) ≤ S x (k+1) := by
    rw [hsz, ht, show (2:ℝ) / L = 2*(1/L) by ring]
    linarith
  have hh := lower_product x Z k (1/A 1 (k+1)) hx (fun i _ => Zp i) hl hs
    (Zprefix x k hk hx hs hr h0) ht'
  rw [hpz, hp] at hh
  linarith

end
end CriticalGroups

open CriticalGroups

def CriticalCyclicGoal : Prop :=
  (∀ (g : ℝ), 0 < g → ∀ (x : ℕ → ℝ) (m : ℕ), (∀ i < m, 0 < x i) →
   (∀ i, i+1 < m → x (i+1) ≤ x i) →
   (∀ j ≤ m, P x j ≤ g*(1/g-S x j)) → ∀ j ≤ m, S x j ≤ S (beta g) j) ∧
  (∀ (x : ℕ → ℝ) (k : ℕ) (L : ℝ), 2 ≤ k →
    (∀ i < k+1, 0 < x i) →
    (∀ i, i+1 < k+1 → x (i+1) ≤ x i) →
    (∀ j ≤ k+1, P x j ≤ 1-S x j) → x 0 ≤ 1/3 →
    S x (k+1) = 1-2/L → P x (k+1) = 1/L → L < A 1 (k+1))

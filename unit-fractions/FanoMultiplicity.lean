import CriticalCyclic
import Mathlib.Tactic.LinearCombination

/- The analytic core of the even-index multiplicity argument.
   The lattice and unit-partition reductions are in FanoMultiplicity.md. -/
namespace FanoMultiplicity
open CriticalGroups
set_option maxHeartbeats 1500000
noncomputable section

/-- The greedy prefix with its last term adjusted to leave residual R. -/
theorem residual_product (g : ℝ) (k : ℕ) (x : ℕ → ℝ) (R : ℝ)
    (hg : 0 < g) (hx : ∀ i < k+1, 0 < x i)
    (hs : ∀ i, i+1 < k+1 → x (i+1) ≤ x i)
    (hr : ∀ j ≤ k+1, P x j ≤ g*(1/g-S x j))
    (hR : S x (k+1) = 1/g - R) (hw : A g k * R < 1) :
    g / A g k * (1 / A g k - R) ≤ P x (k+1) := by
  have hb := Ap hg k
  have hlt : R < 1 / A g k := by
    rw [lt_div_iff₀ hb, mul_comm]
    exact hw
  let d := beta g k - (1 / A g k - R)
  have hd : d < beta g k := sub_lt_self _ (sub_pos.mpr hlt)
  have hpr := curtiss g hg x (k+1) hx hs hr
  have ht : S (beta g) (k+1) - d ≤ S x (k+1) := by
    rw [Ssucc, (beta_identity hg k).1, hR]
    unfold d
    linarith
  have h := lower_product x (beta g) k d hx (fun i _ => bp hg i) hd hs
    (fun j hj => hpr j (by omega)) ht
  rw [Psucc, (beta_identity hg k).2, ← mul_sub] at h
  have he : beta g k - d = 1 / A g k - R := by unfold d; ring
  rw [he] at h
  exact h

/-- At high multiplicity the residual lies below the upper endpoint. -/
lemma cap (B H w u : ℝ) (hb : 6 ≤ B) (hc : H ≤ 4) (hu : u ≤ 3)
    (hu0 : 0 < u) (h : 2*(B+1)^2*w ≤ u*H*B) : w < 3/4 := by
  have hb0 : 0 < B := by linarith
  have hh : u*H ≤ 12 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hh hb0.le
  have h2 : 6*B < (3/4)*(B+1)^2 := by nlinarith [mul_nonneg hb0.le (sub_nonneg.mpr hb)]
  by_contra! hw
  have h3 := mul_le_mul_of_nonneg_left hw (sq_nonneg (B+1))
  linarith

/-- u=3 would require the stronger integral lower bound 2, which is impossible. -/
lemma strict_three (B w : ℝ) (hb : 6 ≤ B) (hw : w < 3/4)
    (hk : 2 ≤ (B+2)*w) : 3*B < 2*(B+1)^2*w*(1-w) := by
  have hb0 : 0 < B := by linarith
  have h1 : 0 < B-(B+2)*w := by nlinarith
  have h2 : 0 < B^2-4*B-8 := by nlinarith [sq_nonneg (B-6)]
  have h3 : 0 ≤ 2*(B+1)^2*((B+2)*w-2)*(B-(B+2)*w) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hk)) h1.le
  have h4 := mul_pos hb0 h2
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (B+2))
  linarith only [h3, h4]

/-- H = g*C/B^2, w = B*R, u = 1+2/r. The two alternatives encode integrality
    of g*C*R and its evenness if r=1. -/
theorem rigidity (B H w u : ℝ) (hb : 6 ≤ B) (hw : w < 3/4)
    (hw0 : 0 < w) (hu0 : 0 < u) (hc : H*(1-w) ≤ 1)
    (hk : (u ≤ 2 ∧ 1 ≤ H*B*w) ∨ (u = 3 ∧ 2 ≤ H*B*w))
    (h : 2*(B+1)^2*w ≤ u*H*B) :
    u = 2 ∧ (B+1)*w = 1 ∧ H*(1-w) = 1 ∧ 2*(B+1)^2*w = u*H*B := by
  have hb0 : 0 < B := by linarith
  have hw1 : 0 < 1-w := by linarith
  have h1 := mul_le_mul_of_nonneg_right h hw1.le
  have h2 := mul_le_mul_of_nonneg_left hc (mul_pos hu0 hb0).le
  have h3 : 2*(B+1)^2*w*(1-w) ≤ u*B := by linarith only [h1,h2]
  rcases hk with ⟨hu, hk⟩ | ⟨hu, hk⟩
  · have h4 : 1 ≤ (B+1)*w := by
      linarith only [mul_le_mul_of_nonneg_right hk hw1.le,
        mul_le_mul_of_nonneg_right hc (mul_pos hb0 hw0).le]
    have h5 : 0 < B-(B+1)*w := by nlinarith
    have h6 := mul_nonneg (sub_nonneg.mpr h4) h5.le
    have h7 := mul_le_mul_of_nonneg_right hu hb0.le
    have he : u = 2 := by
      apply mul_left_cancel₀ hb0.ne'
      linarith only [h3,h6,h7]
    have hz : (B+1)*w = 1 := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne h4 (Ne.symm hn))) h5
      linarith only [h3,hp,h7]
    have he1 : H*(1-w) = 1 := by
      apply mul_left_cancel₀ (mul_pos hu0 hb0).ne'
      linarith only [h1,h2,h6,h7]
    have he2 : 2*(B+1)^2*w = u*H*B := by
      apply mul_right_cancel₀ hw1.ne'
      linarith only [h1,h2,h6,h7]
    exact ⟨he,hz,he1,he2⟩
  · have hw2 : 2 ≤ (B+2)*w := by
      linarith only [mul_le_mul_of_nonneg_right hk hw1.le,
        mul_le_mul_of_nonneg_right hc (mul_pos hb0 hw0).le]
    rw [hu] at h3
    exact False.elim ((not_le.mpr (strict_three B w hb hw hw2)) h3)

/-- Analytic bound after the lattice reduction, with the equality constraints. -/
theorem even_bound (g : ℝ) (k : ℕ) (x : ℕ → ℝ) (B H w u : ℝ)
    (hg : 0 < g) (hb : 6 ≤ B) (he : B = A g k)
    (hw0 : 0 < w) (hu0 : 0 < u) (hh : 0 < H) (hc : H ≤ 4)
    (hx : ∀ i < k+1, 0 < x i)
    (hs : ∀ i, i+1 < k+1 → x (i+1) ≤ x i)
    (hr : ∀ j ≤ k+1, P x j ≤ g*(1/g-S x j))
    (hR : S x (k+1) = 1/g - w/B) (hp : H*(B^2 * P x (k+1)) = g)
    (hk : (u ≤ 2 ∧ 1 ≤ H*B*w) ∨ (u = 3 ∧ 2 ≤ H*B*w))
    (h : 2*(B+1)^2*w ≤ u*H*B) :
    u = 2 ∧ (B+1)*w = 1 ∧ H*(1-w) = 1 ∧ 2*(B+1)^2*w = u*H*B := by
  have hb0 : 0 < B := by linarith
  have hu : u ≤ 3 := by rcases hk with h|h <;> linarith [h.1]
  have hw := cap B H w u hb hc hu hu0 h
  have hwr : A g k * (w/B) < 1 := by
    rw [← he, mul_div_cancel₀ w hb0.ne']
    linarith
  have hl := residual_product g k x (w/B) hg hx hs hr hR hwr
  rw [← he] at hl
  have hl' : g*(1-w) ≤ B^2 * P x (k+1) := by
    have heq : B^2 * (g/B * (1/B - w/B)) = g*(1-w) := by field_simp; ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
  have hs' := mul_le_mul_of_nonneg_left hl' hh.le
  rw [hp] at hs'
  have hc' : H*(1-w) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hg
    linarith only [hs']
  exact rigidity B H w u hb hw hw0 hu0 hc' hk h

end
end FanoMultiplicity
open FanoMultiplicity CriticalGroups

def FanoMultiplicityGoal : Prop :=
  ∀ (g : ℝ) (k : ℕ) (x : ℕ → ℝ) (B H w u : ℝ),
    0 < g → 6 ≤ B → B = A g k →
    0 < w → 0 < u → 0 < H → H ≤ 4 →
    (∀ i < k+1, 0 < x i) →
    (∀ i, i+1 < k+1 → x (i+1) ≤ x i) →
    (∀ j ≤ k+1, P x j ≤ g*(1/g-S x j)) →
    S x (k+1) = 1/g - w/B → H*(B^2 * P x (k+1)) = g →
    ((u ≤ 2 ∧ 1 ≤ H*B*w) ∨ (u = 3 ∧ 2 ≤ H*B*w)) →
    2*(B+1)^2*w ≤ u*H*B →
    u = 2 ∧ (B+1)*w = 1 ∧ H*(1-w) = 1 ∧ 2*(B+1)^2*w = u*H*B

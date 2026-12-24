import FanoMultiplicity
import Mathlib.Data.Nat.GCD.Basic

/- Analytic core of the proposed solution to Baeuerle's Remark 4.5.
   C is the product of the first n-2 denominators, H = g*C/B^2,
   R is the sum of the last two reciprocals, w = B*R, J = B*(B+1)+g. -/
namespace FanoVolume
open CriticalGroups FanoMultiplicity
set_option maxHeartbeats 1800000
noncomputable section

lemma small_residual (g B J H w : ℝ)
    (hg : 0 < g) (hb : 6 ≤ B) (hbg : 3*g ≤ B)
    (hj : J = B*(B+1)+g) (hc : H ≤ 4) (hw : 0 < w)
    (h : (B+1)*J*w ≤ B*H*(B+g*w)) : w < 3/4 := by
  have hb0 : 0 < B := by linarith
  have h1 := mul_le_mul_of_nonneg_right hc (show 0 ≤ B*(B+g*w) by positivity)
  have h2 : B*(B^2+B+1) ≤ (B+1)*J - 4*B*g := by
    rw [hj]
    nlinarith
  have h3 : (B^2+B+1)*w ≤ 4*B := by
    apply le_of_mul_le_mul_left _ hb0
    linarith only [h,h1,mul_le_mul_of_nonneg_right h2 hw.le]
  by_contra! hw3
  have h4 := mul_le_mul_of_nonneg_left hw3 (show 0 ≤ B^2+B+1 by positivity)
  nlinarith

lemma sharp_endpoint (g B J H w : ℝ)
    (hg : 0 < g) (hb : 6 ≤ B) (hbg : 3*g ≤ B)
    (hj : J = B*(B+1)+g) (hc : H*(1-w) ≤ 1)
    (hw : 0 < w) (hu : w < 3/4) (hl : 1 ≤ (B+1)*w)
    (h : (B+1)*J*w ≤ B*H*(B+g*w)) :
    (B+1)*w = 1 ∧ H*(1-w) = 1 ∧ (B+1)*J*w = B*H*(B+g*w) := by
  have hb0 : 0 < B := by linarith
  have hj0 : 0 < J := by rw [hj]; positivity
  have hw1 : 0 < 1-w := by linarith
  have hp : 0 < B*(B+g*w) := by positivity
  have h1 := mul_le_mul_of_nonneg_right h hw1.le
  have h2 := mul_le_mul_of_nonneg_left hc hp.le
  have h3 : 0 < B^2-J*w := by
    have h3' := mul_lt_mul_of_pos_left hu hj0
    rw [hj] at h3' ⊢
    nlinarith
  have hid : (B+1)*J*w*(1-w) - B*(B+g*w) =
      ((B+1)*w-1)*(B^2-J*w) := by rw [hj]; ring
  have h4 := mul_nonneg (sub_nonneg.mpr hl) h3.le
  have h5 : (B+1)*w = 1 := by
    by_contra hn
    have h6 := mul_pos (sub_pos.mpr (lt_of_le_of_ne hl (Ne.symm hn))) h3
    linarith only [hid,h1,h2,h6]
  have h7 : H*(1-w) = 1 := by
    apply mul_left_cancel₀ hp.ne'
    linarith only [hid,h1,h2,h4]
  have h8 : (B+1)*J*w = B*H*(B+g*w) := by
    apply mul_right_cancel₀ hw1.ne'
    linarith only [hid,h1,h2,h4]
  exact ⟨h5,h7,h8⟩

theorem volume_bound (g : ℝ) (k : ℕ) (x : ℕ → ℝ) (B J H w : ℝ)
    (hg : 0 < g) (hb : 6 ≤ B) (he : B = A g k) (hbg : 3*g ≤ B)
    (hj : J = B*(B+1)+g) (hw0 : 0 < w) (hh : 0 < H) (hc : H ≤ 4)
    (hx : ∀ i < k+1, 0 < x i)
    (hs : ∀ i, i+1 < k+1 → x (i+1) ≤ x i)
    (hr : ∀ j ≤ k+1, P x j ≤ g*(1/g-S x j))
    (hR : S x (k+1) = 1/g - w/B) (hp : H*(B^2 * P x (k+1)) = g)
    (h : (B+1)*J*w ≤ B*H*(B+g*w)) :
    (B+1)*w = 1 ∧ H*(1-w) = 1 ∧ (B+1)*J*w = B*H*(B+g*w) := by
  have hb0 : 0 < B := by linarith
  have hw := small_residual g B J H w hg hb hbg hj hc hw0 h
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
  have hlower : 1 ≤ (B+1)*w := by
    have h0 := curtiss g hg x (k+1) hx hs hr (k+1) le_rfl
    rw [hR, (beta_identity hg (k+1)).1, A, ← he] at h0
    have h1 : 1/(B*(B+1)) ≤ w/B := by linarith
    rw [div_le_div_iff₀ (by positivity) hb0] at h1
    apply le_of_mul_le_mul_left _ hb0
    linarith only [h1]
  exact sharp_endpoint g B J H w hg hb hbg hj hc' hw0 hw hlower h

/-- For three denominators, D = g+k and d = gcd(a,b).
    The equality case requires the same lcm in the definitions of h,a,b. -/
theorem triangle (g k d a b h : ℕ)
    (hg : 2 ≤ g) (hk : 1 ≤ k) (hk' : k ≤ 2*g)
    (hdg : d ≤ g) (hdk : d ≤ k) (hda : d ∣ a)
    (hbound : a+b ≤ g+k+d) (hc : Nat.Coprime a h) :
    (g+k)*(a+b) ≤ k*(g+1)*(g+2) ∧
    ((g+k)*(a+b) = k*(g+1)*(g+2) →
      h*(g+k) = g*(g+1)*(g+2) → k = 1) := by
  have hgg : 2*g ≤ g^2 := by nlinarith
  have hw : (g+k)*(a+b) ≤ (g+k)*(g+k+d) :=
    Nat.mul_le_mul_left _ hbound
  have haux : (g+k)*(g+k+d) ≤ k*(g+1)*(g+2) ∧
      ((g+k)*(g+k+d) = k*(g+1)*(g+2) → k = 1 ∨ (g = 2 ∧ (k = 2 ∨ k = 4))) := by
    rcases le_total k g with hs | hs
    · have hh := Nat.mul_le_mul_left (g+k) (show g+k+d ≤ g+k+k by omega)
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 2*k ≤ g^2 by omega)
      have hm : k*g^2 = k*(2*k+v) := by rw [hv]
      have hkv := Nat.mul_le_mul_right v hk
      constructor
      · nlinarith only [hh,hv,hm,hkv]
      · intro he
        by_cases h1 : k = 1
        · exact Or.inl h1
        have h0 : v = 0 := by
          by_contra hn
          have ht := Nat.mul_lt_mul_of_pos_right (show 1 < k by omega) (show 0 < v by omega)
          nlinarith only [hh,hv,hm,he,ht]
        have h2 : g = 2 := by nlinarith
        right
        subst g
        norm_num at hv
        omega
    · have hh := Nat.mul_le_mul_left (g+k) (show g+k+d ≤ g+k+g by omega)
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show k ≤ g^2 by omega)
      have hm : k*g^2 = k*(k+v) := by rw [hv]
      have hkv := Nat.mul_le_mul_right v (show 2 ≤ k by omega)
      constructor
      · nlinarith only [hh,hv,hm,hkv]
      · intro he
        by_cases h2 : k = 2
        · omega
        have h0 : v = 0 := by
          by_contra hn
          have ht := Nat.mul_lt_mul_of_pos_right (show 2 < k by omega) (show 0 < v by omega)
          nlinarith only [hh,hv,hm,he,ht]
        have h2 : g = 2 := by nlinarith
        right
        subst g
        norm_num at hv
        omega
  refine ⟨hw.trans haux.1, ?_⟩
  intro he hl
  have he' := le_antisymm haux.1 (he ▸ hw : k*(g+1)*(g+2) ≤ (g+k)*(g+k+d))
  rcases haux.2 he' with h1 | ⟨rfl,hk2⟩
  · exact h1
  exfalso
  have heven : 2 ∣ h ∧ d = 2 := by
    rcases hk2 with rfl | rfl <;> norm_num at he' hl <;> omega
  rw [heven.2] at hda
  have hdiv := Nat.dvd_gcd hda heven.1
  rw [hc.gcd_eq_one] at hdiv
  omega

end
end FanoVolume

open FanoVolume CriticalGroups
def FanoVolumeGoal : Prop :=
  (∀ (g : ℝ) (k : ℕ) (x : ℕ → ℝ) (B J H w : ℝ),
    0 < g → 6 ≤ B → B = A g k → 3*g ≤ B → J = B*(B+1)+g →
    0 < w → 0 < H → H ≤ 4 →
    (∀ i < k+1, 0 < x i) →
    (∀ i, i+1 < k+1 → x (i+1) ≤ x i) →
    (∀ j ≤ k+1, P x j ≤ g*(1/g-S x j)) →
    S x (k+1) = 1/g - w/B → H*(B^2 * P x (k+1)) = g →
    (B+1)*J*w ≤ B*H*(B+g*w) →
    (B+1)*w = 1 ∧ H*(1-w) = 1 ∧ (B+1)*J*w = B*H*(B+g*w)) ∧
  (∀ g k d a b h : ℕ, 2 ≤ g → 1 ≤ k → k ≤ 2*g → d ≤ g → d ≤ k → d ∣ a →
    a+b ≤ g+k+d → Nat.Coprime a h →
    (g+k)*(a+b) ≤ k*(g+1)*(g+2) ∧
      ((g+k)*(a+b) = k*(g+1)*(g+2) → h*(g+k) = g*(g+1)*(g+2) → k = 1))

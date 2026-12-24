import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Core finite inequalities for the polynomial covering paper. -/
namespace PolynomialCovers
set_option maxHeartbeats 1100000

/-- Interpolation at three congruent divisors, with the step q cancelled. -/
theorem triple_divisibility (N q a b c i j : ℕ)
    (cop : Nat.Coprime N q) (ha : a ∣ N) (hb : b ∣ N) (hc : c ∣ N)
    (ab : b = a + q*i) (bc : c = b + q*j) :
    a*b*c ∣ N*i*j*(i+j) := by
  have cp : Nat.Coprime (a*b*c) (q^2) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
    exact ⟨⟨Nat.Coprime.of_dvd_left ha cop, Nat.Coprime.of_dvd_left hb cop⟩,
       Nat.Coprime.of_dvd_left hc cop⟩
  have da : a*b*c ∣ N*j*b*c := by
    obtain ⟨x,h⟩ := ha
    exact ⟨x*j,by rw [h]; ring⟩
  have dc : a*b*c ∣ N*i*a*b := by
    obtain ⟨x,h⟩ := hc
    exact ⟨x*i,by rw [h]; ring⟩
  have db : a*b*c ∣ N*(i+j)*a*c := by
    obtain ⟨x,h⟩ := hb
    exact ⟨x*(i+j),by rw [h]; ring⟩
  have he : N*j*b*c + N*i*a*b = N*(i+j)*a*c + q^2*(N*i*j*(i+j)) := by
    rw [bc, ab]
    ring
  apply cp.dvd_of_dvd_mul_left
  apply (Nat.dvd_add_iff_right db).mpr
  rw [← he]
  exact dvd_add da dc

/-- No three distinct divisors in [q,B] in the same class if t^5 < q. -/
theorem three_large (q t B a b c i j : ℕ)
    (hq : 0 < q) (hB : q*t+1 = 4*B)
    (hlo : q ≤ a) (hhi : c ≤ B)
    (ha : a ∣ B^2) (hb : b ∣ B^2) (hc : c ∣ B^2)
    (hi : 0 < i) (hj : 0 < j) (ab : b = a + q*i) (bc : c = b + q*j) :
    q ≤ t^5 := by
  have hcop : Nat.Coprime B q := by
    apply Nat.eq_one_of_dvd_one
    have h1 : Nat.gcd B q ∣ q*t := dvd_mul_of_dvd_left (Nat.gcd_dvd_right B q) t
    have h2 : Nat.gcd B q ∣ 4*B := dvd_mul_of_dvd_right (Nat.gcd_dvd_left B q) 4
    exact (Nat.dvd_add_iff_right h1).mpr (hB.symm ▸ h2)
  have hpos : 0 < B := by omega
  have hbt : B ≤ q*t := by omega
  have hsum : i+j ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ hq
    rw [mul_add]
    omega
  have hp := triple_divisibility (B^2) q a b c i j (hcop.pow_left 2) ha hb hc ab bc
  have bound := Nat.le_of_dvd (by positivity : 0 < B^2*i*j*(i+j)) hp
  have lo : q*q*q ≤ a*b*c := Nat.mul_le_mul (Nat.mul_le_mul hlo (by omega)) (by omega)
  have up : B^2*i*j*(i+j) ≤ (q*t)^2*t*t*t :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hbt 2)
      (by omega)) (by omega)) hsum
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q*q by positivity)
  calc
    q*q*q ≤ a*b*c := lo
    _ ≤ B^2*i*j*(i+j) := bound
    _ ≤ (q*t)^2*t*t*t := up
    _ = q*q*t^5 := by ring

open Finset

/-- Reweight one finite probability space, paying at most twice the
    square of the initial forbidden mass. -/
theorem one_step (n : ℕ) (w : Fin n → ℝ) (E : Finset (Fin n))
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ v : Fin n → ℝ, (∑ i, v i) = 1 ∧ (∀ i, 0 ≤ v i ∧ v i ≤ 2*w i) ∧
      (∑ i ∈ E, v i) ≤ 2*(∑ i ∈ E, w i)^2 := by
  classical
  let a := ∑ i ∈ E, w i
  by_cases he : a ≤ 1/2
  · let f : Fin n → ℝ := fun i => if i ∈ E then w i else 0
    let v : Fin n → ℝ := fun i => (w i - f i)/(1-a)
    have hf : ∑ i, f i = a := by
      simp [f, a, ← Finset.sum_filter]
    have hp : 0 < 1-a := by linarith
    refine ⟨v, ?_, ?_, ?_⟩
    · unfold v
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ht, hf, div_self hp.ne']
    · intro i
      by_cases hi : i ∈ E
      · simp [v, f, hi, hw i]
      · have h : v i = w i / (1-a) := by simp [v, f, hi]
        rw [h]
        refine ⟨div_nonneg (hw i) hp.le, (div_le_iff₀ hp).mpr ?_⟩
        nlinarith [hw i]
    · have hzero : ∑ i ∈ E, v i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp [v, f, hi]
      rw [hzero]
      positivity
  · refine ⟨w, ht, fun i => ⟨hw i, by linarith [hw i]⟩, ?_⟩
    change a ≤ 2*a^2
    nlinarith

end PolynomialCovers
open PolynomialCovers

def PolynomialCoversGoal : Prop :=
  (∀ q t B a b c i j : ℕ, 0 < q → q*t+1 = 4*B →
    q ≤ a → c ≤ B → a ∣ B^2 → b ∣ B^2 → c ∣ B^2 →
    0 < i → 0 < j → b = a + q*i → c = b + q*j → q ≤ t^5) ∧
  (∀ (n : ℕ) (w : Fin n → ℝ) (E : Finset (Fin n)),
    (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
    ∃ v : Fin n → ℝ, (∑ i, v i) = 1 ∧ (∀ i, 0 ≤ v i ∧ v i ≤ 2*w i) ∧
    (∑ i ∈ E, v i) ≤ 2*(∑ i ∈ E, w i)^2)

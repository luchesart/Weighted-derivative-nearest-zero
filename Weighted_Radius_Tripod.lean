import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three real poles and the scalar tripod comparison

Companion to Section 5 of “How far can the nearest zero of a weighted derivative be?”
by Latchezar P. Tomov. Paste this file into the Lean Web Editor with mathlib v4.24.0:
https://live.lean-lang.org/#project=mathlib-v4.24.0

The declarations below relate the scalar equality case to the critical points of a
cubic, compare corresponding real zeros inside one pole gap, and give a
fixed-pole perturbation example. The final commands audit the public declarations.
-/

/-! Real-variable identities for the three-arm comparison in the weighted-derivative problem. -/
namespace WeightedRadius.Tripod

/-- Sum of the reciprocal arm lengths. -/
noncomputable def reciprocalSum (a b c : ℝ) : ℝ := 1 / a + 1 / b + 1 / c

/-- Total arm length times the sum of reciprocal lengths. -/
noncomputable def armProduct (a b c : ℝ) : ℝ := (a + b + c) * reciprocalSum a b c

/-- Total distance between the three pairs of tips, divided by the scalar tripod comparison. -/
noncomputable def tripodRatio (a b c : ℝ) : ℝ := 2 * (a + b + c) / (a + b + c - 1 / reciprocalSum a b c)

theorem armProduct_sub_nine {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    armProduct a b c - 9 =
      (a - b)^2 / (a * b) + (a - c)^2 / (a * c) + (b - c)^2 / (b * c) := by
  unfold armProduct reciprocalSum
  field_simp [ha.ne', hb.ne', hc.ne']
  ring

theorem nine_le_armProduct {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9 ≤ armProduct a b c := by
  apply sub_nonneg.mp
  rw [armProduct_sub_nine ha hb hc]
  exact add_nonneg (add_nonneg (div_nonneg (sq_nonneg _) (mul_pos ha hb).le)
    (div_nonneg (sq_nonneg _) (mul_pos ha hc).le)) (div_nonneg (sq_nonneg _) (mul_pos hb hc).le)

theorem armProduct_eq_nine_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    armProduct a b c = 9 ↔ a = b ∧ b = c := by
  have hid := armProduct_sub_nine ha hb hc
  constructor
  · intro hx
    have h₁ := div_nonneg (sq_nonneg (a - b)) (mul_pos ha hb).le
    have h₂ := div_nonneg (sq_nonneg (a - c)) (mul_pos ha hc).le
    have h₃ := div_nonneg (sq_nonneg (b - c)) (mul_pos hb hc).le
    constructor
    · by_contra hab
      have h := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) (mul_pos ha hb)
      linarith
    · by_contra hbc
      have h := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hbc)) (mul_pos hb hc)
      linarith
  · rintro ⟨rfl, rfl⟩
    apply sub_eq_zero.mp
    simpa using hid

theorem tripodRatio_deficit {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    9 / 4 - tripodRatio a b c =
      (armProduct a b c - 9) / (4 * (armProduct a b c - 1)) := by
  have hA := nine_le_armProduct ha hb hc
  have hu : 0 < reciprocalSum a b c :=
    add_pos (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb)) (one_div_pos.mpr hc)
  have h₁ : 0 < armProduct a b c - 1 := by linarith
  have h₂ : 0 < a + b + c - 1 / reciprocalSum a b c := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hu).mpr
    change 1 < armProduct a b c
    linarith
  have h : tripodRatio a b c = 2 * armProduct a b c / (armProduct a b c - 1) := by
    unfold tripodRatio
    apply (div_eq_div_iff h₂.ne' h₁.ne').mpr
    unfold armProduct
    rw [mul_sub, mul_sub]
    have hcancel : 2 * ((a + b + c) * reciprocalSum a b c) *
        (1 / reciprocalSum a b c) = 2 * (a + b + c) := by
      rw [← mul_assoc, mul_assoc (2 * (a + b + c)), mul_one_div_cancel hu.ne', mul_one]
    rw [hcancel]
    ring
  rw [h]
  field_simp [h₁.ne']
  ring

theorem tripodRatio_le_nine_fourths {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodRatio a b c ≤ 9 / 4 := by
  have hA := nine_le_armProduct ha hb hc
  apply sub_nonneg.mp
  rw [tripodRatio_deficit ha hb hc]
  exact div_nonneg (by linarith) (by linarith)

theorem tripodRatio_eq_nine_fourths_iff {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    tripodRatio a b c = 9 / 4 ↔ a = b ∧ b = c := by
  have hgap := tripodRatio_deficit ha hb hc
  have hA := nine_le_armProduct ha hb hc
  have hd : 4 * (armProduct a b c - 1) ≠ 0 := by linarith
  constructor
  · intro h
    rw [h, sub_self] at hgap
    have hz := (div_eq_iff hd).mp hgap.symm
    apply (armProduct_eq_nine_iff ha hb hc).mp
    linarith
  · intro h
    rw [(armProduct_eq_nine_iff ha hb hc).mpr h] at hgap
    norm_num at hgap
    linarith

private theorem pearsonTerm {p : ℝ} (hp : 0 < p) :
    (p - 1 / 3)^2 / p = p - 2 / 3 + (1 / p) / 9 := by
  field_simp [hp.ne']
  ring

/-- Exact weighted squared deviation of the three normalized contributions from equality. -/
theorem pearson_deficit {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hsum : p + q + r = 1) :
    (p - 1 / 3)^2 / p + (q - 1 / 3)^2 / q + (r - 1 / 3)^2 / r =
      (reciprocalSum p q r - 9) / 9 := by
  rw [pearsonTerm hp, pearsonTerm hq, pearsonTerm hr]
  unfold reciprocalSum
  linarith

/-- Any two of the three arms bound the contrast. The middle arm is allowed to vary freely. -/
theorem endpoint_contrast_sqrt_arms {u b v : ℝ} (hu : 0 < u) (hb : 0 < b) (hv : 0 < v) :
    ((v-u)/(v+u))^2 ≤
      (Real.sqrt (armProduct (u^2) b (v^2)) - 3) /
        (Real.sqrt (armProduct (u^2) b (v^2)) + 1) := by
  let A := armProduct (u^2) b (v^2)
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 9).trans
    (nine_le_armProduct (sq_pos_of_pos hu) hb (sq_pos_of_pos hv))
  have hid : b * ((u*v)^2*A - (u^2+u*v+v^2)^2) =
      (u^2+v^2)*(b-u*v)^2 := by
    unfold A armProduct reciprocalSum
    field_simp [hu.ne', hb.ne', hv.ne']
    ring
  have h₁ : (u^2+u*v+v^2)^2 ≤ (u*v*Real.sqrt A)^2 := by
    rw [mul_pow, Real.sq_sqrt hA]
    apply sub_nonneg.mp
    apply (nonneg_of_mul_nonneg_right (a := b) _ hb)
    rw [hid]
    exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have h₂ := (sq_le_sq₀ (add_nonneg (add_nonneg (sq_nonneg u) (mul_pos hu hv).le) (sq_nonneg v))
    (mul_nonneg (mul_pos hu hv).le (Real.sqrt_nonneg A))).mp h₁
  change ((v-u)/(v+u))^2 ≤ (Real.sqrt A-3)/(Real.sqrt A+1)
  rw [div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos (add_pos hv hu))
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one)).mpr
  nlinarith only [h₂]

/-- For extreme arms a and c this is the bound with the square root of their ratio. -/
theorem endpoint_contrast {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((Real.sqrt (c/a)-1)/(Real.sqrt (c/a)+1))^2 ≤
      (Real.sqrt (armProduct a b c) - 3) / (Real.sqrt (armProduct a b c) + 1) := by
  have hu := Real.sqrt_pos.mpr ha
  have hv := Real.sqrt_pos.mpr hc
  have h := endpoint_contrast_sqrt_arms hu hb hv
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hc.le] at h
  rw [Real.sqrt_div hc.le a]
  rw [div_sub_one hu.ne', div_add_one hu.ne', div_div_div_cancel_right₀ hu.ne']
  exact h

end WeightedRadius.Tripod

/-! The three-pole numerator and its reciprocal coordinates. -/

namespace WeightedRadius.Tripod
open Polynomial
open scoped Polynomial BigOperators

/-- The cubic with the three transformed pole coordinates as its roots. -/
noncomputable def poleCubic (b₁ b₂ b₃ : ℝ) : ℝ[X] :=
  (X - C b₁) * (X - C b₂) * (X - C b₃)

/-- The numerator after the three normalized weights have been transformed. -/
noncomputable def transformedNumerator (b₁ b₂ b₃ p₁ p₂ p₃ : ℝ) : ℝ[X] :=
  C p₁ * (X - C b₂) * (X - C b₃) +
  C p₂ * (X - C b₁) * (X - C b₃) +
  C p₃ * (X - C b₁) * (X - C b₂)

private theorem poleCubic_derivative (b₁ b₂ b₃ : ℝ) :
    (poleCubic b₁ b₂ b₃).derivative =
      (X - C b₂) * (X - C b₃) + (X - C b₁) * (X - C b₃) +
      (X - C b₁) * (X - C b₂) := by
  simp only [poleCubic, derivative_mul, derivative_X_sub_C, one_mul, mul_one]
  ring

/-- A weighted numerator is the normalized ordinary derivative if and only if
each weight is one third. Distinct pole coordinates make the weights recoverable. -/
theorem numerator_eq_third_derivative_iff {b₁ b₂ b₃ p₁ p₂ p₃ : ℝ}
    (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) (h₂₃ : b₂ ≠ b₃) :
    transformedNumerator b₁ b₂ b₃ p₁ p₂ p₃ =
        (poleCubic b₁ b₂ b₃).derivative * C (1 / 3 : ℝ) ↔
    p₁ = 1 / 3 ∧ p₂ = 1 / 3 ∧ p₃ = 1 / 3 := by
  rw [poleCubic_derivative]
  constructor
  · intro he
    have h₁ := congrArg (fun f : ℝ[X] => f.eval b₁) he
    have h₂ := congrArg (fun f : ℝ[X] => f.eval b₂) he
    have h₃ := congrArg (fun f : ℝ[X] => f.eval b₃) he
    simp [transformedNumerator] at h₁ h₂ h₃
    refine ⟨?_, ?_, ?_⟩
    · apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₁₃))
      linear_combination h₁
    · apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h₁₂.symm) (sub_ne_zero.mpr h₂₃))
      linear_combination h₂
    · apply mul_right_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h₁₃.symm) (sub_ne_zero.mpr h₂₃.symm))
      linear_combination h₃
  · rintro ⟨rfl, rfl, rfl⟩
    unfold transformedNumerator
    ring

/-- Agreement at the two distinct critical points already recovers all three
weights when the masses have total one. -/
theorem both_critical_zeros_iff {b₁ b₂ b₃ p₁ p₂ p₃ u v : ℝ}
    (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) (h₂₃ : b₂ ≠ b₃)
    (hn : p₁ + p₂ + p₃ = 1) (huv : u ≠ v)
    (hu : (poleCubic b₁ b₂ b₃).derivative.eval u = 0)
    (hv : (poleCubic b₁ b₂ b₃).derivative.eval v = 0) :
    ((transformedNumerator b₁ b₂ b₃ p₁ p₂ p₃).eval u = 0 ∧
     (transformedNumerator b₁ b₂ b₃ p₁ p₂ p₃).eval v = 0) ↔
    p₁ = 1 / 3 ∧ p₂ = 1 / 3 ∧ p₃ = 1 / 3 := by
  constructor
  · rintro ⟨hNu, hNv⟩
    let A := -p₁ * (b₂ + b₃) - p₂ * (b₁ + b₃) - p₃ * (b₁ + b₂) +
      (2 / 3 : ℝ) * (b₁ + b₂ + b₃)
    let B := p₁*b₂*b₃ + p₂*b₁*b₃ + p₃*b₁*b₂ - (b₂*b₃ + b₁*b₃ + b₁*b₂)/3
    have affine (z : ℝ) :
        (transformedNumerator b₁ b₂ b₃ p₁ p₂ p₃).eval z -
          ((poleCubic b₁ b₂ b₃).derivative * C (1 / 3 : ℝ)).eval z = A*z + B := by
      rw [poleCubic_derivative]
      simp [transformedNumerator, A, B]
      linear_combination z^2 * hn
    have h₁ := affine u
    have h₂ := affine v
    rw [eval_mul, hu, zero_mul, hNu, sub_self] at h₁
    rw [eval_mul, hv, zero_mul, hNv, sub_self] at h₂
    have hprod : A*(u-v) = 0 := by linear_combination -h₁ + h₂
    have hA := (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr huv)
    have hB : B = 0 := by simpa [hA] using h₁.symm
    apply (numerator_eq_third_derivative_iff h₁₂ h₁₃ h₂₃).mp
    apply Polynomial.funext
    intro z
    exact sub_eq_zero.mp (by simpa [hA, hB] using affine z)
  · intro hp
    rw [(numerator_eq_third_derivative_iff h₁₂ h₁₃ h₂₃).mpr hp]
    simp [hu, hv]

/-- On writing the point as x − 1/s the pole at λ moves to 1/(x−λ).
The formula is first proved with old and new denominators multiplied out. -/
theorem reciprocal_pole_term (x s τ pole : ℝ) (hs : s ≠ 0) (hpole : x - pole ≠ 0)
    (hp : s - 1 / (x - pole) ≠ 0) :
    τ / (x - 1 / s - pole) =
      s * (τ / (x - pole)) / (s - 1 / (x - pole)) := by
  have hd : (x - 1 / s - pole) * s = (s - 1 / (x-pole)) * (x-pole) := by
    field_simp [hs, hpole]; ring
  have hz : x - 1 / s - pole ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    exact mul_ne_zero hp hpole hd.symm
  apply (div_eq_div_iff hz hp).mpr
  apply mul_right_cancel₀ hpole
  calc
    _ = τ * ((s - 1 / (x-pole)) * (x-pole)) := by ring
    _ = τ * ((x - 1 / s - pole) * s) := by rw [hd]
    _ = _ := by
      rw [show s * (τ / (x - pole)) * (x - 1 / s - pole) * (x - pole) =
        s * (x - 1 / s - pole) * ((τ / (x - pole)) * (x - pole)) by ring,
        div_mul_cancel₀ _ hpole]
      ring

/-- The new residues are proportional to the contributions at the chosen point x. -/
theorem reciprocal_transfer_sum {ι : Type*} [Fintype ι]
    (x s : ℝ) (τ pole : ι → ℝ)
    (hs : s ≠ 0) (hpole : ∀ i, x - pole i ≠ 0)
    (hp : ∀ i, s - 1 / (x - pole i) ≠ 0)
    (hH : (∑ i, τ i / (x - pole i)) ≠ 0) :
    let H := ∑ i, τ i / (x - pole i)
    (∑ i, τ i / (x - 1 / s - pole i)) =
      s * H * ∑ i, (τ i / (x - pole i) / H) / (s - 1 / (x - pole i)) := by
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [reciprocal_pole_term _ _ _ _ hs (hpole i) (hp i)]
  generalize hh : (∑ j, τ j / (x - pole j)) = H at hH ⊢
  rw [show s * H * (τ i / (x - pole i) / H / (s - 1 / (x - pole i))) =
      (s * ((τ i / (x - pole i) / H) * H)) / (s - 1 / (x - pole i)) by ring,
      div_mul_cancel₀ _ hH]

/-- A zero of the transfer function is exactly a zero of the rational function
in reciprocal coordinates away from the chosen point and the poles. -/
theorem reciprocal_transfer_zero_iff {ι : Type*} [Fintype ι]
    (x s : ℝ) (τ pole : ι → ℝ)
    (hs : s ≠ 0) (hpole : ∀ i, x - pole i ≠ 0)
    (hp : ∀ i, s - 1 / (x - pole i) ≠ 0)
    (hH : (∑ i, τ i / (x - pole i)) ≠ 0) :
    let H := ∑ i, τ i / (x - pole i)
    (∑ i, τ i / (x - 1 / s - pole i)) = 0 ↔
      (∑ i, (τ i / (x - pole i) / H) / (s - 1 / (x - pole i))) = 0 := by
  dsimp only
  rw [reciprocal_transfer_sum x s τ pole hs hpole hp hH]
  simp [hs, hH]

/-- Clearing the three nonzero denominators preserves precisely the zero set. -/
theorem three_term_zero_iff_numerator (s b₁ b₂ b₃ p₁ p₂ p₃ : ℝ)
    (h₁ : s - b₁ ≠ 0) (h₂ : s - b₂ ≠ 0) (h₃ : s - b₃ ≠ 0) :
    p₁/(s-b₁) + p₂/(s-b₂) + p₃/(s-b₃) = 0 ↔
      (transformedNumerator b₁ b₂ b₃ p₁ p₂ p₃).eval s = 0 := by
  have he : (p₁/(s-b₁) + p₂/(s-b₂) + p₃/(s-b₃)) * ((s-b₁)*(s-b₂)*(s-b₃)) =
      (transformedNumerator b₁ b₂ b₃ p₁ p₂ p₃).eval s := by
    simp [transformedNumerator]
    calc
      _ = ((p₁/(s-b₁))*(s-b₁))*((s-b₂)*(s-b₃)) +
          ((p₂/(s-b₂))*(s-b₂))*((s-b₁)*(s-b₃)) +
          ((p₃/(s-b₃))*(s-b₃))*((s-b₁)*(s-b₂)) := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ h₁, div_mul_cancel₀ _ h₂, div_mul_cancel₀ _ h₃]
        ring
  rw [← he, mul_eq_zero]
  simp [h₁, h₂, h₃]

/-- The three-pole transfer function in its original variable vanishes exactly
at the inverse images of the transformed numerator's zeros. -/
theorem original_zero_iff_transformed_numerator (x s : ℝ) (τ pole : Fin 3 → ℝ)
    (hs : s ≠ 0) (hpole : ∀ i, x - pole i ≠ 0)
    (hp : ∀ i, s - 1 / (x - pole i) ≠ 0)
    (hH : (∑ i, τ i / (x - pole i)) ≠ 0) :
    let b := fun i => 1 / (x - pole i)
    let H := ∑ i, τ i / (x - pole i)
    let p := fun i => τ i / (x - pole i) / H
    (∑ i, τ i / (x - 1/s - pole i)) = 0 ↔
      (transformedNumerator (b 0) (b 1) (b 2) (p 0) (p 1) (p 2)).eval s = 0 := by
  dsimp only
  have he := reciprocal_transfer_zero_iff x s τ pole hs hpole hp hH
  dsimp only at he
  rw [he,
    Fin.sum_univ_three (fun i => _ / (s - 1 / (x - pole i)))]
  exact three_term_zero_iff_numerator _ _ _ _ _ _ _ (hp 0) (hp 1) (hp 2)

end WeightedRadius.Tripod

/-! Comparison of two real zeros in one gap between two finite groups of poles. -/
namespace WeightedRadius.Tripod
open scoped BigOperators

private lemma left_pole_comparison {L a v w p q M : ℝ}
    (hLa : L ≤ a) (hav : a < v) (hvw : v ≤ w)
    (hp : 0 ≤ p) (hM : 0 ≤ M) (hq : q ≤ M*p) :
    (w-L)*(q/(w-a)) ≤ M*(v-L)*(p/(v-a)) := by
  have hw : 0 < w-a := sub_pos.mpr (hav.trans_le hvw)
  have hv : 0 < v-a := sub_pos.mpr hav
  have hr : (w-L)/(w-a) ≤ (v-L)/(v-a) := by
    apply (div_le_div_iff₀ hw hv).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvw) (sub_nonneg.mpr hLa)]
  calc
    _ ≤ (w-L)*((M*p)/(w-a)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq hw.le)
        (sub_nonneg.mpr (hLa.trans (hav.le.trans hvw)))
    _ = (M*p)*((w-L)/(w-a)) := by ring
    _ ≤ (M*p)*((v-L)/(v-a)) := mul_le_mul_of_nonneg_left hr (mul_nonneg hM hp)
    _ = _ := by ring

private lemma right_pole_comparison {U b v w p q m : ℝ}
    (hbU : b ≤ U) (hwb : w < b) (hvw : v ≤ w)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hq : m*p ≤ q) :
    m*(U-v)*(p/(b-v)) ≤ (U-w)*(q/(b-w)) := by
  have hv : 0 < b-v := sub_pos.mpr (hvw.trans_lt hwb)
  have hw : 0 < b-w := sub_pos.mpr hwb
  have hr : (U-v)/(b-v) ≤ (U-w)/(b-w) := by
    apply (div_le_div_iff₀ hv hw).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hvw) (sub_nonneg.mpr hbU)]
  calc
    _ = (m*p)*((U-v)/(b-v)) := by ring
    _ ≤ (m*p)*((U-w)/(b-w)) := mul_le_mul_of_nonneg_left hr (mul_nonneg hm hp)
    _ = (U-w)*((m*p)/(b-w)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq hw.le)
      (sub_nonneg.mpr (hwb.le.trans hbU))

/-- Suppose that the two weighted Cauchy transforms vanish at v and w in the
same gap, with v ≤ w. The odds of their positions in the containing interval
[L,U] differ by at most M/m. The hypotheses below need the upper mass bound
only on the left poles and the lower bound only on the right poles. The last
two hypotheses write the zero equations as equalities of positive sums. -/
theorem interval_odds_bound {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {L U v w m M : ℝ} (a : ι → ℝ) (b : κ → ℝ)
    (p₁ q₁ : ι → ℝ) (p₂ q₂ : κ → ℝ)
    (hLv : L < v) (hvw : v ≤ w) (hwU : w < U)
    (ha : ∀ i, L ≤ a i ∧ a i < v) (hb : ∀ j, w < b j ∧ b j ≤ U)
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ j, 0 ≤ p₂ j)
    (hm : 0 < m) (hM : 0 ≤ M)
    (hq₁ : ∀ i, q₁ i ≤ M * p₁ i) (hq₂ : ∀ j, m * p₂ j ≤ q₂ j)
    (hv : ∑ i, p₁ i/(v-a i) = ∑ j, p₂ j/(b j-v))
    (hw : ∑ i, q₁ i/(w-a i) = ∑ j, q₂ j/(b j-w)) :
    ((w-L)*(U-v))/((v-L)*(U-w)) ≤ M/m := by
  let P := ∑ i, p₁ i/(v-a i)
  let Q := ∑ i, q₁ i/(w-a i)
  have hp : 0 < P := Finset.sum_pos (fun i _ ↦ div_pos (hp₁ i) (sub_pos.mpr (ha i).2))
    Finset.univ_nonempty
  have hleft : (w-L)*Q ≤ M*(v-L)*P := by
    dsimp [P,Q]
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦
      left_pole_comparison (ha i).1 (ha i).2 hvw (hp₁ i).le hM (hq₁ i))
  have hright : m*(U-v)*P ≤ (U-w)*Q := by
    dsimp [P,Q]
    rw [hv,hw,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ ↦
      right_pole_comparison (hb i).2 (hb i).1 hvw (hp₂ i) hm.le (hq₂ i))
  apply (div_le_div_iff₀ (mul_pos (sub_pos.mpr hLv) (sub_pos.mpr hwU)) hm).mpr
  apply le_of_mul_le_mul_right (a := P) _ hp
  calc
    _ = (w-L)*(m*(U-v)*P) := by ring
    _ ≤ (w-L)*((U-w)*Q) := mul_le_mul_of_nonneg_left hright
      (sub_nonneg.mpr (hLv.le.trans hvw))
    _ = (U-w)*((w-L)*Q) := by ring
    _ ≤ (U-w)*(M*(v-L)*P) := mul_le_mul_of_nonneg_left hleft (sub_nonneg.mpr hwU.le)
    _ = _ := by ring


/-- Converting a multiplicative bound on the interval odds into a sharp
additive displacement. The optimal arrangement is symmetric about the
midpoint of the interval. -/
theorem interval_displacement_of_odds {L U v w k : ℝ}
    (hLv : L < v) (hvw : v ≤ w) (hwU : w < U) (hk : 1 ≤ k)
    (h : (w-L)*(U-v)/((v-L)*(U-w)) ≤ k^2) :
    w-v ≤ (U-L)*(k-1)/(k+1) := by
  have hp := (div_le_iff₀ (mul_pos (sub_pos.mpr hLv) (sub_pos.mpr hwU))).mp h
  have hk' : 0 ≤ k^2-1 := by nlinarith only [hk,sq_nonneg (k-1)]
  have hfour : 4*(v-L)*(U-w) ≤ ((U-w)+(v-L))^2 := by
    nlinarith only [sq_nonneg ((U-w)-(v-L))]
  have hd : 4*(w-v)*(U-L) ≤ (k^2-1)*((U-w)+(v-L))^2 := calc
    _ ≤ (k^2-1)*(4*(v-L)*(U-w)) := by nlinarith only [hp]
    _ ≤ _ := mul_le_mul_of_nonneg_left hfour hk'
  have hroot : ((U-w)+(v-L))+2*(w-v) ≤ k*((U-w)+(v-L)) := by
    apply (sq_le_sq₀ (by linarith) (mul_nonneg (by linarith) (by linarith))).mp
    nlinarith only [hd]
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith only [hroot]

end WeightedRadius.Tripod

namespace WeightedRadius.Tripod
open Polynomial
open scoped Polynomial BigOperators

private theorem tripod_ratio_eq_iff_thirds (c : Fin 3 → ℝ) (hc : ∀ i, 0 < c i) :
    let H := ∑ i, c i
    tripodRatio (1/c 0) (1/c 1) (1/c 2) = 9/4 ↔
      c 0 / H = 1/3 ∧ c 1 / H = 1/3 ∧ c 2 / H = 1/3 := by
  dsimp only
  rw [tripodRatio_eq_nine_fourths_iff (one_div_pos.mpr (hc 0))
    (one_div_pos.mpr (hc 1)) (one_div_pos.mpr (hc 2))]
  simp only [one_div, inv_inj]
  rw [Fin.sum_univ_three]
  have hn : c 0 + c 1 + c 2 ≠ 0 := (add_pos (add_pos (hc 0) (hc 1)) (hc 2)).ne'
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂] at hn ⊢
    have h : c 2 / (c 2 + c 2 + c 2) = 1 / 3 :=
      (div_eq_iff hn).mpr (by ring)
    simp only [one_div] at h
    exact ⟨h, h, h⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨((div_eq_iff hn).mp h₀).trans ((div_eq_iff hn).mp h₁).symm,
      ((div_eq_iff hn).mp h₁).trans ((div_eq_iff hn).mp h₂).symm⟩

/-- Observing three real poles to their right, the scalar tripod ratio is 9/4
exactly when both distinct, regular reciprocal images of actual transfer zeros
are critical points of the transformed pole cubic. -/
theorem tripod_ratio_eq_iff_actual_zeros_critical (x u v : ℝ) (τ pole : Fin 3 → ℝ)
    (hτ : ∀ i, 0 < τ i) (hx : ∀ i, pole i < x) (hinj : Function.Injective pole)
    (huv : u ≠ v) (hu : u ≠ 0) (hv : v ≠ 0)
    (hup : ∀ i, u - 1 / (x - pole i) ≠ 0) (hvp : ∀ i, v - 1 / (x - pole i) ≠ 0)
    (hu₀ : (∑ i, τ i / (x - 1/u - pole i)) = 0)
    (hv₀ : (∑ i, τ i / (x - 1/v - pole i)) = 0) :
    let a := fun i => (x - pole i) / τ i
    let b := fun i => 1 / (x - pole i)
    tripodRatio (a 0) (a 1) (a 2) = 9/4 ↔
      (poleCubic (b 0) (b 1) (b 2)).derivative.eval u = 0 ∧
      (poleCubic (b 0) (b 1) (b 2)).derivative.eval v = 0 := by
  dsimp only
  let b := fun i => 1 / (x - pole i)
  let c := fun i => τ i / (x - pole i)
  let H := ∑ i, c i
  let p := fun i => c i / H
  have hc (i : Fin 3) : 0 < c i := div_pos (hτ i) (sub_pos.mpr (hx i))
  have hH : H ≠ 0 := (Finset.sum_pos (fun i _ => hc i) Finset.univ_nonempty).ne'
  have hn : p 0 + p 1 + p 2 = 1 := by
    change c 0 / H + c 1 / H + c 2 / H = 1
    rw [← add_div, ← add_div, ← Fin.sum_univ_three c]
    exact div_self hH
  have hb : Function.Injective b := by
    intro i j h
    change 1 / (x - pole i) = 1 / (x - pole j) at h
    simp only [one_div, inv_inj] at h
    exact hinj (by linarith only [h])
  have hb₁₂ : b 0 ≠ b 1 := hb.ne (by decide)
  have hb₁₃ : b 0 ≠ b 2 := hb.ne (by decide)
  have hb₂₃ : b 1 ≠ b 2 := hb.ne (by decide)
  have hpole (i : Fin 3) : x - pole i ≠ 0 := (sub_pos.mpr (hx i)).ne'
  have hN (s : ℝ) (hs : s ≠ 0) (hsp : ∀ i, s - 1 / (x - pole i) ≠ 0)
      (hz : (∑ i, τ i / (x - 1/s - pole i)) = 0) :
      (transformedNumerator (b 0) (b 1) (b 2) (p 0) (p 1) (p 2)).eval s = 0 :=
    (original_zero_iff_transformed_numerator x s τ pole hs hpole hsp hH).mp hz
  have hNu := hN u hu hup hu₀
  have hNv := hN v hv hvp hv₀
  have he := tripod_ratio_eq_iff_thirds c hc
  dsimp only at he
  change tripodRatio (1/c 0) (1/c 1) (1/c 2) = 9/4 ↔
    p 0 = 1/3 ∧ p 1 = 1/3 ∧ p 2 = 1/3 at he
  have ha (i : Fin 3) : (x - pole i) / τ i = 1 / c i := by simp [c]
  rw [ha 0, ha 1, ha 2, he]
  constructor
  · intro thirds
    have hpoly := (numerator_eq_third_derivative_iff hb₁₂ hb₁₃ hb₂₃).mpr thirds
    rw [hpoly, eval_mul, eval_C] at hNu hNv
    exact ⟨(mul_eq_zero.mp hNu).resolve_right (by norm_num),
      (mul_eq_zero.mp hNv).resolve_right (by norm_num)⟩
  · rintro ⟨hcritU, hcritV⟩
    exact (both_critical_zeros_iff hb₁₂ hb₁₃ hb₂₃ hn huv hcritU hcritV).mp ⟨hNu, hNv⟩

end WeightedRadius.Tripod

namespace WeightedRadius.Tripod
open scoped BigOperators

/-- A balanced three-arm comparison controls the physical displacement of
two zeros in the same gap. The left and right mass-ratio hypotheses allow
any common positive scale, since rescaling a Cauchy transform preserves its
zeros. The interval [L,U] contains all the poles. -/
theorem physical_displacement_bound {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {L U v w a b c K : ℝ} (s : ι → ℝ) (t : κ → ℝ)
    (p₁ q₁ : ι → ℝ) (p₂ q₂ : κ → ℝ)
    (hLv : L < v) (hvw : v ≤ w) (hwU : w < U)
    (hs : ∀ i, L ≤ s i ∧ s i < v) (ht : ∀ j, w < t j ∧ t j ≤ U)
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ j, 0 ≤ p₂ j)
    (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hK : 0 < K)
    (hq₁ : ∀ i, q₁ i ≤ (K/a) * p₁ i) (hq₂ : ∀ j, (K/c) * p₂ j ≤ q₂ j)
    (hv : ∑ i, p₁ i/(v-s i) = ∑ j, p₂ j/(t j-v))
    (hw : ∑ i, q₁ i/(w-s i) = ∑ j, q₂ j/(t j-w)) :
    (w-v)/(U-L) ≤ Real.sqrt
      ((Real.sqrt (armProduct a b c)-3)/(Real.sqrt (armProduct a b c)+1)) := by
  have hc : 0 < c := ha.trans_le hac
  have hratio := interval_odds_bound s t p₁ q₁ p₂ q₂ hLv hvw hwU hs ht hp₁ hp₂
    (div_pos hK hc) (div_nonneg hK.le ha.le) hq₁ hq₂ hv hw
  have hscale : (K/a)/(K/c) = c/a := by
    rw [div_div_div_comm, div_self hK.ne', one_div, inv_div]
  let k := Real.sqrt (c/a)
  have hk : 1 ≤ k := Real.one_le_sqrt.mpr ((one_le_div ha).mpr hac)
  have hk2 : k^2 = c/a := Real.sq_sqrt (div_nonneg hc.le ha.le)
  rw [hscale,← hk2] at hratio
  have hdis := interval_displacement_of_odds hLv hvw hwU hk hratio
  have hLU : 0 < U-L := by linarith
  calc
    _ ≤ (k-1)/(k+1) := by
      apply (div_le_iff₀ hLU).mpr
      calc
        _ ≤ (U-L)*(k-1)/(k+1) := hdis
        _ = (k-1)/(k+1)*(U-L) := by ring
    _ ≤ _ := Real.le_sqrt_of_sq_le (endpoint_contrast ha hb hc)

/-- If both mass ratios are bounded on every pole, the physical displacement
estimate holds in either direction. The normalization of the masses can
change by a common factor K. -/
theorem physical_displacement_abs_bound {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {L U v w a b c K : ℝ} (s : ι → ℝ) (t : κ → ℝ)
    (p₁ q₁ : ι → ℝ) (p₂ q₂ : κ → ℝ)
    (hL : L < min v w) (hU : max v w < U)
    (hs : ∀ i, L ≤ s i ∧ s i < min v w) (ht : ∀ j, max v w < t j ∧ t j ≤ U)
    (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ j, 0 < p₂ j)
    (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) (hK : 0 < K)
    (hq₁ : ∀ i, (K/c)*p₁ i ≤ q₁ i ∧ q₁ i ≤ (K/a)*p₁ i)
    (hq₂ : ∀ j, (K/c)*p₂ j ≤ q₂ j ∧ q₂ j ≤ (K/a)*p₂ j)
    (hv : ∑ i, p₁ i/(v-s i) = ∑ j, p₂ j/(t j-v))
    (hw : ∑ i, q₁ i/(w-s i) = ∑ j, q₂ j/(t j-w)) :
    |w-v|/(U-L) ≤ Real.sqrt
      ((Real.sqrt (armProduct a b c)-3)/(Real.sqrt (armProduct a b c)+1)) := by
  have hc : 0 < c := ha.trans_le hac
  rcases le_total v w with hvw | hwv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvw)]
    exact physical_displacement_bound s t p₁ q₁ p₂ q₂
      (hL.trans_le (min_le_left _ _)) hvw ((le_max_right _ _).trans_lt hU)
      (fun i ↦ ⟨(hs i).1, (hs i).2.trans_le (min_le_left _ _)⟩)
      (fun j ↦ ⟨(le_max_right _ _).trans_lt (ht j).1, (ht j).2⟩)
      hp₁ (fun j ↦ (hp₂ j).le) ha hb hac hK (fun i ↦ (hq₁ i).2) (fun j ↦ (hq₂ j).1) hv hw
  · rw [abs_of_nonpos (sub_nonpos.mpr hwv), neg_sub]
    let K' := a*c/K
    have hK' : 0 < K' := div_pos (mul_pos ha hc) hK
    have hleft : K'/c = a/K := by
      dsimp [K']; rw [div_right_comm]; simp [hc.ne']
    have hright : K'/a = c/K := by
      dsimp [K']; rw [div_right_comm]; simp [ha.ne']
    have hrev {p q : ℝ} (h : (K/c)*p ≤ q ∧ q ≤ (K/a)*p) :
        (K'/c)*q ≤ p ∧ p ≤ (K'/a)*q := by
      rw [hleft,hright]
      have h1 : (a/K)*(K/a)=1 := by field_simp
      have h2 : (c/K)*(K/c)=1 := by field_simp
      constructor
      · calc
          _ ≤ (a/K)*((K/a)*p) :=
            mul_le_mul_of_nonneg_left h.2 (div_pos ha hK).le
          _ = p := by rw [← mul_assoc,h1,one_mul]
      · calc
          p = (c/K)*((K/c)*p) := by rw [← mul_assoc,h2,one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left h.1 (div_pos hc hK).le
    exact physical_displacement_bound s t q₁ p₁ q₂ p₂
      (hL.trans_le (min_le_right _ _)) hwv ((le_max_left _ _).trans_lt hU)
      (fun i ↦ ⟨(hs i).1, (hs i).2.trans_le (min_le_right _ _)⟩)
      (fun j ↦ ⟨(le_max_left _ _).trans_lt (ht j).1, (ht j).2⟩)
      (fun i ↦ (mul_pos (div_pos hK hc) (hp₁ i)).trans_le (hq₁ i).1)
      (fun j ↦ (mul_pos (div_pos hK hc) (hp₂ j)).le.trans (hq₂ j).1)
      ha hb hac hK' (fun i ↦ (hrev (hq₁ i)).2) (fun j ↦ (hrev (hq₂ j)).1) hw hv

/-- A common error bound on two matched real zeros also controls the nearest
zero distance to any fixed marked point, even when the minimizing zero changes. -/
theorem nearest_two_displacement {a v₁ v₂ w₁ w₂ δ : ℝ}
    (h₁ : |w₁-v₁| ≤ δ) (h₂ : |w₂-v₂| ≤ δ) :
    |min (|w₁-a|) (|w₂-a|) - min (|v₁-a|) (|v₂-a|)| ≤ δ := by
  have pair {u v : ℝ} (h : |u-v| ≤ δ) :
      -δ ≤ |u-a|-|v-a| ∧ |u-a|-|v-a| ≤ δ := by
    apply abs_le.mp
    calc
      _ ≤ |(u-a)-(v-a)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |u-v| := by rw [show u-a-(v-a)=u-v by ring]
      _ ≤ δ := h
  obtain ⟨h1l,h1r⟩ := pair h₁
  obtain ⟨h2l,h2r⟩ := pair h₂
  apply abs_le.mpr
  constructor
  · have h : min |v₁-a| |v₂-a| ≤ min (|w₁-a|+δ) (|w₂-a|+δ) :=
      min_le_min (by linarith) (by linarith)
    rw [min_add_add_right] at h
    linarith
  · have h : min |w₁-a| |w₂-a| ≤ min (|v₁-a|+δ) (|v₂-a|+δ) :=
      min_le_min (by linarith) (by linarith)
    rw [min_add_add_right] at h
    linarith

end WeightedRadius.Tripod

namespace WeightedRadius.Tripod

/-- The larger zero for poles -1, 0, 1 and masses 1/2+e, 1/3, 1/6-e. -/
noncomputable def sharpRightZero (e : ℝ) : ℝ :=
  1/6 + e + Real.sqrt ((1/6 + e)^2 + 1/3)

/-- This is the larger physical zero, and moving mass from the right endpoint
to the left moves the zero by at least the amount transferred. -/
theorem sharpRightZero_witness {e : ℝ} (he : 0 ≤ e) :
    let h := fun z : ℝ => (1/2+e)*z*(z-1) + (1/3)*(z+1)*(z-1) + (1/6-e)*(z+1)*z
    h (sharpRightZero e) = 0 ∧
    (∀ z, h z = 0 → z ≤ sharpRightZero e) ∧
    e ≤ sharpRightZero e - sharpRightZero 0 := by
  dsimp only
  have hs := Real.sq_sqrt (by positivity : 0 ≤ (1/6 + e)^2 + 1/3)
  have hn := Real.sqrt_nonneg ((1/6 + e)^2 + 1/3)
  unfold sharpRightZero
  constructor
  · nlinarith only [hs]
  constructor
  · intro z hz
    by_contra! hl
    have hf : 0 < (z-(1/6+e)-Real.sqrt ((1/6+e)^2+1/3)) *
        (z-(1/6+e)+Real.sqrt ((1/6+e)^2+1/3)) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hz,hs,hf]
  · have hsq : (1/(6:ℝ)+0)^2 + 1/3 ≤ (1/6+e)^2 + 1/3 := by
      nlinarith only [sq_nonneg e,he]
    linarith only [Real.sqrt_le_sqrt hsq]

/-- For the same fixed poles observed at 2, the three physical arms have a
tripod deficit at most 7e² throughout the explicit positive mass interval. -/
theorem sharpRightZero_deficit {e : ℝ} (he : 0 ≤ e) (hsmall : e ≤ 1/12) :
    9/4 - tripodRatio (3/(1/2+e)) 6 (1/(1/6-e)) ≤ 7*e^2 := by
  have hp : 0 < 1/2+e := by linarith
  have hq : 0 < 1/6-e := by linarith
  let a : ℝ := 3/(1/2+e)
  let c : ℝ := 1/(1/6-e)
  have ha : 0 < a := div_pos (by norm_num) hp
  have hc : 0 < c := one_div_pos.mpr hq
  have hrec : reciprocalSum a 6 c = (1/2+e)/3+1/6+(1/6-e) := by
    dsimp [reciprocalSum,a,c]
    rw [one_div_div,one_div_div]
    ring
  have hprod : (armProduct a 6 c-9) * ((1/2+e)*(1/6-e)) =
      (2/3)*e^2*(6*e+13) := by
    unfold armProduct
    rw [hrec]
    dsimp [a,c]
    have cancel (p q : ℝ) (hp' : p ≠ 0) (hq' : q ≠ 0) :
        (3/p+6+1/q)*(p*q) = 3*q+6*p*q+p := by
      have h₁ : 3/p*(p*q) = 3*q := by rw [← mul_assoc, div_mul_cancel₀ _ hp']
      have h₂ : 1/q*(p*q) = p := by
        rw [mul_comm p q, ← mul_assoc, div_mul_cancel₀ _ hq', one_mul]
      rw [add_mul, add_mul, h₁, h₂, mul_assoc]
    rw [sub_mul, mul_right_comm, cancel _ _ hp.ne' hq.ne']
    ring
  have hA := nine_le_armProduct ha (by norm_num : (0:ℝ)<6) hc
  have hl : (1/24:ℝ) ≤ (1/2+e)*(1/6-e) :=
    (by convert mul_le_mul (show (1/2:ℝ) ≤ 1/2+e by linarith)
         (show (1/12:ℝ) ≤ 1/6-e by linarith) (by norm_num) hp.le using 1; norm_num)
  have hB := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hA)
  have hC := mul_le_mul_of_nonneg_left (show 6*e+13 ≤ 14 by linarith) (sq_nonneg e)
  have hD := mul_le_mul_of_nonneg_left (show (8:ℝ) ≤ armProduct a 6 c-1 by linarith)
    (sq_nonneg e)
  change 9/4 - tripodRatio a 6 c ≤ _
  rw [tripodRatio_deficit ha (by norm_num) hc]
  apply (div_le_iff₀ (by linarith : 0 < 4*(armProduct a 6 c-1))).mpr
  nlinarith only [hprod,hB,hC,hD]
end WeightedRadius.Tripod

/-! ## Axioms of the public theorems -/

#print axioms WeightedRadius.Tripod.armProduct_sub_nine
#print axioms WeightedRadius.Tripod.nine_le_armProduct
#print axioms WeightedRadius.Tripod.armProduct_eq_nine_iff
#print axioms WeightedRadius.Tripod.tripodRatio_deficit
#print axioms WeightedRadius.Tripod.tripodRatio_le_nine_fourths
#print axioms WeightedRadius.Tripod.tripodRatio_eq_nine_fourths_iff
#print axioms WeightedRadius.Tripod.pearson_deficit
#print axioms WeightedRadius.Tripod.endpoint_contrast_sqrt_arms
#print axioms WeightedRadius.Tripod.endpoint_contrast
#print axioms WeightedRadius.Tripod.numerator_eq_third_derivative_iff
#print axioms WeightedRadius.Tripod.both_critical_zeros_iff
#print axioms WeightedRadius.Tripod.reciprocal_pole_term
#print axioms WeightedRadius.Tripod.reciprocal_transfer_sum
#print axioms WeightedRadius.Tripod.reciprocal_transfer_zero_iff
#print axioms WeightedRadius.Tripod.three_term_zero_iff_numerator
#print axioms WeightedRadius.Tripod.original_zero_iff_transformed_numerator
#print axioms WeightedRadius.Tripod.interval_odds_bound
#print axioms WeightedRadius.Tripod.interval_displacement_of_odds
#print axioms WeightedRadius.Tripod.tripod_ratio_eq_iff_actual_zeros_critical
#print axioms WeightedRadius.Tripod.physical_displacement_bound
#print axioms WeightedRadius.Tripod.physical_displacement_abs_bound
#print axioms WeightedRadius.Tripod.nearest_two_displacement
#print axioms WeightedRadius.Tripod.sharpRightZero_witness
#print axioms WeightedRadius.Tripod.sharpRightZero_deficit

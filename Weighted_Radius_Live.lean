import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# How far can the nearest zero of a weighted derivative be?
Latchezar P. Tomov, New Bulgarian University

Single-file edition of the Lean formalization. All project proofs are included below.
Lean Web Editor (Lean and mathlib v4.24.0): https://live.lean-lang.org/#project=mathlib-v4.24.0
Paste this file into that editor. The original modular project uses mathlib v4.19.0.

Start with `WeightedRadius.envelope_interior` for the sharp radius,
`WeightedRadius.interior_classification_iff` for the equality case, or
`WeightedRadius.seven_poles_beyond_one` for the seven-pole example.
The last section prints the axioms of all 110 public theorems.
-/

/-! ## Extremizer -/

section

noncomputable section
open Polynomial
open scoped ComplexConjugate
namespace WeightedRadius

/-- The monic denominator of the extremal positive Cauchy transform. -/
def polePoly (m : ℕ) (c : ℝ) : ℂ[X] :=
  X * (X - C (c : ℂ)) ^ m - (1 - C (c : ℂ) * X) ^ m

/-- The positive residue at an extremal pole, in terms of its chord to c. -/
def clarkMass (m : ℕ) (c : ℝ) (z : ℂ) : ℝ :=
  ‖z - (c : ℂ)‖ ^ 2 / (‖z - (c : ℂ)‖ ^ 2 + m * (1 - c^2))

private theorem first_degree (m : ℕ) (c : ℝ) :
    (X * (X - C (c : ℂ)) ^ m).natDegree = m + 1 := by
  rw [natDegree_X_mul (((monic_X_sub_C _).pow _).ne_zero), natDegree_pow, natDegree_X_sub_C]
  simp

private theorem second_degree (m : ℕ) (c : ℝ) :
    ((1 - C (c : ℂ) * X) ^ m).natDegree ≤ m := by
  have h : (1 - C (c : ℂ) * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · simpa using natDegree_C_mul_X_pow_le (R := ℂ) (c : ℂ) 1
  rw [natDegree_pow]
  simpa using Nat.mul_le_mul_left m h

theorem polePoly_natDegree (m : ℕ) (c : ℝ) : (polePoly m c).natDegree = m+1 := by
  rw [polePoly, natDegree_sub_eq_left_of_natDegree_lt, first_degree]
  rw [first_degree]
  exact Nat.lt_succ_of_le (second_degree m c)

theorem polePoly_monic (m : ℕ) (c : ℝ) : (polePoly m c).Monic := by
  apply (monic_X.mul ((monic_X_sub_C _).pow m)).sub_of_left
  apply degree_lt_degree
  rw [first_degree]
  exact Nat.lt_succ_of_le (second_degree m c)

@[simp] theorem eval_polePoly (m : ℕ) (c : ℝ) (z : ℂ) :
    (polePoly m c).eval z = z * (z - c)^m - (1 - c*z)^m := by
  simp [polePoly]

theorem polePoly_one (m : ℕ) (c : ℝ) : (polePoly m c).IsRoot 1 := by
  simp [IsRoot]

private theorem disk_gap (c : ℝ) (z : ℂ) :
    ‖1 - (c:ℂ)*z‖ ^ 2 - ‖z-(c:ℂ)‖ ^ 2 = (1-c^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im]
  ring

theorem polePoly_unit {m : ℕ} {c : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1)
    {z : ℂ} (hz : (polePoly m c).IsRoot z) : ‖z‖=1 := by
  have hpos : 0 < 1-c^2 := by nlinarith [mul_pos (by linarith : 0 < 1 + c) (by linarith : 0 < 1 - c)]
  have eq := congrArg norm (sub_eq_zero.mp (show z*(z-c)^m-(1-c*z)^m=0 by simpa [IsRoot] using hz))
  simp only [Complex.norm_mul, Complex.norm_pow] at eq
  have nd := disk_gap c z
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · have hsq : 0 < 1-‖z‖^2 := by nlinarith [sq_nonneg ‖z‖, mul_pos (by linarith : 0 < 1-‖z‖) (by positivity : 0<1+‖z‖)]
    have gap : ‖z-(c:ℂ)‖ < ‖1-(c:ℂ)*z‖ := by nlinarith [mul_pos hpos hsq,norm_nonneg (1-(c:ℂ)*z),norm_nonneg (z-(c:ℂ))]
    have pw := pow_le_pow_left₀ (norm_nonneg _) gap.le m
    have large : 0 < ‖1-(c:ℂ)*z‖ ^ m := pow_pos (lt_of_le_of_lt (norm_nonneg _) gap) _
    have small := mul_lt_mul_of_pos_right h large
    have := mul_le_mul_of_nonneg_left pw (norm_nonneg z)
    linarith
  · exact h
  · have hsq : 1-‖z‖^2 < 0 := by nlinarith [mul_pos (by linarith : 0 < ‖z‖-1) (by positivity : 0<1+‖z‖)]
    have gap : ‖1-(c:ℂ)*z‖ < ‖z-(c:ℂ)‖ := by nlinarith [mul_neg_of_pos_of_neg hpos hsq,norm_nonneg (1-(c:ℂ)*z),norm_nonneg (z-(c:ℂ))]
    have pw := pow_le_pow_left₀ (norm_nonneg _) gap.le m
    have large : 0 < ‖z-(c:ℂ)‖ ^ m := pow_pos (lt_of_le_of_lt (norm_nonneg _) gap) _
    have := mul_lt_mul_of_pos_right h large
    linarith

private theorem scalar_gap {c : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1) : 0 < 1 - c^2 := by
  nlinarith [mul_pos (by linarith : 0 < 1 + c) (by linarith : 0 < 1 - c)]

private theorem unit_chord_ne {c : ℝ} (hc₁ : -1 < c) (hc₂ : c < 1)
    {z : ℂ} (hu : ‖z‖ = 1) : z - (c:ℂ) ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h, Complex.norm_real, Real.norm_eq_abs] at hu
  exact (abs_lt.mpr ⟨hc₁,hc₂⟩).ne hu

private theorem unit_chord_product {z : ℂ} (hu : ‖z‖ = 1) (c : ℝ) :
    (z - c) * (1 - c*z) = z * ((‖z-(c:ℂ)‖^2 : ℝ) : ℂ) := by
  have hz : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have h : (1-(c:ℂ)*z) = z * conj (z - c) := by
    rw [map_sub, Complex.conj_ofReal, mul_sub, hz, mul_comm z]
  rw [h, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

private theorem derivative_scaled (m : ℕ) (c : ℝ) (z : ℂ) (hz : (polePoly m c).IsRoot z) :
    (polePoly m c).derivative.eval z * ((z-c)*(1-c*z)) =
      (z-c)^m * ((z-c)*(1-c*z) + (m : ℂ)*z*(1-(c:ℂ)^2)) := by
  cases m with
  | zero => simp [polePoly]
  | succ k =>
    have hr : (1-c*z)^(k+1) = z*(z-c)^(k+1) := by
      exact (sub_eq_zero.mp (show z*(z-c)^(k+1) - (1-c*z)^(k+1)=0 by simpa [IsRoot] using hz)).symm
    have hd : (polePoly (k+1) c).derivative.eval z =
        (z-c)^(k+1) + z*((k:ℂ)+1)*(z-c)^k + (c:ℂ)*((k:ℂ)+1)*(1-c*z)^k := by
      simp [polePoly, derivative_mul, derivative_pow_succ]
      ring
    rw [hd, Nat.cast_succ]
    calc
      _ = (z-c)^(k+1)*((z-c)*(1-c*z)) +
          ((k:ℂ)+1)*(z*(z-c)^(k+1)*(1-c*z) + (c:ℂ)*(1-c*z)^(k+1)*(z-c)) := by rw [pow_succ, pow_succ (1-c*z)]; ring
      _ = _ := by rw [hr]; ring

theorem clarkMass_pos (m : ℕ) {c : ℝ} (hc₁ : -1<c) (hc₂ : c<1)
    {z : ℂ} (hz : (polePoly m c).IsRoot z) : 0 < clarkMass m c z := by
  have h := norm_pos_iff.mpr (unit_chord_ne hc₁ hc₂ (polePoly_unit hc₁ hc₂ hz))
  have h' := scalar_gap hc₁ hc₂
  unfold clarkMass
  positivity

theorem polePoly_residue (m : ℕ) {c : ℝ} (hc₁ : -1<c) (hc₂ : c<1)
    {z : ℂ} (hz : (polePoly m c).IsRoot z) :
    (z-(c:ℂ))^m = (clarkMass m c z : ℂ) * (polePoly m c).derivative.eval z := by
  have hu := polePoly_unit hc₁ hc₂ hz
  have hn : z ≠ 0 := by intro hz0; simp [hz0] at hu
  have hpos := norm_pos_iff.mpr (unit_chord_ne hc₁ hc₂ hu)
  have hpos' := scalar_gap hc₁ hc₂
  have hden : 0 < ‖z-(c:ℂ)‖^2 + (m:ℝ)*(1-c^2) := by positivity
  have h := derivative_scaled m c z hz
  rw [unit_chord_product hu c] at h
  let s : ℂ := ((‖z-(c:ℂ)‖^2 : ℝ) : ℂ)
  have hid : (polePoly m c).derivative.eval z * s =
        (z-(c:ℂ))^m * (s + (m:ℂ)*(1-(c:ℂ)^2)) := by
    apply mul_left_cancel₀ hn
    change (polePoly m c).derivative.eval z * (z*s) = _ at h
    linear_combination h
  have hdn : s + (m:ℂ)*(1-(c:ℂ)^2) ≠ 0 := by
    have hco : ((‖z-(c:ℂ)‖^2 + (m:ℝ)*(1-c^2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden.ne'
    simpa [s] using hco
  unfold clarkMass
  push_cast
  rw [show ((‖z-(c:ℂ)‖ : ℝ) : ℂ)^2 = s by simp [s]]
  change _ = s / (s + (m:ℂ)*(1-(c:ℂ)^2)) * _
  field_simp [hdn]
  linear_combination -hid

theorem polePoly_simple (m : ℕ) {c : ℝ} (hc₁ : -1<c) (hc₂ : c<1)
    {z : ℂ} (hz : (polePoly m c).IsRoot z) : (polePoly m c).derivative.eval z ≠ 0 := by
  intro hd
  have hr := polePoly_residue m hc₁ hc₂ hz
  rw [hd, mul_zero] at hr
  exact pow_ne_zero _ (unit_chord_ne hc₁ hc₂ (polePoly_unit hc₁ hc₂ hz)) hr

theorem polePoly_nodup (m : ℕ) {c : ℝ} (hc₁ : -1<c) (hc₂ : c<1) :
    (polePoly m c).roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  rw [count_roots]
  by_contra! h
  obtain ⟨hz,hd⟩ := (one_lt_rootMultiplicity_iff_isRoot (polePoly_monic m c).ne_zero).mp h
  exact polePoly_simple m hc₁ hc₂ hz hd

theorem clarkMass_one (m : ℕ) {c : ℝ} (hc₁ : -1<c) (hc₂ : c<1) :
    clarkMass m c 1 = (1-c)/((1-c)+(m:ℝ)*(1+c)) := by
  have hnorm : ‖(1:ℂ)-(c:ℂ)‖=1-c := by
    rw [show (1:ℂ)-(c:ℂ)=((1-c:ℝ):ℂ) by simp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [clarkMass, hnorm]
  have hm₁ : 0 < 1-c := by linarith
  have hm₂ : 0 < 1+c := by linarith
  have hden : 0 < (1-c)+(m:ℝ)*(1+c) := by positivity
  have hcpos := scalar_gap hc₁ hc₂
  have hleft : 0 < (1-c)^2+(m:ℝ)*(1-c^2) := by positivity
  field_simp
  ring
end WeightedRadius

end
end

/-! ## Core -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section

namespace WeightedRadius

/-- The monic (for normalized weights) numerator of the discrete Cauchy transform. -/
def numerator {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ) : ℂ[X] :=
  C (t : ℂ) * ∏ i, (X - C (z i)) +
    (X - C a) * ∑ i, C (u i : ℂ) * ∏ j ∈ Finset.univ.erase i, (X - C (z j))

/-- Optimal distance at a marked boundary node. -/
def radius (m : ℕ) (t : ℝ) : ℝ := 2 * (m : ℝ) * t / (1 + ((m : ℝ) - 1) * t)



/-- A product missing the i-th unmarked point and containing the marked point. -/
def basis {m : ℕ} (a : ℂ) (z : Fin m → ℂ) (i : Fin m) : ℂ[X] :=
  (X - C a) * ∏ j ∈ Finset.univ.erase i, (X - C (z j))

theorem numerator_eq_sum {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ) :
    numerator a t z u = C (t : ℂ) * ∏ i, (X - C (z i)) +
      ∑ i, C (u i : ℂ) * basis a z i := by
  simp only [numerator, basis, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem monic_basis {m : ℕ} (a : ℂ) (z : Fin m → ℂ) (i : Fin m) :
    (basis a z i).Monic :=
  (monic_X_sub_C a).mul (monic_prod_X_sub_C z _)

theorem natDegree_basis {m : ℕ} (a : ℂ) (z : Fin m → ℂ) (i : Fin m) :
    (basis a z i).natDegree = m := by
  have hm := i.isLt
  rw [basis, (monic_X_sub_C a).natDegree_mul (monic_prod_X_sub_C z _)]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  omega

theorem natDegree_numerator_le {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ) :
    (numerator a t z u).natDegree ≤ m := by
  rw [numerator_eq_sum]
  apply (natDegree_add_le _ _).trans
  apply max_le
  · exact (natDegree_C_mul_le _ _).trans (by simp)
  · exact natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      (natDegree_C_mul_le _ _).trans (natDegree_basis a z i).le)

theorem coeff_numerator {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ) :
    (numerator a t z u).coeff m = (t : ℂ) + ∑ i, (u i : ℂ) := by
  rw [numerator_eq_sum, coeff_add, coeff_C_mul, finset_sum_coeff]
  have hc := (monic_prod_X_sub_C z Finset.univ).coeff_natDegree
  simp only [natDegree_finset_prod_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin] at hc
  rw [hc, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hi := (monic_basis a z i).coeff_natDegree
  rw [natDegree_basis] at hi
  rw [coeff_C_mul, hi, mul_one]

theorem coeff_numerator_normalized {m : ℕ} (a : ℂ) (t : ℝ)
    (z : Fin m → ℂ) (u : Fin m → ℝ) (hn : t + ∑ i, u i = 1) :
    (numerator a t z u).coeff m = 1 := by
  rw [coeff_numerator]
  exact_mod_cast hn

theorem monic_numerator {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (hn : t + ∑ i, u i = 1) : (numerator a t z u).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one m (natDegree_numerator_le a t z u)
    (coeff_numerator_normalized a t z u hn)

theorem natDegree_numerator {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (hn : t + ∑ i, u i = 1) : (numerator a t z u).natDegree = m :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_numerator_le a t z u)
    (by rw [coeff_numerator_normalized a t z u hn]; exact one_ne_zero)

end WeightedRadius

end
end

/-! ## Trace -/

section

open Polynomial
open scoped BigOperators Polynomial

namespace WeightedRadius
noncomputable section

/-- The logarithmic derivative of a product of monic linear factors,
at a point where every factor is nonzero. -/
theorem eval_derivative_linearFactors (s : Multiset ℂ) (a : ℂ)
    (ha : ∀ z ∈ s, a ≠ z) :
    let P := (s.map (fun z => X - C z)).prod
    P.derivative.eval a = P.eval a * (s.map (fun z => (a-z)⁻¹)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have hb : a-b ≠ 0 := sub_ne_zero.mpr (ha b (by simp))
    have hs := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz))
    dsimp at hs ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
      derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
      eval_X, eval_C, hs]
    rw [mul_add]
    congr 1
    · rw [mul_right_comm, mul_inv_cancel₀ hb, one_mul]
    · ring

theorem inverse_re_half (z : ℂ) (hz : ‖z‖ ≤ 1) (h₁ : z ≠ 1) :
    1 / 2 ≤ ((1-z)⁻¹).re := by
  have hsq : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  have hn := Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm h₁))
  rw [Complex.inv_re, le_div_iff₀ hn]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, zero_sub] at *
  nlinarith

theorem re_sum_reciprocals (s : Multiset ℂ) (a : ℂ) :
    ((s.map (fun z => (a-z)⁻¹)).sum).re =
      (s.map (fun z => ((a-z)⁻¹).re)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [ih]

private theorem sum_mapped_le (s : Multiset ℂ) (f : ℂ → ℝ) (v : ℝ)
    (hf : ∀ z ∈ s, f z ≤ v) :
    (s.map f).sum ≤ s.card * v := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have hb := hf b (by simp)
    have hs := ih (fun z hz => hf z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    linarith

theorem sum_mapped_lt (s : Multiset ℂ) (f : ℂ → ℝ) (v : ℝ)
    (hne : s ≠ 0) (hf : ∀ z ∈ s, f z < v) :
    (s.map f).sum < s.card * v := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons b s _ =>
    have hb := hf b (by simp)
    have hs := sum_mapped_le s f v (fun z hz => (hf z (Multiset.mem_cons_of_mem hz)).le)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one]
    linarith

end
end WeightedRadius

end

/-! ## InteriorPhase -/

section

noncomputable section
open Complex Set
open scoped ComplexConjugate
namespace WeightedRadius

/-- Parametrization of the unit circle used to lift the argument continuously. -/
def phasePoint (s : ℝ) : ℂ := Complex.exp ((s:ℂ) * I)

@[simp] lemma phasePoint_zero : phasePoint 0 = 1 := by simp [phasePoint]
@[simp] lemma phasePoint_norm (s : ℝ) : ‖phasePoint s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma phasePoint_two_pi : phasePoint (2 * Real.pi) = 1 := by
  simp [phasePoint]
private lemma p_add (a b : ℝ) : phasePoint (a+b) = phasePoint a * phasePoint b := by
  simp only [phasePoint, Complex.ofReal_add, add_mul, Complex.exp_add]
private lemma p_sub (a b : ℝ) : phasePoint (a-b) = phasePoint a / phasePoint b := by
  simp only [phasePoint, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
private lemma p_nat (m : ℕ) (s : ℝ) : phasePoint ((m:ℝ)*s) = phasePoint s ^m := by
  simpa [phasePoint, mul_assoc] using Complex.exp_nat_mul ((s:ℂ)*I) m
private lemma p_conj (s : ℝ) : conj (phasePoint s) = phasePoint (-s) := by
  simp [phasePoint, ← Complex.exp_conj]
private lemma p_nonzero (s : ℝ) : phasePoint s ≠ 0 := Complex.exp_ne_zero _

private lemma p_inj {a b : ℝ} (ha : a ∈ Ioo 0 (2*Real.pi)) (hb : b ∈ Ioo 0 (2*Real.pi))
    (he : phasePoint a = phasePoint b) : a=b := by
  have h : phasePoint (a-Real.pi) = phasePoint (b-Real.pi) := by rw [p_sub, p_sub, he]
  have hx : (Real.pi : ℝ) > 0 := Real.pi_pos
  have hd := (Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := ((a-Real.pi:ℝ):ℂ)*I)
    (y := ((b-Real.pi:ℝ):ℂ)*I) (by simp; linarith [ha.1]) (by simp; linarith [ha.2])
    (by simp; linarith [hb.1]) (by simp; linarith [hb.2])) h
  have im := congrArg Complex.im hd
  simpa using im

private lemma p_level (j : ℕ) : phasePoint (((2:ℝ)*j+1)*Real.pi) = -1 := by
  have he : (2*(j:ℝ)+1)*Real.pi = (j:ℝ)*(2*Real.pi)+Real.pi := by ring
  rw [he, p_add, p_nat, phasePoint_two_pi, one_pow, one_mul]
  exact Complex.exp_pi_mul_I

private lemma p_cont : Continuous phasePoint := by unfold phasePoint; fun_prop

private lemma chord_re_pos {c : ℝ} (hc : |c| < 1) (s : ℝ) :
    0 < (1-(c:ℂ)*phasePoint s).re := by
  have hn : ‖(c:ℂ)*phasePoint s‖ < 1 := by simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hc
  have h := (Complex.re_le_norm ((c:ℂ)*phasePoint s)).trans_lt hn
  simpa using sub_pos.mpr h

/-- Continuous lift of the circle automorphism (z−c)/(1−cz). -/
def interiorBlaschkeAngle (c s : ℝ) : ℝ := s - 2*(1-(c:ℂ)*phasePoint s).arg

private lemma angle_cont {c : ℝ} (hc : |c|<1) : Continuous (interiorBlaschkeAngle c) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hg : ContinuousAt (fun v : ℝ => 1-(c:ℂ)*phasePoint v) s :=
    continuousAt_const.sub (continuousAt_const.mul p_cont.continuousAt)
  have hangle : ContinuousAt (fun v => (1-(c:ℂ)*phasePoint v).arg) s :=
    ContinuousAt.comp (f := fun v : ℝ => 1-(c:ℂ)*phasePoint v) (Complex.continuousAt_arg (Or.inl (chord_re_pos hc s))) hg
  exact continuousAt_id.sub (continuousAt_const.mul hangle)

private lemma angle_ends {c : ℝ} (hc : |c|<1) :
    interiorBlaschkeAngle c 0=0 ∧ interiorBlaschkeAngle c (2*Real.pi)=2*Real.pi := by
  have h : (1-(c:ℂ)).arg=0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.arg_ofReal_of_nonneg (by linarith [(abs_lt.mp hc).2])
  simp [interiorBlaschkeAngle,h]

private lemma angle_point (c s : ℝ) :
    phasePoint (interiorBlaschkeAngle c s) * (1-(c:ℂ)*phasePoint s) = phasePoint s - c := by
  let d := 1-(c:ℂ)*phasePoint s
  have hd : (‖d‖:ℂ) * phasePoint d.arg = d := Complex.norm_mul_exp_arg_mul_I _
  have hd' := congrArg (fun z : ℂ => conj z) hd
  simp only [map_mul, Complex.conj_ofReal,p_conj] at hd'
  have hz : phasePoint s * conj (phasePoint s) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phasePoint_norm]; norm_num
  have hh : phasePoint s * conj d = phasePoint s - c := by
    dsimp only [d]; rw [map_sub, map_mul, map_one, Complex.conj_ofReal]
    linear_combination -(c:ℂ) * hz
  change phasePoint (s-2*d.arg) * d = _
  rw [← hh, ← hd', show s-2*d.arg = s + (-d.arg) - d.arg by ring, p_sub, p_add]
  conv_lhs => rhs; rw [← hd, mul_comm]
  rw [← mul_assoc, div_mul_cancel₀ _ (p_nonzero _)]
  ac_rfl

/-- Lift of z B_b(z)^m/B_r(z) on the circle. -/
def interiorPhaseAngle (m : ℕ) (r b s : ℝ) : ℝ :=
  s + (m:ℝ)*interiorBlaschkeAngle b s - interiorBlaschkeAngle r s

private lemma point_eq_level {m : ℕ} {r b s : ℝ} (h : phasePoint (interiorPhaseAngle m r b s) = -1) :
    phasePoint s*(1-(r:ℂ)*phasePoint s)*(phasePoint s-b)^m +
       (phasePoint s-r)*(1-(b:ℂ)*phasePoint s)^m=0 := by
  let z := phasePoint s
  let R := phasePoint (interiorBlaschkeAngle r s)
  let B := phasePoint (interiorBlaschkeAngle b s)
  have hr : R*(1-(r:ℂ)*z) = z-r := angle_point r s
  have hb : B*(1-(b:ℂ)*z) = z-b := angle_point b s
  have he : z*B^m/R = -1 := by simpa only [interiorPhaseAngle,p_sub,p_add,p_nat] using h
  have hx := (div_eq_iff (p_nonzero _)).mp he
  change z*(1-(r:ℂ)*z)*(z-b)^m + (z-r)*(1-(b:ℂ)*z)^m=0
  rw [← hr, ← hb, mul_pow]
  linear_combination ((1-(r:ℂ)*z) * (1-(b:ℂ)*z)^m) * hx

/-- A continuous lift with winding m crosses every odd multiple of π between its endpoints. -/
theorem first_phase_crossings {m : ℕ} (f : ℝ → ℝ) (hf : Continuous f) (h0 : f 0=0)
    (h1 : f (2*Real.pi)=(m:ℝ)*(2*Real.pi)) :
    ∃ s : Fin m → ℝ, (∀ j, s j ∈ Ioo 0 (2*Real.pi)) ∧
      (∀ j, f (s j)=(2*(j.val:ℝ)+1)*Real.pi) ∧
      (∀ j v, 0 ≤ v → v < s j → f v < f (s j)) := by
  classical
  have ex (j : Fin m) : ∃ s ∈ Ioo 0 (2*Real.pi), f s=(2*(j.val:ℝ)+1)*Real.pi ∧
      ∀ v, 0 ≤ v → v<s → f v<f s := by
    let k := (2*(j.val:ℝ)+1)*Real.pi
    have kp : 0 < k := by dsimp [k]; positivity
    have hj : (j.val:ℝ)+1 ≤ m := by exact_mod_cast j.isLt
    have ke : k < (m:ℝ)*(2*Real.pi) := by dsimp [k]; nlinarith [mul_nonneg (sub_nonneg.mpr hj) Real.pi_pos.le,Real.pi_pos]
    let S := Icc 0 (2*Real.pi) ∩ f ⁻¹' ({k}: Set ℝ)
    have e0 : (0:ℝ) ≤ 2*Real.pi := by positivity
    have hx : k ∈ Icc (f 0) (f (2*Real.pi)) := by rw [h0,h1]; exact ⟨kp.le,ke.le⟩
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc e0 hf.continuousOn hx
    have cs : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
    obtain ⟨s,hs⟩ := cs.exists_isLeast ⟨v,hv,he⟩
    have hsi := hs.1.1
    have heq : f s = k := hs.1.2
    refine ⟨s,⟨lt_of_le_of_ne hsi.1 ?_,lt_of_le_of_ne hsi.2 ?_⟩,heq,?_⟩
    · intro eq; rw [← eq,h0] at heq; linarith
    · intro eq; rw [eq,h1] at heq; linarith
    intro w hw hw'
    by_contra! hn
    have hwk : k ∈ Icc (f 0) (f w) := by rw [h0]; exact ⟨kp.le,heq ▸ hn⟩
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hw hf.continuousOn hwk
    have mem : v ∈ S := ⟨⟨hv.1,hv.2.trans (hw'.le.trans hsi.2)⟩,he⟩
    exact (not_le_of_gt (hv.2.trans_lt hw')) (hs.2 mem)
  choose s hs he hf' using ex
  exact ⟨s,hs,he,hf'⟩

/-- The level polynomial has m distinct roots on the unit circle. The real parameters
are first-arrival times of the argument at the corresponding odd multiples of π. -/
theorem interior_phase_nodes {m : ℕ} {r b : ℝ} (hr : |r| < 1) (hb : |b| < 1) :
    ∃ s : Fin m → ℝ, (∀ j, s j ∈ Ioo 0 (2*Real.pi)) ∧
      Function.Injective (fun j => phasePoint (s j)) ∧
      (∀ j, phasePoint (s j)*(1-(r:ℂ)*phasePoint (s j))*(phasePoint (s j)-b)^m +
        (phasePoint (s j)-r)*(1-(b:ℂ)*phasePoint (s j))^m=0) ∧
      ∀ j v, 0 ≤ v → v < s j → interiorPhaseAngle m r b v < interiorPhaseAngle m r b (s j) := by
  have hcont : Continuous (interiorPhaseAngle m r b) :=
    (continuous_id.add (continuous_const.mul (angle_cont hb))).sub (angle_cont hr)
  have h0 : interiorPhaseAngle m r b 0 = 0 := by simp [interiorPhaseAngle,(angle_ends hr).1,(angle_ends hb).1]
  have h1 : interiorPhaseAngle m r b (2*Real.pi)=(m:ℝ)*(2*Real.pi) := by
    simp [interiorPhaseAngle,(angle_ends hr).2,(angle_ends hb).2]
  obtain ⟨s,hs,hs',hf⟩ := first_phase_crossings (m:=m) _ hcont h0 h1
  refine ⟨s,hs,?_,?_,hf⟩
  · intro i j e
    have se := p_inj (hs i) (hs j) e
    have hh := congrArg (interiorPhaseAngle m r b) se
    rw [hs' i,hs' j] at hh
    apply Fin.ext
    have eq := mul_right_cancel₀ Real.pi_ne_zero hh
    exact_mod_cast (by linarith : (i.val:ℝ)=(j.val:ℝ))
  · intro j
    apply point_eq_level
    rw [hs' j,p_level]

end WeightedRadius

end
end

/-! ## Envelope -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- An admissible arrangement at a fixed complex marked point. -/
structure Admissible {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ) : Prop where
  markedDisk : ‖a‖ ≤ 1
  otherDisk : ∀ i, ‖z i‖ ≤ 1
  distinct : Function.Injective z
  unmarked : ∀ i, z i ≠ a
  markedMass : 0 < t
  otherMass : ∀ i, 0 < u i
  normalized : t + ∑ i, u i = 1

/-- Actual distances to nearest numerator zeros, over all admissible arrangements. -/
def nearestDistances (m : ℕ) (a : ℂ) (t : ℝ) : Set ℝ :=
  {d | ∃ (z : Fin m → ℂ) (u : Fin m → ℝ), Admissible a t z u ∧
    (∃ w : ℂ, (numerator a t z u).IsRoot w ∧ ‖a - w‖ = d) ∧
    (∀ w : ℂ, (numerator a t z u).IsRoot w → d ≤ ‖a - w‖)}

/-- Exact extremal value with marked point fixed at a. -/
def envelope (m : ℕ) (a : ℂ) (t : ℝ) : ℝ := sSup (nearestDistances m a t)

/-- For every admissible arrangement with at least two source positions the
    finite root set realizes the nearest distance. -/
theorem nearest_exists {m : ℕ} (hm : 0 < m) {a : ℂ} {t : ℝ}
    {z : Fin m → ℂ} {u : Fin m → ℝ} (h : Admissible a t z u) :
    ∃ w : ℂ, (numerator a t z u).IsRoot w ∧
      ∀ v : ℂ, (numerator a t z u).IsRoot v → ‖a - w‖ ≤ ‖a - v‖ := by
  classical
  let P := numerator a t z u
  have hP : P ≠ 0 := (monic_numerator a t z u h.normalized).ne_zero
  have hdeg : P.natDegree = m := natDegree_numerator a t z u h.normalized
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_root P (by rw [degree_eq_natDegree hP, hdeg]; exact_mod_cast hm.ne')
  let s := P.roots.toFinset
  have hnon : s.Nonempty := ⟨q, Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hq)⟩
  obtain ⟨w, hw, hmin⟩ := s.exists_min_image (fun v : ℂ => ‖a - v‖) hnon
  exact ⟨w, (mem_roots hP).mp (Multiset.mem_toFinset.mp hw), fun v hv =>
    hmin v (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hv))⟩

theorem isGreatest_nearestDistances {m : ℕ} {a : ℂ} {t R : ℝ}
    (upper : ∀ (z : Fin m → ℂ) (u : Fin m → ℝ), Admissible a t z u →
      ∃ w, (numerator a t z u).IsRoot w ∧ ‖a - w‖ ≤ R)
    (reach : R ∈ nearestDistances m a t) : IsGreatest (nearestDistances m a t) R := by
  refine ⟨reach, ?_⟩
  rintro d ⟨z, u, h, _, hmin⟩
  obtain ⟨w, hw, hdist⟩ := upper z u h
  exact (hmin w hw).trans hdist

end WeightedRadius

end
end

/-! ## Example -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- The interior example has positive equal masses and unmarked poles at 1 and -1. -/
def examplePoles (i : Fin 2) : ℂ := if i = 0 then 1 else -1

/-- Evaluating the actual numerator gives the real quadratic used in the experiment. -/
theorem interior_example_eval (w : ℂ) :
    (numerator (1 / 2) (1 / 3) examplePoles (fun _ => 1 / 3)).eval w =
      w^2 - w/3 - 1/3 := by
  classical
  have hz : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have ho : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [numerator, Fin.prod_univ_two, Fin.sum_univ_two, hz, ho, examplePoles,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub]
  ring

/-- All zeros in the three-pole experiment, including completeness of the list. -/
theorem interior_example_roots (w : ℂ) :
    (numerator (1 / 2) (1 / 3) examplePoles (fun _ => 1 / 3)).IsRoot w ↔
      w = ((1 + Real.sqrt 13) / 6 : ℝ) ∨ w = ((1 - Real.sqrt 13) / 6 : ℝ) := by
  have hs : ((Real.sqrt 13 : ℝ) : ℂ)^2 = 13 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  change (numerator _ _ _ _).eval w = 0 ↔ _
  rw [interior_example_eval]
  have fac : w^2 - w/3 - 1/3 =
      (w - ((1 + Real.sqrt 13) / 6 : ℝ)) * (w - ((1 - Real.sqrt 13) / 6 : ℝ)) := by
    push_cast
    linear_combination hs / 36
  rw [fac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- In this explicit configuration the nearest distance is exactly (sqrt 13 - 2) / 6. -/
theorem interior_example_nearest :
    let P := numerator (1 / 2) (1 / 3) examplePoles (fun _ => 1 / 3)
    (∃ w, P.IsRoot w ∧ ‖(1 / 2 : ℂ) - w‖ = (Real.sqrt 13 - 2) / 6) ∧
      ∀ w, P.IsRoot w → (Real.sqrt 13 - 2) / 6 ≤ ‖(1 / 2 : ℂ) - w‖ := by
  dsimp only
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hroot := Real.sqrt_nonneg (13 : ℝ)
  have h2 : 2 ≤ Real.sqrt 13 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < 2 + Real.sqrt 13)]
  have hnorm (x : ℝ) : ‖(1 / 2 : ℂ) - x‖ = |(1 / 2 : ℝ) - x| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    ring
  have hpos : ‖(1 / 2 : ℂ) - (((1 + Real.sqrt 13) / 6 : ℝ) : ℂ)‖ =
      (Real.sqrt 13 - 2) / 6 := by
    rw [hnorm, abs_of_nonpos (by linarith)]
    ring
  constructor
  · exact ⟨_, (interior_example_roots _).2 (Or.inl rfl), hpos⟩
  · intro w hw
    rcases (interior_example_roots w).1 hw with rfl | rfl
    · exact hpos.ge
    · rw [hnorm, abs_of_nonneg (by linarith)]
      linarith

end WeightedRadius

end
end

/-! ## Interpolation -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section

namespace WeightedRadius

/-- At the marked pole, every other term of the numerator vanishes. -/
theorem numerator_eval_marked {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ) :
    (numerator a t z u).eval a = (t : ℂ) *
      ((X - C a) * ∏ i, (X - C (z i))).derivative.eval a := by
  simp [numerator, derivative_mul]

/-- At an unmarked pole, exactly its own residue contributes to the numerator. -/
theorem numerator_eval_unmarked {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (i : Fin m) :
    (numerator a t z u).eval (z i) =
      (u i : ℂ) * ((X - C a) * ∏ j, (X - C (z j))).derivative.eval (z i) := by
  classical
  let q : ℂ[X] := ∏ j ∈ Finset.univ.erase i, (X-C (z j))
  have hq : ∏ j, (X-C (z j)) = (X-C (z i)) * q :=
    (Finset.univ.mul_prod_erase (fun j => X-C (z j)) (Finset.mem_univ i)).symm
  have hs : (∑ k : Fin m, C (u k : ℂ) * ∏ j ∈ Finset.univ.erase k, (X-C (z j))).eval (z i)
      = (u i : ℂ) * q.eval (z i) := by
    rw [eval_finset_sum, Finset.sum_eq_single i]
    · simp [q]
    · intro k _ hki
      rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i)]
      · simp
      · simp [Ne.symm hki]
      · simp
    · simp
  unfold numerator
  rw [eval_add, eval_mul, eval_mul, hs, hq]
  simp [derivative_mul]
  ring

private theorem marked_nodes_injective {m : ℕ} (a : ℂ) (z : Fin m → ℂ)
    (hz : Function.Injective z) (ha : ∀ i, z i ≠ a) :
    Function.Injective (fun o : Option (Fin m) => o.elim a z) := by
  intro i j e
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some j => exact (ha j e.symm).elim
  | some i =>
    cases j with
    | none => exact (ha i e).elim
    | some j => exact congrArg some (hz e)

/-- Simple-pole residue data reconstruct the actual numerator; its leading coefficient
then gives normalization of the masses. -/
theorem residues_reconstruct {m : ℕ} (D h : ℂ[X]) (a : ℂ) (t : ℝ)
    (z : Fin m → ℂ) (u : Fin m → ℝ) (hz : Function.Injective z)
    (ha : ∀ i, z i ≠ a) (hD : D = (X - C a) * ∏ i, (X - C (z i)))
    (hh : h.Monic) (hd : h.natDegree = m)
    (hR0 : h.eval a = (t : ℂ) * D.derivative.eval a)
    (hR : ∀ i, h.eval (z i) = (u i : ℂ) * D.derivative.eval (z i)) :
    h = numerator a t z u ∧ t + ∑ i, u i = 1 := by
  classical
  subst D
  have hpoly : h = numerator a t z u := by
    apply sub_eq_zero.mp
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (marked_nodes_injective a z hz ha)
    · intro o
      cases o with
      | none =>
        change (h - numerator a t z u).eval a = 0
        rw [eval_sub, hR0, numerator_eval_marked, sub_self]
      | some i =>
        change (h - numerator a t z u).eval (z i) = 0
        rw [eval_sub, hR, numerator_eval_unmarked, sub_self]
    · have hle := (natDegree_sub_le h (numerator a t z u)).trans
          (max_le hd.le (natDegree_numerator_le a t z u))
      simpa using Nat.lt_succ_of_le hle
  refine ⟨hpoly, ?_⟩
  have hlc := hh.coeff_natDegree
  rw [hd, hpoly, coeff_numerator] at hlc
  exact_mod_cast hlc

end WeightedRadius

end
end

/-! ## Roots -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- Enumerating the other distinct roots of a split polynomial after one is marked. -/
theorem enumerate_unmarked {m : ℕ} (D : ℂ[X]) (a : ℂ)
    (hmo : D.Monic) (hd : D.natDegree = m + 1) (hsp : D.Splits (RingHom.id ℂ))
    (hnd : D.roots.Nodup) (ha : D.IsRoot a) :
    ∃ z : Fin m → ℂ, Function.Injective z ∧ (∀ i, z i ≠ a) ∧ (∀ i, D.IsRoot (z i)) ∧
      D = (X - C a) * ∏ i, (X - C (z i)) := by
  classical
  let s := D.roots.toFinset
  have ha' : a ∈ s := Multiset.mem_toFinset.mpr ((mem_roots hmo.ne_zero).mpr ha)
  have hcard : s.card = m + 1 := by
    dsimp [s]
    rw [Multiset.toFinset_card_of_nodup hnd, splits_iff_card_roots.mp hsp, hd]
  let tail := s.erase a
  have hc : Fintype.card (↥tail) = m := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem ha', hcard, Nat.add_sub_cancel]
  let e : Fin m ≃ ↥tail := (Fintype.equivFinOfCardEq hc).symm
  let z : Fin m → ℂ := fun i => (e i).val
  have htail (i : Fin m) : z i ∈ s.erase a := (e i).property
  refine ⟨z, fun i j h => e.injective (Subtype.ext h), fun i => (Finset.mem_erase.mp (htail i)).1,
    fun i => (mem_roots hmo.ne_zero).mp (Multiset.mem_toFinset.mp
      ((Finset.mem_erase.mp (htail i)).2)), ?_⟩
  have hfull : D = ∏ r ∈ s, (X - C r) := by
    rw [eq_prod_roots_of_monic_of_splits_id hmo hsp]
    change (D.roots.map _).prod = (s.val.map _).prod
    rw [show s.val = D.roots from (Multiset.toFinset_val D.roots).trans hnd.dedup]
  have hsub : (∏ i, (X - C (z i))) = ∏ r ∈ tail, (X - C r) := by
    change (∏ i, (fun r : ↥tail => X - C (r : ℂ)) (e i)) = _
    exact (e.prod_comp (fun r : ↥tail => X - C (r : ℂ))).trans (Finset.prod_coe_sort tail (fun r : ℂ => (X : ℂ[X]) - C r))
  rw [hsub]
  exact hfull.trans (Finset.mul_prod_erase s (fun x => X - C x) ha').symm

end WeightedRadius

end
end

/-! ## Unique -/

section

open Polynomial
open scoped BigOperators ComplexConjugate
noncomputable section
namespace WeightedRadius

private lemma circle_mul_conj {a : ℂ} (ha : ‖a‖ = 1) : a * (conj a) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
  norm_num

/-- Evaluation of a confluent numerator at a source pins its reflected value. -/
private theorem reflect_at_source {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (u : ι → ℝ) (m : ℕ) (c : ℝ)
    (hunit : ∀ i, ‖z i‖ = 1) (hcard : Fintype.card ι = m+1)
    (i : ι) (heval : (z i - (c:ℂ))^m =
      (u i : ℂ) * ∏ j ∈ Finset.univ.erase i, (z i - z j)) :
    (1 - (c:ℂ) * z i)^m * (∏ j ∈ Finset.univ.erase i, -(z j)) = (z i - (c:ℂ))^m := by
  classical
  let s : Finset ι := Finset.univ.erase i
  have hc : s.card = m := by simp [s, hcard]
  have hz (j : ι) : z j * conj (z j) = 1 := circle_mul_conj (hunit j)
  have h1 : z i * conj (z i - (c:ℂ)) = 1 - (c:ℂ)*z i := by
    rw [map_sub, Complex.conj_ofReal, mul_sub, hz]
    ring
  have h2 (j : ι) : (z i * conj (z i-z j)) * (-z j) = z i-z j := by
    rw [map_sub]
    linear_combination (-z j) * (hz i) + z i * (hz j)
  have hcon := congrArg (fun v : ℂ => conj v) heval
  simp only [map_pow, map_mul, Complex.conj_ofReal, map_prod] at hcon
  change (1 - (c:ℂ) * z i)^m * (∏ j ∈ s, -(z j)) = _
  calc
    _ = (z i)^m * (conj (z i-(c:ℂ)))^m * (∏ j ∈ s, -(z j)) := by rw [← h1, mul_pow]
    _ = (u i:ℂ) * ((∏ j ∈ s, z i * conj (z i-z j)) * ∏ j ∈ s, -(z j)) := by
      rw [hcon, Finset.prod_mul_distrib]
      simp only [Finset.prod_const, hc]
      ring
    _ = (u i:ℂ) * ∏ j ∈ s, (z i-z j) := by simp only [← Finset.prod_mul_distrib, h2]
    _ = _ := heval.symm

/-- The boundary nodes of any confluent extremizer obey the explicit Blaschke level equation. -/
theorem rigidity_of_nodal_values {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (u : ι → ℝ) (m : ℕ) (c : ℝ) (hc : c ≠ 1)
    (hunit : ∀ i, ‖z i‖ = 1) (hcard : Fintype.card ι = m+1)
    (mark : ι) (hmark : z mark = 1)
    (heval : ∀ i, (z i - (c:ℂ))^m =
      (u i : ℂ) * ∏ j ∈ Finset.univ.erase i, (z i - z j)) :
    ∀ i, z i * (z i - (c:ℂ))^m = (1 - (c:ℂ)*z i)^m := by
  classical
  have ref := reflect_at_source z u m c hunit hcard
  have atMark := ref mark (heval mark)
  rw [hmark, mul_one] at atMark
  have hne : (1 - (c:ℂ))^m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hc))
  have hprod : (∏ j ∈ Finset.univ.erase mark, -(z j)) = 1 :=
    mul_left_cancel₀ hne (atMark.trans (mul_one _).symm)
  have htotal : (∏ j, -(z j)) = -1 := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ mark), hprod, hmark, one_mul]
  intro i
  have hi : (∏ j ∈ Finset.univ.erase i, -(z j)) * z i = 1 := by
    have eq := Finset.prod_erase_mul (Finset.univ : Finset ι) (fun j => -(z j)) (Finset.mem_univ i)
    rw [htotal, mul_neg] at eq
    exact neg_injective eq
  rw [← ref i (heval i)]
  linear_combination (1 - (c:ℂ) * z i)^m * hi

end WeightedRadius

end
end

/-! ## Boundary -/

section

open Polynomial
open scoped BigOperators Polynomial

namespace WeightedRadius
noncomputable section

private theorem derivative_prod_linear {m : ℕ} (z : Fin m → ℂ) (a : ℂ)
    (s : Finset (Fin m)) (ha : ∀ j ∈ s, a ≠ z j) :
    (∏ j ∈ s, (X - C (z j))).derivative.eval a =
      (∏ j ∈ s, (a - z j)) * ∑ j ∈ s, (a - z j)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have hb' : a - z b ≠ 0 := sub_ne_zero.mpr (ha b (by simp))
    have hi := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hb, Finset.sum_insert hb, derivative_mul,
      derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, hi,
      eval_prod]
    linear_combination -(∏ j ∈ s, (a - z j)) * mul_inv_cancel₀ hb'

theorem boundary_trace {m : ℕ} (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hz : ∀ i, z i ≠ 1) :
    (numerator 1 t z u).derivative.eval 1 / (numerator 1 t z u).eval 1 =
      ∑ i, ((1 + u i / t : ℝ) : ℂ) * (1 - z i)⁻¹ := by
  classical
  let d := ∏ i, (1 - z i)
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hz i).symm)
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have herase (i : Fin m) : (∏ j ∈ Finset.univ.erase i, (1-z j)) = d * (1-z i)⁻¹ := by
    have hi := Finset.prod_erase_mul (Finset.univ : Finset (Fin m)) (fun j => 1-z j) (Finset.mem_univ i)
    change _ = d at hi
    apply (eq_div_iff (sub_ne_zero.mpr (hz i).symm)).2 at hi
    simpa [div_eq_mul_inv] using hi
  have heval : (numerator 1 t z u).eval 1 = (t : ℂ) * d := by
    simp [numerator, d, eval_prod]
  have hnum : (numerator 1 t z u).derivative.eval 1 =
      (t : ℂ) * (d * ∑ i, (1 - z i)⁻¹) + ∑ i, (u i : ℂ) * (d * (1-z i)⁻¹) := by
    simp only [numerator, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_C, eval_X, sub_self,
      zero_mul, add_zero, derivative_prod_linear z 1 Finset.univ (fun i _ => (hz i).symm)]
    congr 1
    rw [show (∑ i, C (u i : ℂ) * ∏ j ∈ Finset.univ.erase i, (X - C (z j))).eval 1 =
      ∑ i, (C (u i : ℂ) * ∏ j ∈ Finset.univ.erase i, (X - C (z j))).eval 1 from
      map_sum (evalRingHom 1) _ _]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, herase]
  rw [heval, hnum, div_eq_iff (mul_ne_zero htc hd)]
  rw [Finset.sum_mul]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div]
  rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  generalize (1-z i)⁻¹ = v
  rw [div_eq_mul_inv]
  linear_combination -((u i:ℂ) * d * v) * mul_inv_cancel₀ htc

private theorem boundary_eval_ne_zero {m : ℕ} (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hz : ∀ i, z i ≠ 1) : (numerator 1 t z u).eval 1 ≠ 0 := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hd : (∏ i, (1 - z i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hz i).symm)
  simpa [numerator, eval_prod] using mul_ne_zero htc hd

theorem boundary_radius_pos {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    0 < radius m t := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  unfold radius
  apply div_pos (by positivity)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hm') ht.le)

private theorem trace_coefficient {m : ℕ} (hm : 0 < m) (t : ℝ) (u : Fin m → ℝ)
    (ht : 0 < t) (hs : t + ∑ i, u i = 1) :
    (∑ i, (1 + u i/t) * (1/2)) = (m:ℝ) * (radius m t)⁻¹ := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsum : ∑ i, u i = 1-t := by linarith
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_div, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    radius, inv_div]
  field_simp
  ring

private theorem boundary_trace_real {m : ℕ} (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hz : ∀ i, z i ≠ 1) :
    ((numerator 1 t z u).derivative.eval 1 / (numerator 1 t z u).eval 1).re =
      ∑ i, (1 + u i / t) * ((1 - z i)⁻¹).re := by
  rw [boundary_trace t z u ht hz, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

private theorem root_trace {p : ℂ[X]} (hmon : p.Monic) (hsp : p.Splits (RingHom.id ℂ))
    (h : p.eval 1 ≠ 0) :
    ((p.roots.map (fun w => ((1-w)⁻¹).re)).sum) =
      (p.derivative.eval 1 / p.eval 1).re := by
  have hn : ∀ z ∈ p.roots, (1 : ℂ) ≠ z := by
    intro z hz he
    subst z
    exact h (isRoot_of_mem_roots hz)
  have heq := eq_prod_roots_of_monic_of_splits_id hmon hsp
  have hx := eval_derivative_linearFactors p.roots 1 hn
  dsimp at hx
  rw [← heq] at hx
  rw [← re_sum_reciprocals]
  congr 1
  field_simp
  rw [hx]
  ring


private theorem boundary_trace_estimate {m : ℕ} (hm : 0 < m)
    (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hu : ∀ i, 0 < u i) (hs : t + ∑ i, u i = 1)
    (hn : ∀ i, z i ≠ 1) (hz : ∀ i, ‖z i‖ ≤ 1) :
    (m : ℝ) * (radius m t)⁻¹ ≤
      ((numerator 1 t z u).derivative.eval 1 / (numerator 1 t z u).eval 1).re := by
  rw [boundary_trace_real t z u ht hn, ← trace_coefficient hm t u ht hs]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (inverse_re_half _ (hz i) (hn i))
    (add_nonneg zero_le_one (div_nonneg (hu i).le ht.le))

/-- The trace lower bound forces one reciprocal zero into a right half-plane. -/
theorem boundary_reciprocal_witness {m : ℕ} (hm : 0 < m)
    (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hu : ∀ i, 0 < u i) (hs : t + ∑ i, u i = 1)
    (hn : ∀ i, z i ≠ 1) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ w : ℂ, (numerator 1 t z u).IsRoot w ∧ (radius m t)⁻¹ ≤ ((1-w)⁻¹).re := by
  classical
  let P := numerator 1 t z u
  have hsp := IsAlgClosed.splits P
  have hcard : P.roots.card = m := (splits_iff_card_roots.mp hsp).trans
    (natDegree_numerator 1 t z u hs)
  have hne : P.roots ≠ 0 := by intro h; simp [h] at hcard; omega
  have hlow := boundary_trace_estimate hm t z u ht hu hs hn hz
  change _ ≤ (P.derivative.eval 1 / P.eval 1).re at hlow
  rw [← root_trace (monic_numerator 1 t z u hs) hsp (boundary_eval_ne_zero t z u ht hn)] at hlow
  by_contra! h
  have hbad := sum_mapped_lt P.roots (fun w => ((1-w)⁻¹).re) (radius m t)⁻¹ hne
    (fun w hw => h w (isRoot_of_mem_roots hw))
  rw [hcard] at hbad
  exact (not_lt_of_ge hlow) hbad

/-- The witness lies in the closed disk with diameter from 1 - R to 1. -/
theorem boundary_disk {m : ℕ} (hm : 0 < m)
    (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hu : ∀ i, 0 < u i) (hs : t + ∑ i, u i = 1)
    (hn : ∀ i, z i ≠ 1) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ w : ℂ, (numerator 1 t z u).IsRoot w ∧
      ‖w - (1 - ((radius m t / 2 : ℝ) : ℂ))‖ ≤ radius m t / 2 := by
  obtain ⟨w, hw, hreal⟩ := boundary_reciprocal_witness hm t z u ht hu hs hn hz
  refine ⟨w, hw, ?_⟩
  let R := radius m t
  have hR : 0 < R := boundary_radius_pos hm ht
  have hw' : 1 - w ≠ 0 := by
    intro h
    have h1 := sub_eq_zero.mp h
    subst w
    exact boundary_eval_ne_zero t z u ht hn hw
  change R⁻¹ ≤ ((1-w)⁻¹).re at hreal
  rw [Complex.inv_re, le_div_iff₀ (Complex.normSq_pos.mpr hw')] at hreal
  have hsq : Complex.normSq (1-w) ≤ (1-w).re * R := calc
    _ = (R⁻¹ * Complex.normSq (1-w)) * R := by field_simp [hR.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hreal hR.le
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, zero_sub] at hsq
  change ‖w - (1 - ((R / 2 : ℝ) : ℂ))‖ ≤ R / 2
  have hnorm := Complex.sq_norm (w - (1 - ((R / 2 : ℝ) : ℂ)))
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, sub_zero] at hnorm
  nlinarith [norm_nonneg (w - (1 - ((R / 2 : ℝ) : ℂ)))]

/-- The closed diameter disk supplies the claimed distance bound. -/
theorem boundary_upper {m : ℕ} (hm : 0 < m)
    (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hu : ∀ i, 0 < u i) (hs : t + ∑ i, u i = 1)
    (hn : ∀ i, z i ≠ 1) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∃ w : ℂ, (numerator 1 t z u).IsRoot w ∧ ‖1 - w‖ ≤ radius m t := by
  obtain ⟨w, hw, hreal⟩ := boundary_reciprocal_witness hm t z u ht hu hs hn hz
  refine ⟨w, hw, ?_⟩
  have hRp := boundary_radius_pos hm ht
  by_contra! h
  have hh : ‖(1-w)⁻¹‖ < (radius m t)⁻¹ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ (hRp.trans h) hRp).mpr h
  exact (not_lt_of_ge hreal) ((Complex.re_le_norm _).trans_lt hh)

private theorem inverse_re_strict {z : ℂ} (hz : ‖z‖ < 1) (hn : z ≠ 1) :
    1 / 2 < ((1-z)⁻¹).re := by
  have hsq : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  rw [Complex.inv_re, lt_div_iff₀ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn.symm))]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, zero_sub]
  nlinarith

/-- A configuration attaining the radius has all its unmarked nodes on the unit
circle and all genuine zeros at the single real point 1 - R. -/
theorem boundary_equality {m : ℕ} (hm : 0 < m)
    (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hu : ∀ i, 0 < u i) (hs : t + ∑ i, u i = 1)
    (hn : ∀ i, z i ≠ 1) (hz : ∀ i, ‖z i‖ ≤ 1)

    (heq : ∀ w : ℂ, (numerator 1 t z u).IsRoot w → radius m t ≤ ‖1 - w‖) :
    (∀ i, ‖z i‖ = 1) ∧
    (∀ w : ℂ, (numerator 1 t z u).IsRoot w → w = 1 - (radius m t : ℂ)) := by
  classical
  let P := numerator 1 t z u
  have hsp := IsAlgClosed.splits P
  have hmon := monic_numerator 1 t z u hs
  have heval := boundary_eval_ne_zero t z u ht hn
  have hcard : P.roots.card = m := (splits_iff_card_roots.mp hsp).trans
    (natDegree_numerator 1 t z u hs)
  have hRp := boundary_radius_pos hm ht
  have hnorm (w) (hw : w ∈ P.roots) : ‖(1-w)⁻¹‖ ≤ (radius m t)⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (hRp.trans_le (heq w (isRoot_of_mem_roots hw))) hRp).mpr
      (heq w (isRoot_of_mem_roots hw))
  have hpoint (w) (hw : w ∈ P.roots) : ((1-w)⁻¹).re ≤ (radius m t)⁻¹ :=
    (Complex.re_le_norm _).trans (hnorm w hw)
  have hsum := Multiset.sum_map_le_sum_map (s := P.roots) (fun w => ((1-w)⁻¹).re)
    (fun _ => (radius m t)⁻¹) hpoint
  simp only [Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul] at hsum
  have hr := root_trace hmon hsp heval
  have hlow := boundary_trace_estimate hm t z u ht hu hs hn hz
  change _ ≤ (P.derivative.eval 1 / P.eval 1).re at hlow
  have htrace : (P.derivative.eval 1 / P.eval 1).re = (m:ℝ) * (radius m t)⁻¹ :=
    le_antisymm (hr.symm.trans_le hsum) hlow
  constructor
  · intro i
    apply le_antisymm (hz i)
    by_contra! hi
    have hi' := inverse_re_strict hi (hn i)
    have hlt : (∑ j, (1+u j/t)*(1/2)) < ∑ j, (1+u j/t)*((1-z j)⁻¹).re := by
      apply Finset.sum_lt_sum
      · intro j _
        exact mul_le_mul_of_nonneg_left (inverse_re_half _ (hz j) (hn j))
          (add_nonneg zero_le_one (div_nonneg (hu j).le ht.le))
      · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hi' (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hu i).le ht.le))⟩
    rw [trace_coefficient hm t u ht hs, ← boundary_trace_real t z u ht hn] at hlt
    exact (not_lt_of_ge htrace.le) hlt
  · intro w hw
    have hw' : w ∈ P.roots := (mem_roots hmon.ne_zero).mpr hw
    have hre : ((1-w)⁻¹).re = (radius m t)⁻¹ := by
      by_cases hv : ((1-w)⁻¹).re < (radius m t)⁻¹
      case neg => exact le_antisymm (hpoint w hw') (le_of_not_gt hv)
      have hlt := Multiset.sum_lt_sum (f := fun w => ((1-w)⁻¹).re)
        (g := fun _ => (radius m t)⁻¹) hpoint ⟨w, hw', hv⟩
      simp only [Multiset.map_const', Multiset.sum_replicate, hcard, nsmul_eq_mul] at hlt
      exact ((not_lt_of_ge (hr.trans htrace).ge) hlt).elim
    have him : ((1-w)⁻¹).im = 0 := by
      apply Complex.abs_re_eq_norm.mp
      rw [hre, abs_of_pos (inv_pos.mpr hRp)]
      exact le_antisymm (hre.symm.trans_le (Complex.re_le_norm _)) (hnorm w hw')
    have he : (1-w)⁻¹ = ((radius m t : ℝ) : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]
      exact Complex.ext hre him
    have he' := inv_injective he
    linear_combination -he'



/-- In a maximizing configuration the actual weighted numerator is a pure power. -/
theorem boundary_equality_power {m : ℕ} (hm : 0 < m)
    (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (ht : 0 < t) (hu : ∀ i, 0 < u i) (hs : t + ∑ i, u i = 1)
    (hn : ∀ i, z i ≠ 1) (hz : ∀ i, ‖z i‖ ≤ 1)
    (heq : ∀ w : ℂ, (numerator 1 t z u).IsRoot w → radius m t ≤ ‖1 - w‖) :
    (∀ i, ‖z i‖ = 1) ∧
    numerator 1 t z u = (X-C (1 - (radius m t : ℂ)))^m := by
  classical
  let P := numerator 1 t z u
  obtain ⟨hsphere, hroot⟩ := boundary_equality hm t z u ht hu hs hn hz heq
  refine ⟨hsphere, ?_⟩
  have hmon := monic_numerator 1 t z u hs
  have hsp := IsAlgClosed.splits P
  have hcard : P.roots.card = m := (splits_iff_card_roots.mp hsp).trans
    (natDegree_numerator 1 t z u hs)
  have hrep : P.roots = Multiset.replicate P.roots.card (1 - (radius m t : ℂ)) :=
    Multiset.eq_replicate_card.mpr (fun w hw => hroot w (isRoot_of_mem_roots hw))
  change P = _
  calc
    P = (P.roots.map (fun w => X-C w)).prod := eq_prod_roots_of_monic_of_splits_id hmon hsp
    _ = _ := by rw [hcard] at hrep; rw [hrep]; simp

end
end WeightedRadius

end

/-! ## OnePole -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- The exact affine zero of a two-source numerator. -/
theorem one_affine_zero {a : ℂ} {t : ℝ} {z : Fin 1 → ℂ} {u : Fin 1 → ℝ}
    (hn : t + ∑ i, u i = 1) (w : ℂ) :
    (numerator a t z u).IsRoot w ↔ w = (1-(t:ℂ))*a+(t:ℂ)*z 0 := by
  classical
  have h : u 0 = 1 - t := by simpa using (eq_sub_of_add_eq' hn : ∑ i, u i = 1-t)
  simp [numerator, Polynomial.IsRoot, h]
  constructor <;> intro he <;> linear_combination he

/-- On every closed radius of the disk, the two-pole envelope is attained. -/
theorem one_pole_greatest (r t : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 < t) (ht1 : t < 1) :
    IsGreatest (nearestDistances 1 (r : ℂ) t) (t*(1+r)) := by
  classical
  have hrad : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have distance (v : ℂ) :
      ‖(r:ℂ) - ((1-(t:ℂ))*(r:ℂ)+(t:ℂ)*v)‖ = t * ‖(r:ℂ)-v‖ := by
    rw [show (r:ℂ)-((1-(t:ℂ))*(r:ℂ)+(t:ℂ)*v) = (t:ℂ)*((r:ℂ)-v) by ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  apply isGreatest_nearestDistances
  · intro z u H
    refine ⟨(1-(t:ℂ))*(r:ℂ)+(t:ℂ)*z 0, (one_affine_zero H.normalized _).2 rfl, ?_⟩
    rw [distance]
    apply mul_le_mul_of_nonneg_left _ ht.le
    calc
      ‖(r:ℂ) - z 0‖ ≤ ‖(r:ℂ)‖ + ‖z 0‖ := norm_sub_le _ _
      _ ≤ 1+r := by rw [hrad]; linarith [H.otherDisk 0]
  · let z : Fin 1 → ℂ := fun _ => -1
    let u : Fin 1 → ℝ := fun _ => 1 - t
    have hn : t + ∑ i, u i = 1 := by simp [u]
    have H : Admissible (r:ℂ) t z u := by
      refine ⟨by rwa [hrad], by simp [z], fun i j _ => Subsingleton.elim i j, ?_, ht,
        fun _ => sub_pos.mpr ht1, hn⟩
      intro _ h
      have he := congrArg Complex.re h
      simp [z] at he
      linarith
    let w := (1-(t:ℂ))*(r:ℂ)+(t:ℂ)*z 0
    have hd : ‖(r:ℂ)-w‖ = t*(1+r) := by
      rw [show w = (1-(t:ℂ))*(r:ℂ)+(t:ℂ)*z 0 from rfl, distance]
      congr 1
      change ‖(r:ℂ)-(-1)‖ = 1+r
      rw [sub_neg_eq_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ r+1), add_comm]
    refine ⟨z, u, H, ⟨w, (one_affine_zero hn _).2 rfl, hd⟩, ?_⟩
    intro v hv
    rw [(one_affine_zero hn _).1 hv]
    exact hd.ge

theorem one_pole_envelope (r t : ℝ) (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 < t) (ht1 : t < 1) :
    envelope 1 (r:ℂ) t = t*(1+r) :=
  (one_pole_greatest r t hr hr1 ht ht1).csSup_eq

end WeightedRadius

end
end

/-! ## ProductBound -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

private theorem norm_roots_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun a => ‖a‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem pow_lt_norms_prod (s : Multiset ℂ) (d : ℝ) (hd : 0 < d)
    (h : ∀ w ∈ s, d < ‖w‖) : s ≠ 0 → d ^ s.card < (s.map fun w => ‖w‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    intro _
    have ha := h a (by simp)
    have hs := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    by_cases hz : s = 0
    · simpa [hz] using ha
    · simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
      exact (mul_lt_mul_of_pos_right ha (pow_pos hd _)).trans_le
        (mul_le_mul_of_nonneg_left (hs hz).le (norm_nonneg _))

theorem center_rpow_pow {m : ℕ} (hm : m ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (1 / (m : ℝ))) ^ m = t := by
  simpa [one_div] using Real.rpow_inv_natCast_pow ht hm


/-- The distance products of the zeros and the other poles at an arbitrary mark. -/
theorem marked_product_identity {m : ℕ} (a : ℂ) (t : ℝ) (ht : 0 ≤ t)
    (z : Fin m → ℂ) (u : Fin m → ℝ) (hn : t + ∑ i, u i = 1) :
    ((numerator a t z u).roots.map (fun w => ‖a-w‖)).prod = t * ∏ i, ‖a-z i‖ := by
  classical
  let P := numerator a t z u
  have hp : P.Monic := monic_numerator _ _ _ _ hn
  have hs : P.Splits (RingHom.id ℂ) := IsAlgClosed.splits _
  have he : P.eval a = (P.roots.map (fun w => a-w)).prod := by
    conv_lhs => rw [eq_prod_roots_of_monic_of_splits_id hp hs]
    simp [eval_multiset_prod, Multiset.map_map]
  have heval : P.eval a = (t : ℂ) * ∏ i, (a-z i) := by simp [P, numerator, eval_prod]
  calc
    _ = ‖(P.roots.map (fun w => a-w)).prod‖ := by
      rw [norm_roots_prod, Multiset.map_map]; rfl
    _ = _ := by
      rw [← he, heval]
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]

/-- Away from the center, the same product argument yields a general upper bound. -/
theorem product_distance_bound {m : ℕ} (hm : 0 < m) (a : ℂ) (t : ℝ) (ht : 0 < t)
    (z : Fin m → ℂ) (u : Fin m → ℝ) (hz : ∀ i, ‖z i‖ ≤ 1) (hn : t + ∑ i, u i = 1) :
    ∃ w, (numerator a t z u).IsRoot w ∧ ‖a-w‖ ≤ (1 + ‖a‖) * t ^ (1/(m : ℝ)) := by
  classical
  let P := numerator a t z u
  have hp : P.Monic := monic_numerator _ _ _ _ hn
  have hsp : P.Splits (RingHom.id ℂ) := IsAlgClosed.splits _
  have hc : P.roots.card = m := (splits_iff_card_roots.mp hsp).trans
    (natDegree_numerator _ _ _ _ hn)
  have hprod : (∏ i, ‖a-z i‖) ≤ (1+‖a‖)^m := by
    calc
      _ ≤ ∏ _ : Fin m, (1+‖a‖) := Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ =>
        (norm_sub_le _ _).trans (by linarith [hz i]))
      _ = _ := by simp
  have hle := mul_le_mul_of_nonneg_left hprod ht.le
  rw [← marked_product_identity a t ht.le z u hn] at hle
  let s := P.roots.map (fun w => a-w)
  have hcard : s.card = m := (Multiset.card_map _ _).trans hc
  have hne : s ≠ 0 := by intro h; rw [h] at hcard; simp at hcard; omega
  have hpos : 0 < (1 + ‖a‖) * t ^ (1/(m : ℝ)) :=
    mul_pos (by linarith [norm_nonneg a]) (Real.rpow_pos_of_pos ht _)
  by_contra! bad
  have H := pow_lt_norms_prod s _ hpos (fun w hw => by
    obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hw
    exact bad v ((mem_roots hp.ne_zero).mp hv)) hne
  rw [hcard, mul_pow, center_rpow_pow hm.ne' ht.le] at H
  dsimp [s] at H
  rw [Multiset.map_map] at H
  change (1+‖a‖)^m*t < (P.roots.map (fun w => ‖a-w‖)).prod at H
  rw [mul_comm] at H
  exact (not_lt_of_ge hle) H

/-- The same upper bound for the supremum of all admissible nearest distances. -/
theorem envelope_product_bound {m : ℕ} (hm : 0 < m) (a : ℂ) (t : ℝ) (ht : 0 < t) :
    envelope m a t ≤ (1+‖a‖) * t ^ (1/(m : ℝ)) := by
  unfold envelope
  rcases Set.eq_empty_or_nonempty (nearestDistances m a t) with he | he
  · rw [he, Real.sSup_empty]
    exact mul_nonneg (by linarith [norm_nonneg a]) (Real.rpow_nonneg ht.le _)
  · apply csSup_le he
    rintro d ⟨z, u, h, _, hd⟩
    obtain ⟨w, hw, hb⟩ := product_distance_bound hm a t ht z u h.otherDisk h.normalized
    exact (hd w hw).trans hb

end WeightedRadius

end
end

/-! ## Rotation -/

section

noncomputable section
open Polynomial
open scoped BigOperators Polynomial

namespace WeightedRadius

/-- Rotating all arguments rotates a monic degree-m source numerator by a
    scalar factor q^m at the corresponding evaluation point. -/
theorem numerator_eval_rotated {m : ℕ} (q a w : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ) :
    (numerator (q*a) t (fun i => q*z i) u).eval (q*w) =
    q^m * (numerator a t z u).eval w := by
  classical
  have hp (s : Finset (Fin m)) :
      (∏ j ∈ s, (q*w-q*z j)) = q^s.card * (∏ j ∈ s, (w-z j)) := by
    simp only [← mul_sub, Finset.prod_mul_distrib, Finset.prod_const]
  simp only [numerator, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_prod,
    eval_finset_sum]
  rw [hp Finset.univ, Finset.card_univ, Fintype.card_fin, mul_add]
  congr 1
  · ring
  · rw [← mul_assoc (q^m), Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have he : (Finset.univ.erase i).card + 1 = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      have hi := i.isLt
      omega
    have power : q^m = q^(Finset.univ.erase i).card * q := by rw [← pow_succ, he]
    rw [hp, power]
    ring

private theorem nearestDistances_rotate_subset {m : ℕ} {a q : ℂ} (t : ℝ) (hq : ‖q‖=1) :
    nearestDistances m a t ⊆ nearestDistances m (q*a) t := by
  intro d hd
  obtain ⟨z,u,h,⟨w,hw,hd⟩,hmin⟩ := hd
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  have hroot (v : ℂ) : (numerator (q*a) t (fun i=>q*z i) u).IsRoot (q*v) ↔
        (numerator a t z u).IsRoot v := by
    simp [IsRoot,numerator_eval_rotated,hq₀]
  have hdist (v : ℂ) : ‖q*a-q*v‖=‖a-v‖ := by rw [← mul_sub,Complex.norm_mul,hq,one_mul]
  have hconf : Admissible (q*a) t (fun i=>q*z i) u :=
    ⟨by simpa [Complex.norm_mul,hq] using h.markedDisk,
     fun i=>by simpa [Complex.norm_mul,hq] using h.otherDisk i,
     fun i j hij=>h.distinct (mul_left_cancel₀ hq₀ hij),
     fun i hij=>h.unmarked i (mul_left_cancel₀ hq₀ hij),h.markedMass,h.otherMass,h.normalized⟩
  refine ⟨_,u,hconf,⟨q*w,(hroot w).mpr hw,(hdist w).trans hd⟩,?_⟩
  intro v hv
  have hprev : q*(v/q)=v := by field_simp
  rw [← hprev] at hv ⊢
  rw [hdist]
  exact hmin _ ((hroot _).mp hv)

theorem nearestDistances_rotation {m : ℕ} (q a : ℂ) (t : ℝ) (hq : ‖q‖=1) :
    nearestDistances m (q*a) t = nearestDistances m a t := by
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  apply Set.Subset.antisymm _ (nearestDistances_rotate_subset t hq)
  have hinv : ‖q⁻¹‖=1 := by simp [hq]
  simpa [←mul_assoc,hq₀] using
    (nearestDistances_rotate_subset (m:=m) (a:=q*a) (q:=q⁻¹) t hinv)

theorem envelope_rotation {m : ℕ} (q a : ℂ) (t : ℝ) (hq : ‖q‖=1) :
    envelope m (q*a) t = envelope m a t := by
  simp [envelope,nearestDistances_rotation q a t hq]

end WeightedRadius

end
end

/-! ## InteriorPositive -/

section

noncomputable section
open Polynomial
open scoped BigOperators ComplexConjugate
namespace WeightedRadius
namespace InteriorPositive

private def mob (b z : ℂ) := (z-b)/(1-b*z)
private def v (b z : ℂ) (i : ℕ) := z*(mob b z)^i/(1-b*z)
private def K (m : ℕ) (b z y : ℂ) :=
  1+(1-b^2)*∑ i ∈ Finset.range m, v b z i*v b y i

private lemma basic {c z y : ℂ} (hz : 1-c*z ≠ 0) (hy : 1-c*y ≠ 0) :
    (1-mob c z*mob c y) = (1-z*y)*(1-c^2)/((1-c*z)*(1-c*y)) := by
  unfold mob
  field_simp [hz, hy, mul_comm]; ring

private lemma kernel (m : ℕ) {b z y : ℂ} (hz : 1-b*z ≠ 0) (hy : 1-b*y ≠ 0) :
    (1-z*y)*K m b z y = 1-(z*(mob b z)^m)*(y*(mob b y)^m) := by
  let S := ∑ i ∈ Finset.range m, (mob b z*mob b y)^i
  have hsum : ∑ i ∈ Finset.range m, v b z i*v b y i =
      (z*y)/((1-b*z)*(1-b*y))*S := by
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow]; unfold v
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hg : (1-mob b z*mob b y)*S = 1-(mob b z*mob b y)^m := by
    dsimp [S]
    rw [mul_comm, ← neg_sub (mob b z*mob b y) 1, mul_neg, geom_sum_mul]; ring
  dsimp only [K]; rw [hsum]
  calc
    _ = 1-z*y+(z*y)*((1-mob b z*mob b y)*S) := by rw [basic hz hy]; ring
    _ = _ := by rw [hg,mul_pow]; ring

private lemma k_match (m : ℕ) {b r z y : ℂ}
    (hbz : 1-b*z ≠ 0) (hby : 1-b*y ≠ 0) (hrz : 1-r*z ≠ 0) (hry : 1-r*y ≠ 0)
    (hzy : 1-z*y ≠ 0)
    (hz : z*(1-r*z)*(z-b)^m+(z-r)*(1-b*z)^m=0)
    (hy : y*(1-r*y)*(y-b)^m+(y-r)*(1-b*y)^m=0) :
    K m b z y = (1-r^2)/((1-r*z)*(1-r*y)) := by
  have trans0 (u : ℂ) (hbu : 1-b*u ≠ 0) (hru : 1-r*u ≠ 0)
      (he : u*(1-r*u)*(u-b)^m+(u-r)*(1-b*u)^m=0) : u*(mob b u)^m= -mob r u := by
    unfold mob; rw [div_pow]
    field_simp [hbu, hru, mul_comm]; linear_combination he
  apply mul_left_cancel₀ hzy
  rw [kernel m hbz hby,trans0 z hbz hrz hz,trans0 y hby hry hy,neg_mul_neg,basic hrz hry]
  ring

private lemma den {c : ℝ} {z : ℂ} (hc : |c|<1) (hz : ‖z‖≤1) : 1-(c:ℂ)*z ≠ 0 := by
  intro he
  have ha := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs] at ha
  have := mul_le_mul_of_nonneg_left hz (abs_nonneg c)
  linarith

private lemma unit_chord (c : ℝ) {z : ℂ} (hz : ‖z‖=1) :
    ‖1-(c:ℂ)*z‖=‖z-(c:ℂ)‖ := by
  have hu : z*conj z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; norm_num
  have he : 1-(c:ℂ)*z=z*conj (z-(c:ℂ)) := by
    rw [map_sub,Complex.conj_ofReal,mul_sub,hu]; ring
  rw [he,norm_mul,hz,one_mul,Complex.norm_conj]

private lemma norm_v (c : ℝ) {z : ℂ} (hc : |c|<1) (hz : ‖z‖=1) (i : ℕ) :
    ‖v (c:ℂ) z i‖ = 1/‖z-(c:ℂ)‖ := by
  have hn : 0<‖1-(c:ℂ)*z‖ := norm_pos_iff.mpr (den hc hz.le)
  rw [unit_chord c hz] at hn
  simp [v, mob, norm_pow, hz, unit_chord c hz, hn.ne']

private lemma gram (m : ℕ) (b : ℝ) (z x w : ℂ) :
    K m (b:ℂ) z (conj z) - w*K m (b:ℂ) x (conj z)
      - conj w*K m (b:ℂ) z (conj x) + w*conj w*K m (b:ℂ) x (conj x) =
    (Complex.normSq (1-w) : ℂ)+(1-(b:ℂ)^2)*
      ∑ i ∈ Finset.range m, (Complex.normSq (v b z i-w*v b x i) : ℂ) := by
  have hv (a : ℂ) (i : ℕ) : v b (conj a) i = conj (v b a i) := by simp [v,mob]
  simp only [K,hv, ← Complex.mul_conj, map_sub, map_mul,map_one]
  induction m with
  | zero => simp; ring
  | succ m ih => simp only [Finset.sum_range_succ]; linear_combination ih

private lemma k_diagonal (m : ℕ) {b : ℝ} (hb : |b|<1) {z : ℂ} (hz : ‖z‖=1) :
    K m (b:ℂ) z (conj z) = ((1+(m:ℝ)*((1-b^2)/‖z-(b:ℂ)‖^2):ℝ):ℂ) := by
  have each (i : ℕ) : v (b:ℂ) z i*v b (conj z) i = ((1/‖z-(b:ℂ)‖^2:ℝ):ℂ) := by
    rw [show v (b:ℂ) (conj z) i = conj (v b z i) by simp [v,mob],Complex.mul_conj,
      Complex.normSq_eq_norm_sq,norm_v b hb hz]
    norm_cast
    ring
  simp only [K,each,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast; ring

private lemma cancel (a d e n : ℂ) (ha : a≠0) (hd : d≠0) (he : e≠0) :
    a/d*(n/(a*e))+a/e*(n/(d*a))-a/d*(a/e)*(n/(a*a)) = n/(d*e) := by
  have h1 : a/d*(n/(a*e))=n/(d*e) := by
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero hd (mul_ne_zero ha he)) (mul_ne_zero hd he)).mpr
    ring
  have h2 : a/e*(n/(d*a))=n/(d*e) := by
    rw [div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero he (mul_ne_zero hd ha)) (mul_ne_zero hd he)).mpr
    ring
  have h3 : a/d*(a/e)*(n/(a*a))=n/(d*e) := by
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (mul_ne_zero hd he) (mul_ne_zero ha ha)) (mul_ne_zero hd he)).mpr
    ring
  rw [h1,h2,h3]; ring

end InteriorPositive
open InteriorPositive

/-- The angular derivative is strictly positive at any unit-circle solution of the level
equation sharing an interior solution x. The proof uses a finite positive kernel. -/
theorem interior_phase_pos (m : ℕ) {r b x : ℝ} {z : ℂ}
    (hr : 0<r) (hr1 : r<1) (hb : |b|<1) (hx : 0 < x) (hxr : x<r)
    (hz : ‖z‖=1)
    (hzL : z*(1-(r:ℂ)*z)*(z-b)^m+(z-r)*(1-(b:ℂ)*z)^m=0)
    (hxL : (x:ℂ)*(1-(r:ℂ)*x)*((x:ℂ)-b)^m+((x:ℂ)-r)*(1-(b:ℂ)*x)^m=0) :
    0 < 1+(m:ℝ)*((1-b^2)/‖z-(b:ℂ)‖^2) - ((1-r^2)/‖z-(r:ℂ)‖^2) := by
  let w := (1-(r:ℂ)*x)/(1-(r:ℂ)*z)
  have hrab : |r|<1 := by rwa [abs_of_pos hr]
  have hcx : ‖(x:ℂ)‖<1 := by simpa [Complex.norm_real,abs_of_pos hx] using hxr.trans hr1
  have hxz : (x:ℂ) ≠ z := fun he => hcx.ne ((congrArg norm he).trans hz)
  have cz : ‖conj z‖=1 := by simpa using hz
  have hx1 : |x|<1 := by rw [abs_of_pos hx]; exact hxr.trans hr1
  have hxB := den hb hcx.le
  have hxR := den hrab hcx.le
  have hzB := den hb hz.le
  have hzR := den hrab hz.le
  have hzcB := den hb cz.le
  have hzcR := den hrab cz.le
  have hcL := congrArg (fun u:ℂ => conj u) hzL
  simp only [map_add,map_mul,map_sub,map_pow,map_one,map_zero,Complex.conj_ofReal] at hcL
  have match1 := k_match m hxB hzcB hxR hzcR (den hx1 cz.le) hxL hcL
  have match2 := k_match m hzB hxB hzR hxR
    (by rw [mul_comm z]; exact den hx1 hz.le) hzL hxL
  have match3 := k_match m hxB hxB hxR hxR (den hx1 hcx.le) hxL hxL
  have gramId := gram m b z (x:ℂ) w
  rw [Complex.conj_ofReal, match1, match2, match3, k_diagonal m hb hz] at gramId
  have hw : 1-w≠0 := by
    intro he
    have h := (div_eq_iff hzR).mp (sub_eq_zero.mp he).symm
    have hm : (r:ℂ)*x = (r:ℂ)*z := by linear_combination -h
    exact hxz (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hm)
  have hg1 : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr hw
  have hg2 : 0 ≤ ∑ i ∈ Finset.range m, Complex.normSq (v (b:ℂ) z i-w*v b x i) :=
    Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  have hrpos : 0<1-b^2 := by
    have a := abs_lt.mp hb
    nlinarith [mul_pos (by linarith [a.1] : 0<1+b) (by linarith [a.2] : 0<1-b)]
  have corr :
      w*((1-(r:ℂ)^2)/((1-(r:ℂ)*x)*(1-(r:ℂ)*conj z)))+
      conj w*((1-(r:ℂ)^2)/((1-(r:ℂ)*z)*(1-(r:ℂ)*x)))-
      w*conj w*((1-(r:ℂ)^2)/((1-(r:ℂ)*x)*(1-(r:ℂ)*x))) =
        (((1-r^2)/‖z-(r:ℂ)‖^2 : ℝ):ℂ) := by
    rw [← unit_chord r hz, ← Complex.normSq_eq_norm_sq]
    push_cast
    rw [← Complex.mul_conj]
    simp only [w,map_div₀,map_sub,map_mul,map_one,Complex.conj_ofReal]
    exact cancel _ _ _ _ hxR hzR hzcR
  have result : (((1+(m:ℝ)*((1-b^2)/‖z-(b:ℂ)‖^2)) - (1-r^2)/‖z-(r:ℂ)‖^2 : ℝ):ℂ) =
      ((Complex.normSq (1-w) +(1-b^2)* ∑ i ∈ Finset.range m,
        Complex.normSq (v (b:ℂ) z i-w*v b x i):ℝ):ℂ) := by
    simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,
      Complex.ofReal_pow,Complex.ofReal_one,Complex.ofReal_div] at gramId corr ⊢
    linear_combination gramId+corr
  exact (Complex.ofReal_injective result).symm ▸ add_pos_of_pos_of_nonneg hg1 (mul_nonneg hrpos.le hg2)

end WeightedRadius

end
end

/-! ## Attainment -/

section

noncomputable section
open Polynomial
open scoped BigOperators
namespace WeightedRadius

theorem radius_parameters {m : ℕ} (hm : 0<m) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    -1 < 1-radius m t ∧ 1-radius m t < 1 ∧ clarkMass m (1-radius m t) 1 = t := by
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hone : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm₁ : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr hone
  have hden : 0 < 1+((m:ℝ)-1)*t := by positivity
  have hrpos : 0 < radius m t := by unfold radius; positivity
  have hr2 : radius m t < 2 := by
    rw [radius, div_lt_iff₀ hden]
    nlinarith
  have hc₁ : -1 < 1-radius m t := by linarith
  have hc₂ : 1-radius m t < 1 := by linarith
  refine ⟨hc₁,hc₂,?_⟩
  rw [clarkMass_one m hc₁ hc₂]
  have A : 0 < 1 - (1-radius m t) := by linarith
  have B : 0 < 1 + (1-radius m t) := by linarith
  have h₀ : 0 < 1 - (1-radius m t) + (m:ℝ) * (1 + (1-radius m t)) := by positivity
  apply (div_eq_iff h₀.ne').mpr
  unfold radius
  field_simp [hden.ne']
  ring

/-- For every mass in (0,1) the exact radius is attained by an admissible
    configuration: all its poles lie on the circle and its numerator is confluent. -/
theorem boundary_attainment {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0<t) (ht' : t<1) :
    ∃ (z : Fin m → ℂ) (u : Fin m → ℝ),
      Function.Injective z ∧ (∀ i, z i ≠ 1) ∧ (∀ i, ‖z i‖ = 1) ∧
      (∀ i, 0<u i) ∧ t + ∑ i, u i = 1 ∧
      numerator 1 t z u = (X - C (((1-radius m t : ℝ)):ℂ)) ^ m := by
  classical
  let c := 1 - radius m t
  obtain ⟨hc₁, hc₂, ht₀⟩ := radius_parameters hm ht ht'
  change -1 < c at hc₁
  change c < 1 at hc₂
  change clarkMass m c 1 = t at ht₀
  let D := polePoly m c
  obtain ⟨z,hinj,hne,hroot,hD⟩ := enumerate_unmarked D 1 (polePoly_monic m c)
      (polePoly_natDegree m c) (IsAlgClosed.splits D) (polePoly_nodup m hc₁ hc₂)
      (polePoly_one m c)
  let u := fun i => clarkMass m c (z i)
  have hp0 := polePoly_residue m hc₁ hc₂ (polePoly_one m c)
  rw [ht₀] at hp0
  let F := (X-C (c:ℂ)) ^ m
  have hp : F = numerator 1 t z u ∧ t + ∑ i, u i = 1 := by
    apply residues_reconstruct D F 1 t z u hinj hne hD ((monic_X_sub_C _).pow m)
    · simp [F, natDegree_pow]
    · simpa [F,D] using hp0
    · intro i
      simpa [F,u,D] using polePoly_residue m hc₁ hc₂ (hroot i)
  exact ⟨z,u,hinj,hne,fun i => polePoly_unit hc₁ hc₂ (hroot i),
    fun i => clarkMass_pos m hc₁ hc₂ (hroot i),hp.2,hp.1.symm⟩

end WeightedRadius

end
end

/-! ## Rigidity -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

private lemma derivative_full_nodes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (i : ι) :
    (∏ j, (X-C (v j))).derivative.eval (v i) =
      ∏ j ∈ Finset.univ.erase i, (v i - v j) := by
  rw [← Finset.univ.mul_prod_erase (fun j => X-C (v j)) (Finset.mem_univ i)]
  simp only [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]

private lemma option_evaluation {m : ℕ} (a : ℂ) (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (i : Option (Fin m)) :
    (numerator a t z u).eval (i.elim a z) =
      ((i.elim t u : ℝ) : ℂ) *
        ∏ j ∈ Finset.univ.erase i, (i.elim a z - j.elim a z) := by
  classical
  rw [← derivative_full_nodes (fun j : Option (Fin m) => j.elim a z) i,
    Fintype.prod_option]
  cases i with
  | none => exact numerator_eval_marked a t z u
  | some i => exact numerator_eval_unmarked a t z u i

/-- All source locations of an actually confluent weighted numerator on the circle
belong to the explicit extremal Blaschke level set. -/
theorem confluent_nodes_on_level {m : ℕ} (t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (c : ℝ) (hc : c ≠ 1) (hz : ∀ i, ‖z i‖ = 1)
    (h : numerator 1 t z u = (X-C (c : ℂ))^m) :
    ∀ i, z i * (z i - (c:ℂ))^m = (1 - (c:ℂ)*z i)^m := by
  classical
  let v : Option (Fin m) → ℂ := fun j => j.elim 1 z
  let weights : Option (Fin m) → ℝ := fun j => j.elim t u
  have hunit (i) : ‖v i‖ = 1 := by
    cases i with
    | none => exact Complex.norm_of_nonneg (zero_le_one : (0:ℝ) ≤ 1)
    | some j => exact hz j
  have hcard : Fintype.card (Option (Fin m)) = m+1 := by simp
  have heval (i) : (v i - (c:ℂ))^m = (weights i : ℂ) *
      ∏ j ∈ Finset.univ.erase i, (v i-v j) := by
    have E := option_evaluation (1:ℂ) t z u i
    rw [h] at E
    simpa only [eval_pow, eval_sub, eval_X, eval_C, v, weights] using E
  intro j
  exact rigidity_of_nodal_values v weights m c hc hunit hcard none rfl heval (some j)

/-- With distinct source locations the numerator uniquely determines every weight. -/
theorem masses_unique {m : ℕ} (a : ℂ) (t t' : ℝ) (z : Fin m → ℂ)
    (u u' : Fin m → ℝ) (hz : Function.Injective z) (ha : ∀ i, z i ≠ a)
    (h : numerator a t z u = numerator a t' z u') : t=t' ∧ u=u' := by
  classical
  let v : Option (Fin m) → ℂ := fun i => i.elim a z
  have hinj : Function.Injective v := by
    intro i j e
    cases i <;> cases j
    · rfl
    · exact (ha _ e.symm).elim
    · exact (ha _ e).elim
    · exact congrArg some (hz e)
  have all (i : Option (Fin m)) : i.elim t u = i.elim t' u' := by
    have E := option_evaluation a t z u i
    rw [h, option_evaluation] at E
    have hn : (∏ j ∈ Finset.univ.erase i, (v i-v j)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (hinj he).symm)
    exact Complex.ofReal_injective (mul_right_cancel₀ hn E.symm)
  exact ⟨all none, funext (fun i => all (some i))⟩

end WeightedRadius

end
end

/-! ## Center -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- The derivative identity for distinct labelled factors works even at coincident values. -/
private theorem sum_erase_linear {m : ℕ} (z : Fin m → ℂ) :
    (∏ i, (X - C (z i))).derivative =
      ∑ i, ∏ j ∈ Finset.univ.erase i, (X - C (z j)) := by
  classical
  change ((Finset.univ.val.map (fun i : Fin m => X - C (z i))).prod).derivative = _
  rw [Polynomial.derivative_prod]
  unfold Finset.sum Finset.prod
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl ?_
  intro i _
  simp only [derivative_X_sub_C, mul_one]
  rfl

/-- Symmetric poles of equal mass give exactly the polynomial X^m - t. -/
theorem center_witness_numerator {m : ℕ} (hm : 0 < m) (t : ℝ) (z : Fin m → ℂ)
    (hf : (∏ i, (X - C (z i))) = X ^ m - 1) :
    numerator 0 t z (fun _ => (1 - t) / m) = X ^ m - C (t : ℂ) := by
  classical
  rw [numerator, ← Finset.mul_sum, ← sum_erase_linear, hf, derivative_sub, derivative_one,
    sub_zero, derivative_X_pow]
  have hmul : (X : ℂ[X]) * X ^ (m - 1) = X ^ m := by
    rw [← pow_succ']; congr 1; omega
  have hne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hcoef : (((1 - t) / (m : ℝ) : ℝ) : ℂ) * (m : ℂ) = 1 - (t : ℂ) := by
    push_cast
    exact div_mul_cancel₀ _ hne
  have hx : C (((1 - t) / (m : ℝ) : ℝ) : ℂ) * C (m : ℂ) = 1 - C (t : ℂ) := by
    rw [← C_mul, hcoef, map_sub, map_one]
  simp only [map_zero, sub_zero]
  calc
    _ = C (t : ℂ) * (X ^ m - 1) +
        (C (((1 - t) / (m : ℝ) : ℝ) : ℂ) * C (m : ℂ)) * (X * X ^ (m-1)) := by ring
    _ = _ := by rw [hx, hmul]; ring

/-- All m distinct m-th roots of unity, with their common characteristic polynomial. -/
theorem center_nodes {m : ℕ} (hm : 0 < m) :
    ∃ z : Fin m → ℂ, Function.Injective z ∧ (∀ i, ‖z i‖ = 1) ∧
      (∏ i, (X - C (z i))) = X ^ m - 1 := by
  classical
  let P : ℂ[X] := X ^ m - C 1
  have hmo : P.Monic := monic_X_pow_sub_C _ hm.ne'
  have hd : P.natDegree = m := natDegree_X_pow_sub_C
  have hsp : P.Splits (RingHom.id ℂ) := IsAlgClosed.splits _
  have hnd : P.roots.Nodup :=
    nodup_roots (separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero)
  let s := P.roots.toFinset
  have hc : s.card = m := (Multiset.toFinset_card_of_nodup hnd).trans
    ((splits_iff_card_roots.mp hsp).trans hd)
  let e : Fin m ≃ ↥s := (s.equivFinOfCardEq hc).symm
  let z : Fin m → ℂ := fun i => (e i).val
  refine ⟨z, fun i j hij => e.injective (Subtype.ext hij), ?_, ?_⟩
  · intro i
    have hi : P.IsRoot (z i) := (mem_roots hmo.ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property)
    have hp : (z i)^m = 1 := sub_eq_zero.mp (by simpa [P, Polynomial.IsRoot] using hi)
    have hq : ‖z i‖ ^ m = (1:ℝ) ^ m := by simpa using congrArg norm hp
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp hq
  · change (∏ i, (fun x : s => X - C (x : ℂ)) (e i)) = _
    trans ∏ r ∈ s, (X - C r)
    · exact (e.prod_comp (fun x : s => X - C (x : ℂ))).trans (Finset.prod_coe_sort s (fun r : ℂ => (X : ℂ[X]) - C r))
    have hprod := eq_prod_roots_of_monic_of_splits_id hmo hsp
    change (s.val.map _).prod = _
    rw [show s.val = P.roots from (Multiset.toFinset_val _).trans hnd.dedup]
    simpa [P] using hprod.symm

/-- The center upper bound for the actual polynomial, without a splitting premise. -/
theorem center_bound {m : ℕ} (hm : 0 < m) (t : ℝ) (ht : 0 < t)
    (z : Fin m → ℂ) (u : Fin m → ℝ) (hz : ∀ i, ‖z i‖ ≤ 1) (hn : t + ∑ i, u i = 1) :
    ∃ w, (numerator 0 t z u).IsRoot w ∧ ‖w‖ ≤ t ^ (1 / (m : ℝ)) :=
  by simpa using product_distance_bound hm 0 t ht z u hz hn

/-- Equal positive masses on the m-th roots of unity attain the center bound exactly. -/
theorem center_attainment {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∃ (z : Fin m → ℂ) (u : Fin m → ℝ), Function.Injective z ∧ (∀ i, z i ≠ 0) ∧
      (∀ i, ‖z i‖ ≤ 1) ∧ (∀ i, 0 < u i) ∧ t + ∑ i, u i = 1 ∧
      (∃ w, (numerator 0 t z u).IsRoot w) ∧
      ∀ w, (numerator 0 t z u).IsRoot w → ‖w‖ = t ^ (1 / (m : ℝ)) := by
  classical
  obtain ⟨z, hz, hnorm, hf⟩ := center_nodes hm
  let u : Fin m → ℝ := fun _ => (1-t)/m
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  have hs : t + ∑ i, u i = 1 := by
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hpos.ne']
    ring
  have heq := center_witness_numerator hm t z hf
  have hb := center_bound hm t ht z u (fun i => (hnorm i).le) hs
  refine ⟨z,u,hz,fun i h => ?_,fun i => (hnorm i).le,fun i => div_pos (sub_pos.mpr ht1) hpos,
    hs, ⟨hb.choose,hb.choose_spec.1⟩, ?_⟩
  · simpa [h] using hnorm i
  · intro w hw
    change (numerator 0 t z (fun _ => (1-t)/m)).IsRoot w at hw
    rw [heq] at hw
    have hw' : w^m = (t:ℂ) := sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hw)
    have hpow : ‖w‖^m = t := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using congrArg norm hw'
    exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_pos_of_pos ht _).le hm.ne').mp
      (hpow.trans (center_rpow_pow hm.ne' ht.le).symm)

end WeightedRadius

end
end

/-! ## InteriorGeometry -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- Leftmost point of the pseudohyperbolic ball with real center and radius. -/
def interiorTip (x q : ℝ) : ℝ := (x-q)/(1-x*q)

private lemma norm_diff_real (v : ℂ) (s : ℝ) :
    ‖(s:ℂ)-v‖^2 = (s-v.re)^2 + v.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

private lemma norm_one_real_mul (v : ℂ) (s : ℝ) :
    ‖1-(s:ℂ)*v‖^2 = (1-s*v.re)^2 + (s*v.im)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- In this pseudohyperbolic ball there is a unique farthest point from r. -/
theorem interior_disk_farthest {r x q : ℝ} (hx : 0 < x) (hxr : x < r) (hr : r < 1)
    (hq : 0 < q) (hq1 : q < 1) (w : ℂ)
    (hw : ‖(x:ℂ)-w‖ ≤ q*‖1-(x:ℂ)*w‖) :
    ‖(r:ℂ)-w‖ ≤ r-interiorTip x q ∧
    (‖(r:ℂ)-w‖ = r-interiorTip x q → w = (interiorTip x q : ℂ)) := by
  let b := interiorTip x q
  let K := 1-(x*q)^2
  let J := q*(1-x^2)
  have hx1 : x<1 := hxr.trans hr
  have hxq : x*q<1 := (mul_lt_mul_of_pos_left hq1 hx).trans_le (by linarith)
  have hK : 0<K := by dsimp [K]; nlinarith [mul_pos (by linarith : 0<1-x*q) (by positivity : 0<1+x*q)]
  have hJ : 0<J := by
    apply mul_pos hq
    nlinarith [mul_pos (by linarith : 0<1-x) (by linarith : 0<1+x)]
  have hb : (1-x*q)*b-(x-q)=0 := by
    change (1-x*q)*((x-q)/(1-x*q))-(x-q)=0
    rw [mul_div_cancel₀ _ (sub_pos.mpr hxq).ne', sub_self]
  have h0 : K*b^2-2*x*(1-q^2)*b+x^2-q^2=0 := by
    dsimp [K]; linear_combination ((1+x*q)*b-(x+q))*hb
  have h1 : K*b-x*(1-q^2) = -J := by
    dsimp [K,J]; linear_combination (1+x*q)*hb
  have hx2 : 0 < 1-x^2 := by nlinarith [mul_pos (by linarith : 0<1-x) (by linarith : 0<1+x)]
  have hdiff : 0 < K*(r-b)-J := by
    have Id : K*(r-b)-J = K*(r-x)+q^2*x*(1-x^2) := by
      calc
        _ = K*r-x*(1-q^2) := by linarith only [h1]
        _ = _ := by dsimp [K]; ring
    rw [Id]
    exact add_pos (mul_pos hK (sub_pos.mpr hxr)) (mul_pos (mul_pos (sq_pos_of_pos hq) hx) hx2)
  have hrb : 0 < r-b := by
    exact pos_of_mul_pos_right (hJ.trans (sub_pos.mp hdiff)) hK.le
  let d := w.re-b
  let A := d^2+w.im^2
  have hA : 0≤A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh : ‖(x:ℂ)-w‖^2 ≤ (q * ‖1-(x:ℂ)*w‖)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hw) (add_nonneg (norm_nonneg ((x:ℂ)-w))
      (mul_nonneg hq.le (norm_nonneg (1-(x:ℂ)*w))))]
  rw [mul_pow,norm_diff_real,norm_one_real_mul] at hh
  have red : K*A ≤ 2*J*d := by
    have id : K*A-2*J*d = (x-w.re)^2+w.im^2-q^2*((1-x*w.re)^2+(x*w.im)^2) := by
      dsimp only [A,d]
      dsimp only [K] at h0 h1 ⊢
      linear_combination (-2*w.re+2*b)*h1 - h0
    linarith
  have hd : 0 ≤ d := by
    exact nonneg_of_mul_nonneg_right ((mul_nonneg hK.le hA).trans red) (by linarith : 0<2*J)
  have hA' : A ≤ 2*(r-b)*d := by
    apply le_of_mul_le_mul_left _ hK
    nlinarith only [red, mul_nonneg hdiff.le hd]
  have hnorm : ‖(r:ℂ)-w‖^2 = (r-b)^2+A-2*(r-b)*d := by
    rw [norm_diff_real]; dsimp [A,d]; ring
  refine ⟨?_, ?_⟩
  · change ‖(r:ℂ)-w‖ ≤ r-b
    nlinarith only [hnorm,hA',hrb,norm_nonneg ((r:ℂ)-w)]
  · change ‖(r:ℂ)-w‖ = r-b → w = (b:ℂ)
    intro eq
    rw [eq] at hnorm
    have hd0 : d = 0 := by
      rcases hd.eq_or_lt with hz | hpos
      · exact hz.symm
      have pos := mul_pos hdiff hpos
      have eqA : A = 2*(r-b)*d := by linarith only [hnorm]
      rw [eqA] at red
      exfalso
      nlinarith only [red,pos]
    have hv : w.im = 0 := by
      dsimp only [A] at hA'
      rw [hd0] at hA'
      nlinarith
    apply Complex.ext
    · change w.re=b
      exact sub_eq_zero.mp hd0
    · simpa using hv

/-- Stable radical expression for the smaller root of the reciprocal parameter quadratic. -/
def interiorAnchor (r t : ℝ) : ℝ :=
  let B := 1+r^2+t*(1-r^2)
  2*r/(B+Real.sqrt (B^2-4*r^2))

/-- Product bound at the distinguished pseudohyperbolic center. -/
def interiorLevel (r x : ℝ) : ℝ := (r-x)/(x*(1-r*x))

/-- The radical gives a root between zero and the mark, with a level in (0,1). -/
theorem interior_anchor_parameters {r t : ℝ} (hr : 0<r) (hr1 : r<1) (ht : 0<t)
    (ht1 : t<1) :
    let x := interiorAnchor r t
    0 < x ∧ x < r ∧ (x-r)*(1-r*x)+t*x*(1-r^2)=0 ∧
      0 < interiorLevel r x ∧ interiorLevel r x < 1 := by
  let B := 1+r^2+t*(1-r^2)
  let y := Real.sqrt (B^2-4*r^2)
  have hg : 0<1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr1) (by linarith : 0<1+r)]
  have hB0 : 2*r<B := by dsimp [B]; nlinarith [sq_nonneg (1-r),mul_pos ht hg]
  have hB : B<2 := by dsimp [B]; nlinarith [mul_pos (sub_pos.mpr ht1) hg]
  have hD : 0<B^2-4*r^2 := by nlinarith [mul_pos (sub_pos.mpr hB0) (by linarith : 0<B+2*r)]
  have hy : y^2=B^2-4*r^2 := Real.sq_sqrt hD.le
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hden2 : 2<B+y := by
    have hh : (2-B)^2 < y^2 := by dsimp only [B] at hy ⊢; nlinarith [mul_pos ht hg]
    nlinarith only [hh,hy0,sq_nonneg (2-B-y),hB]
  have hden : 0<B+y := by linarith
  let x := interiorAnchor r t
  have hxdef : x=2*r/(B+y) := rfl
  have hx : 0<x := hxdef ▸ div_pos (by linarith) hden
  have hxr : x < r := by
    rw [hxdef, div_lt_iff₀ hden]
    nlinarith [mul_pos hr (sub_pos.mpr hden2)]
  have heq : r*x^2-B*x+r=0 := by
    have hl : x*(B+y)=2*r := (eq_div_iff hden.ne').mp hxdef
    apply mul_right_cancel₀ (pow_ne_zero 2 hden.ne')
    linear_combination (r*x*(B+y)+2*r^2-B*(B+y))*hl + r*hy
  have hpoly : (x-r)*(1-r*x)+t*x*(1-r^2)=0 := by
    dsimp only [B] at heq; linear_combination -heq
  have hgap : 0 < 1-r*x := sub_pos.mpr ((mul_lt_mul_of_pos_left (hxr.trans hr1) hr).trans_le (by linarith))
  have hden' := mul_pos hx hgap
  have hlev : 0 < interiorLevel r x := div_pos (sub_pos.mpr hxr) hden'
  refine ⟨hx,hxr,hpoly,hlev,?_⟩
  change (r-x)/(x*(1-r*x)) < 1
  rw [div_lt_one hden']
  nlinarith only [heq,mul_pos (sub_pos.mpr hB) hx]

private lemma prod_nonneg_aux {α : Type*} (s : Multiset α) (g : α → ℝ) (hg : ∀w, 0≤g w) :
    0 ≤ (s.map g).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s IH =>
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact mul_nonneg (hg a) IH

private theorem strict_prod_factors (s : Multiset ℂ) (f g : ℂ → ℝ)
    (hg : ∀ w, 0 ≤ g w) (hall : ∀ w ∈ s, g w < f w) (hs : s ≠ 0) :
    (s.map g).prod < (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => exact False.elim (hs rfl)
  | cons a s ih =>
    have ha := hall a (by simp)
    by_cases he : s=0
    · simpa [he] using ha
    · have hh := ih (fun w hw => hall w (Multiset.mem_cons_of_mem hw)) he
      simp only [Multiset.map_cons,Multiset.prod_cons]
      have hsg := prod_nonneg_aux s g hg
      calc
        _ ≤ f a * (s.map g).prod := mul_le_mul_of_nonneg_right ha.le hsg
        _ < _ := mul_lt_mul_of_pos_left hh ((hg a).trans_lt ha)

private lemma root_factor_evaluation_bound {m : ℕ} {x q : ℝ} (hx : 0<x)
    (P : ℂ[X]) (hP : P.Monic) (hdeg : P.natDegree=m)
    (bound : ‖P.eval (x:ℂ)‖ ≤ q^m * ‖(x:ℂ)^m * P.eval ((x:ℂ)⁻¹)‖) :
    (P.roots.map (fun w => ‖(x:ℂ)-w‖)).prod ≤
      (P.roots.map (fun w => q*‖1-(x:ℂ)*w‖)).prod := by
  classical
  have hsplit : P.Splits (RingHom.id ℂ) := IsAlgClosed.splits _
  have hc : P.roots.card = m := (splits_iff_card_roots.mp hsplit).trans hdeg
  have xne : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hev (v : ℂ) : P.eval v = (P.roots.map fun w => v-w).prod := by
    conv_lhs => rw [eq_prod_roots_of_monic_of_splits_id hP hsplit]
    simp [eval_multiset_prod,Multiset.map_map]
  have nh (s : Multiset ℂ) : ‖s.prod‖=(s.map fun w => ‖w‖).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have reval : (x:ℂ)^m * P.eval ((x:ℂ)⁻¹) = (P.roots.map fun w => 1-(x:ℂ)*w).prod := by
    rw [hev, ← hc]
    have e (w : ℂ) : 1-(x:ℂ)*w=(x:ℂ)*((x:ℂ)⁻¹-w) := by rw [mul_sub,mul_inv_cancel₀ xne]
    simp_rw [e,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate]
  rw [reval,hev,nh,nh] at bound
  simp only [Multiset.map_map,Function.comp_def] at bound
  simpa only [Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,hc] using bound

/-- A single evaluation of a monic polynomial and its reciprocal gives the needed
    nearest-root estimate. This includes root multiplicities. -/
theorem interior_nearest_of_eval_bound {m : ℕ} (hm : 0<m) {r x q : ℝ}
    (hx : 0<x) (hxr : x<r) (hr : r<1) (hq : 0<q) (hq1 : q<1)
    (P : ℂ[X]) (hP : P.Monic) (hdeg : P.natDegree=m)
    (bound : ‖P.eval (x:ℂ)‖ ≤ q^m * ‖(x:ℂ)^m * P.eval ((x:ℂ)⁻¹)‖) :
    ∃ w, P.IsRoot w ∧ ‖(r:ℂ)-w‖ ≤ r-interiorTip x q := by
  classical
  have hsplit : P.Splits (RingHom.id ℂ) := IsAlgClosed.splits _
  have hc : P.roots.card = m := (splits_iff_card_roots.mp hsplit).trans hdeg
  have hne : P.roots ≠ 0 := by intro he; rw [he] at hc; simp at hc; omega
  have bound' := root_factor_evaluation_bound hx P hP hdeg bound
  by_contra! bad
  have big := strict_prod_factors P.roots (fun w => ‖(x:ℂ)-w‖) (fun w => q*‖1-(x:ℂ)*w‖)
    (fun w => mul_nonneg hq.le (norm_nonneg _)) (fun w hw => ?_) hne
  · exact (not_lt_of_ge bound') big
  · apply lt_of_not_ge
    intro test
    exact (not_le_of_gt (bad w ((mem_roots hP.ne_zero).mp hw)))
      (interior_disk_farthest hx hxr hr hq hq1 w test).1

/-- The unique leftmost point is an interior point of the unit interval, and its
    defining cross-ratio makes the extremal denominator divisible by the quadratic. -/
theorem interior_tip_parameters {m : ℕ} (hm : 0<m) {r t : ℝ} (hr : 0<r) (hr1 : r<1)
    (ht : 0<t) (ht1 : t<1) :
    let x := interiorAnchor r t
    let q := (interiorLevel r x)^(1/(m:ℝ))
    let b := interiorTip x q
    0<q ∧ q<1 ∧ -1<b ∧ b<x ∧ x*(1-r*x)*(x-b)^m=(r-x)*(1-b*x)^m := by
  obtain ⟨hx,hxr,_,hC,hC1⟩ := interior_anchor_parameters hr hr1 ht ht1
  let x := interiorAnchor r t
  let C := interiorLevel r x
  let q := C^(1/(m:ℝ))
  let b := interiorTip x q
  change 0<q ∧ q<1 ∧ -1<b ∧ b<x ∧ x*(1-r*x)*(x-b)^m=(r-x)*(1-b*x)^m
  have hq : 0<q := Real.rpow_pos_of_pos hC _
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hq1 : q<1 := Real.rpow_lt_one hC.le hC1 (by positivity)
  have hx1 : x<1 := hxr.trans hr1
  have hxq : 0<1-x*q := sub_pos.mpr ((mul_lt_mul_of_pos_left hq1 hx).trans_le (by linarith))
  have hbx : b<x := by
    change (x-q)/(1-x*q)<x
    rw [div_lt_iff₀ hxq]
    nlinarith [mul_pos hq (show 0<1-x^2 by nlinarith [mul_pos (sub_pos.mpr hx1) (by linarith : 0<1+x)])]
  have hbm : -1<b := by
    change -1<(x-q)/(1-x*q)
    rw [lt_div_iff₀ hxq]
    nlinarith [mul_pos (sub_pos.mpr hq1) (by linarith : 0<1+x)]
  have hc : x-b=q*(1-b*x) := by
    dsimp [b,interiorTip]; field_simp [hxq.ne']; ring
  have hlev : x*(1-r*x)*C=r-x := by
    change x*(1-r*x)*((r-x)/(x*(1-r*x)))=r-x
    have hp : 0<1-r*x := sub_pos.mpr ((mul_lt_mul_of_pos_left hx1 hr).trans_le (by linarith))
    exact mul_div_cancel₀ _ (mul_ne_zero hx.ne' hp.ne')
  exact ⟨hq,hq1,hbm,hbx,by rw [hc,mul_pow,← mul_assoc,show q^m=C from center_rpow_pow hm.ne' hC.le,hlev]⟩

/-- Scalar identities relating the level bound to the coefficients of the weighted numerator. -/
theorem interior_level_equations {r t : ℝ} (hr : 0<r) (hr1 : r<1) (ht : 0<t)
    (ht1 : t<1) :
    let x := interiorAnchor r t
    let C := interiorLevel r x
    C*x*(1-r*x)=r-x ∧ C*(t+(1-r*x)*(1-t))=t := by
  obtain ⟨hx,hxr,hl,_,_⟩ := interior_anchor_parameters hr hr1 ht ht1
  let x := interiorAnchor r t
  let C := interiorLevel r x
  change C*x*(1-r*x)=r-x ∧ C*(t+(1-r*x)*(1-t))=t
  have hp : 0<1-r*x := sub_pos.mpr ((mul_lt_mul_of_pos_left (hxr.trans hr1) hr).trans_le (by linarith))
  have he : C*(x*(1-r*x))=r-x := by
    change ((r-x)/(x*(1-r*x)))*(x*(1-r*x))=r-x
    exact div_mul_cancel₀ _ (mul_ne_zero hx.ne' hp.ne')
  refine ⟨by rwa [mul_assoc], ?_⟩
  apply mul_right_cancel₀ (mul_ne_zero hx.ne' hp.ne')
  calc
    C*(t+(1-r*x)*(1-t))*(x*(1-r*x)) = (C*(x*(1-r*x)))*(t+(1-r*x)*(1-t)) := by ring
    _ = (r-x)*(t+(1-r*x)*(1-t)) := by rw [he]
    _ = t*(x*(1-r*x)) := by
      change (x-r)*(1-r*x)+t*x*(1-r^2)=0 at hl
      linear_combination -hl

private lemma prod_bounds (s : Multiset ℂ) (f g : ℂ → ℝ) (hn : ∀ w, 0≤g w)
    (hd : ∀ w ∈ s, g w ≤ f w) (hp : ∀ w ∈ s, 0 < f w) :
    0 < (s.map f).prod ∧ (s.map g).prod ≤ (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h := ih (fun w hw => hd w (Multiset.mem_cons_of_mem hw))
      (fun w hw => hp w (Multiset.mem_cons_of_mem hw))
    simp only [Multiset.map_cons,Multiset.prod_cons]
    exact ⟨mul_pos (hp a (by simp)) h.1,
      mul_le_mul (hd a (by simp)) h.2 (prod_nonneg_aux s g hn) (hp a (by simp)).le⟩

/-- Equality in the geometric bound forces all roots of the actual polynomial
    to coincide at the left endpoint of the pseudohyperbolic disk. -/
theorem interior_confluent_of_eval_bound {m : ℕ} {r x q : ℝ}
    (hx : 0<x) (hxr : x<r) (hr : r<1) (hq : 0<q) (hq1 : q<1)
    (P : ℂ[X]) (hP : P.Monic) (hdeg : P.natDegree=m)
    (bound : ‖P.eval (x:ℂ)‖ ≤ q^m * ‖(x:ℂ)^m * P.eval ((x:ℂ)⁻¹)‖)
    (hfar : ∀w, P.IsRoot w → r-interiorTip x q ≤ ‖(r:ℂ)-w‖) :
    P=(X-C (interiorTip x q : ℂ))^m := by
  classical
  let b := interiorTip x q
  let f (w : ℂ) := ‖(x:ℂ)-w‖
  let g (w : ℂ) := q*‖1-(x:ℂ)*w‖
  have hx1 := hxr.trans hr
  have hxq : 0<1-x*q := sub_pos.mpr ((mul_lt_mul_of_pos_left hq1 hx).trans_le (by linarith))
  have hbx : b<x := by
    change (x-q)/(1-x*q)<x
    rw [div_lt_iff₀ hxq]
    nlinarith [mul_pos hq (show 0<1-x^2 by nlinarith [mul_pos (sub_pos.mpr hx1) (by linarith : 0<1+x)])]
  have hch : (x:ℂ)-(b:ℂ)=(q:ℂ)*(1-(x:ℂ)*b) := by
    have hh : x-b=q*(1-x*b) := by dsimp [b,interiorTip]; field_simp [hxq.ne']; ring
    exact_mod_cast hh
  have htip : f (b:ℂ)=g (b:ℂ) := by
    dsimp [f,g]
    rw [hch,norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have near (w) (hw : w ∈ P.roots) (h : f w ≤ g w) : w=(b:ℂ) := by
    have hD := interior_disk_farthest hx hxr hr hq hq1 w h
    exact hD.2 (le_antisymm hD.1 (hfar w (isRoot_of_mem_roots hw)))
  have hd (w) (hw : w ∈ P.roots) : g w ≤ f w := by
    apply le_of_not_gt
    intro h
    exact h.ne (by simpa only [near w hw h.le] using htip)
  have hp (w) (hw : w ∈ P.roots) : 0<f w := by
    have hne : (x:ℂ)-w ≠ 0 := by
      intro eq
      have e := (sub_eq_zero.mp eq).symm
      have hh := hfar w (isRoot_of_mem_roots hw)
      rw [e, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hxr)] at hh
      change r-b ≤ r-x at hh
      linarith
    exact norm_pos_iff.mpr hne
  have hn (w) : 0≤g w := mul_nonneg hq.le (norm_nonneg _)
  have bprod := root_factor_evaluation_bound hx P hP hdeg bound
  change (P.roots.map f).prod ≤ (P.roots.map g).prod at bprod
  have singleton (w) (hw : w∈P.roots) : w=(b:ℂ) := by
    apply near w hw
    apply le_of_not_gt
    intro strict
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hw
    have sub (v) (hv : v∈s) : v∈P.roots := hs ▸ Multiset.mem_cons_of_mem hv
    have hb := prod_bounds s f g hn (fun v hv => hd v (sub v hv)) (fun v hv => hp v (sub v hv))
    rw [hs] at bprod
    simp only [Multiset.map_cons,Multiset.prod_cons] at bprod
    exact (not_lt_of_ge bprod)
      ((mul_le_mul_of_nonneg_left hb.2 (hn w)).trans_lt (mul_lt_mul_of_pos_right strict hb.1))
  have hsplit := IsAlgClosed.splits P
  have hcard := (splits_iff_card_roots.mp hsplit).trans hdeg
  have rep := Multiset.eq_replicate_card.mpr singleton
  rw [hcard] at rep
  calc
    P=(P.roots.map fun w => X-C w).prod := eq_prod_roots_of_monic_of_splits_id hP hsplit
    _ = _ := by rw [rep]; simp [b]

end WeightedRadius

end
end

/-! ## InteriorProduct -/

section

open Polynomial
open scoped BigOperators Polynomial ComplexConjugate
noncomputable section
namespace WeightedRadius
namespace InteriorProof

def cofactor {R : Type*} [CommSemiring R] {m : ℕ} (v d : Fin m → R) (i : Fin m) : R :=
  ∏ j, if j = i then d i else v j

theorem cofactor_eq {R : Type*} [CommSemiring R] {m : ℕ}
    (v d : Fin m → R) (i : Fin m) :
    cofactor v d i = d i * ∏ j ∈ Finset.univ.erase i, v j := by
  classical
  unfold cofactor
  rw [← Finset.univ.mul_prod_erase _ (Finset.mem_univ i)]
  simp only
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [(Finset.mem_erase.mp hj).1]

def mix {R : Type*} [CommSemiring R] {m : ℕ}
    (T S : R) (u v d : Fin m → R) : R :=
  T * ∏ i, v i + S * ∑ i, u i * cofactor v d i

def affine (a b : ℂ) : ℂ[X] := C a + C b * X

private lemma affine_degree (a b : ℂ) : (affine a b).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

theorem mixed_affine {m : ℕ} (T S : ℂ) (u a b e f : Fin m → ℂ) :
    let P := mix (C T) (C S) (fun i => C (u i)) (fun i => affine (a i) (b i))
      (fun i => affine (e i) (f i))
    (∀ v : ℂ, P.eval v = mix T S u (fun i => a i+b i*v) (fun i => e i+f i*v)) ∧
    P.natDegree ≤ m ∧ P.coeff m = mix T S u b f := by
  classical
  dsimp only
  have deg (g : Fin m → ℂ[X]) (h : ∀ j, (g j).natDegree ≤ 1) :
      (∏ j, g j).natDegree ≤ m := by
    refine (natDegree_prod_le ..).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  have co (g : Fin m → ℂ[X]) (h : ∀ j, (g j).natDegree ≤ 1) :
      (∏ j, g j).coeff m = ∏ j, (g j).coeff 1 := by
    simpa using coeff_prod_of_natDegree_le (s := Finset.univ) g 1 (fun j _ => h j)
  constructor
  · intro z
    simp only [mix, cofactor, eval_add, eval_mul, eval_C, eval_prod, eval_finset_sum, apply_ite,
      affine, eval_X]
  constructor
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (deg _ (fun _ => affine_degree _ _))
    · apply (natDegree_C_mul_le _ _).trans
      apply natDegree_sum_le_of_forall_le
      intro i _
      apply (natDegree_C_mul_le _ _).trans
      apply deg
      intro j
      split <;> apply affine_degree
  · simp only [mix, coeff_add, coeff_C_mul, finset_sum_coeff, cofactor, co _ (fun _ => affine_degree _ _)]
    congr 1
    · simp [affine]
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [co _ (fun j => by split <;> apply affine_degree)]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      split <;> simp [affine]

theorem mobius_disk (z b : ℂ) (hz : ‖z‖ < 1) (hb : ‖b‖ ≤ 1) :
    1 + conj b*z ≠ 0 ∧ ‖(z+b)/(1+conj b*z)‖ ≤ 1 := by
  have hlt : ‖conj b*z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (norm_nonneg z)]
  have hn : 1+conj b*z ≠ 0 := by
    intro he
    have he' : conj b*z = -1 := by linear_combination he
    rw [he'] at hlt
    simp at hlt
  refine ⟨hn, ?_⟩
  rw [norm_div, div_le_one (norm_pos_iff.mpr hn)]
  have gap : ‖1+conj b*z‖^2 - ‖z+b‖^2 = (1-‖b‖^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hb' : 0 ≤ 1-‖b‖^2 := by nlinarith [sq_nonneg (1-‖b‖), mul_nonneg (sub_nonneg.mpr hb) (by positivity : 0 ≤ 1+‖b‖)]
  have hz' : 0 ≤ 1-‖z‖^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.le) (by positivity : 0 ≤ 1+‖z‖)]
  nlinarith [mul_nonneg hb' hz',norm_nonneg (1+conj b*z),norm_nonneg (z+b)]

theorem coeff_le_eval_zero {m : ℕ} {P : ℂ[X]} (hd : P.natDegree ≤ m)
    (hs : ∀ v : ℂ, ‖v‖ < 1 → P.eval v ≠ 0) : ‖P.coeff m‖ ≤ ‖P.eval 0‖ := by
  by_cases he : P.natDegree = m
  · rw [← he, ← leadingCoeff]
    have hprod (s : Multiset ℂ) (h : ∀ a ∈ s, 1 ≤ ‖a‖) : 1 ≤ ‖(s.map fun a => (0:ℂ)-a).prod‖ := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul,zero_sub,norm_neg]
        exact one_le_mul_of_one_le_of_one_le (h a (by simp)) (by simpa using ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))
    rw [eval_eq_prod_roots_sub_of_splits_id (IsAlgClosed.splits _) 0, norm_mul]
    apply le_mul_of_one_le_right (norm_nonneg _)
    apply hprod
    intro a ha
    exact le_of_not_gt (fun h => hs a h (isRoot_of_mem_roots ha))
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hd he),norm_zero]
    exact norm_nonneg _

theorem mix_nz {m : ℕ} (t s : ℝ) (u : Fin m → ℝ) (v d : Fin m → ℂ)
    (ht : 0 < t) (hs : 0 < s) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, v i ≠ 0) (hRe : ∀ i, 0 ≤ (d i/v i).re) :
    mix (t:ℂ) (s:ℂ) (fun i => (u i:ℂ)) v d ≠ 0 := by
  classical
  have h (i : Fin m) :
      cofactor v d i = d i / v i * ∏ j, v j := by
    rw [cofactor_eq, ← Finset.univ.mul_prod_erase v (Finset.mem_univ i)]
    rw [← mul_assoc, div_mul_cancel₀ _ (hv i)]
  unfold mix
  rw [show (∑ i, (u i:ℂ) * cofactor v d i) = (∑ i, (u i:ℂ) * (d i / v i)) * ∏ j, v j by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [h]; ring, ← mul_assoc, ← add_mul]
  apply mul_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hv i))
  intro he
  have hre := congrArg Complex.re he
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_sum, Complex.zero_re] at hre
  have hn : 0 ≤ ∑ i, u i * (d i/v i).re := Finset.sum_nonneg (fun i _ => mul_nonneg (hu _) (hRe _))
  nlinarith [mul_nonneg hs.le hn]

theorem scaled_eval {m : ℕ} (r x t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ) (hx : x ≠ 0) :
    (x:ℂ)^m * (numerator (r:ℂ) t z u).eval ((x:ℂ)⁻¹) =
    mix (t:ℂ) (1-(r:ℂ)*(x:ℂ)) (fun i => (u i:ℂ)) (fun i => 1-(x:ℂ)*z i) (fun _ => 1) := by
  classical
  have nx : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have hi (j : Fin m) : 1-(x:ℂ)*z j = (x:ℂ)*((x:ℂ)⁻¹ - z j) := by field_simp
  have h1 : (1:ℂ) = (x:ℂ)*(x:ℂ)⁻¹ := by field_simp
  have h2 : 1-(r:ℂ)*x = (x:ℂ)*((x:ℂ)⁻¹-r) := by rw [mul_sub, mul_inv_cancel₀ nx, mul_comm (x:ℂ) (r:ℂ)]
  simp only [numerator, eval_add, eval_mul, eval_prod, eval_sub, eval_X, eval_C, eval_finset_sum,
    mix, cofactor_eq, one_mul, hi, Finset.prod_mul_distrib,Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _), h2]
  rw [mul_add]
  congr 1
  · ring
  · simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hm : m-1+1 = m := by have := i.isLt; omega
    have hh : (x:ℂ)^m = (x:ℂ)^(m-1)*x := by rw [← pow_succ, hm]
    rw [hh]; ring

theorem reflected_top {m : ℕ} (r x C₀ t s : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (hn : t + ∑ i, u i = 1) (he : C₀*x*s = r-x) (he' : C₀*(t+s*(1-t))=t) :
    (numerator (r:ℂ) t z u).eval (x:ℂ) = (C₀:ℂ)*(-1)^m*
      conj (mix (t:ℂ) (s:ℂ) (fun i => (u i:ℂ)) (fun i => conj (z i)-(x:ℂ)) (fun i => conj (z i))) := by
  have normu : (∑ i, (u i:ℂ)) = 1-(t:ℂ) := by exact_mod_cast (show ∑ i, u i = 1-t by linarith only [hn])
  have ca : (C₀:ℂ)*(x:ℂ)*(s:ℂ) = (r:ℂ)-(x:ℂ) := by exact_mod_cast he
  have cb : (C₀:ℂ)*((t:ℂ)+(s:ℂ)*(1-(t:ℂ)))=(t:ℂ) := by exact_mod_cast he'
  let q (i : Fin m) := (x:ℂ)-z i
  have pref (i : Fin m) : z i * (∏ j ∈ Finset.univ.erase i, q j) =
      (x:ℂ) * (∏ j ∈ Finset.univ.erase i, q j) - ∏ j, q j := by
    rw [← Finset.univ.mul_prod_erase q (Finset.mem_univ i)]
    dsimp [q]; ring
  have prodn (S : Finset (Fin m)) : ∏ j ∈ S, (z j-(x:ℂ)) = (-1)^S.card * ∏ j ∈ S, q j := by
    calc
      _ = ∏ j ∈ S, (-1:ℂ)*q j := by
        apply Finset.prod_congr rfl; intro j _; dsimp [q]; ring
      _ = _ := by
        simp only [Finset.prod_mul_distrib,Finset.prod_const]
  have hsign : (-1:ℂ)^m * (-1)^m = 1 := by rw [← mul_pow]; norm_num
  have hterm (i : Fin m) : (-1:ℂ)^m * ((u i:ℂ) * (z i * ∏ j ∈ Finset.univ.erase i, (z j-(x:ℂ)))) =
      -(u i:ℂ)*((x:ℂ)*(∏ j ∈ Finset.univ.erase i, q j) - ∏ j, q j) := by
    rw [← pref,prodn]
    have hm : m-1+1=m := by have := i.isLt; omega
    have hsign' : (-1:ℂ)^m * (-1)^(m-1) = -1 := by
      nth_rw 1 [← hm]
      rw [pow_succ]
      have hdub : (-1:ℂ)^(m-1)*(-1)^(m-1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination -hdub
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
    linear_combination (u i:ℂ) * z i * (∏ j ∈ Finset.univ.erase i, q j) * hsign'
  simp only [mix,cofactor_eq,map_add,map_mul,map_sum,map_prod,Complex.conj_ofReal,
    map_sub,Complex.conj_conj,numerator,eval_add,eval_mul,eval_prod,eval_sub,eval_X,eval_C,eval_finset_sum]
  change (t:ℂ)*(∏ i, q i)+((x:ℂ)-r)*(∑ i, (u i:ℂ)*∏ j ∈ Finset.univ.erase i, q j) = _
  rw [prodn,Finset.card_univ,Fintype.card_fin]
  let F := ∏ j, q j
  let H := ∑ i, (u i:ℂ)*∏ j ∈ Finset.univ.erase i,q j
  have HH : (-1:ℂ)^m * (∑ i, (u i:ℂ) * (z i * ∏ j ∈ Finset.univ.erase i,(z j-(x:ℂ)))) =
      (1-t:ℂ)*F-(x:ℂ)*H := by
    calc
      _ = ∑ i, ((u i:ℂ)*F-(x:ℂ)*((u i:ℂ)*∏ j ∈ Finset.univ.erase i,q j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hterm i]
        dsimp [F]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, normu, ← Finset.mul_sum]
  change (t:ℂ)*F+((x:ℂ)-r)*H=_
  linear_combination F * cb.symm - H * ca.symm + (C₀:ℂ)*(t:ℂ)*F * hsign.symm + (C₀:ℂ)*(s:ℂ)* HH.symm

end InteriorProof
open InteriorProof

/-- A bound on the reflected evaluation of the true numerator.  The two scalar
identities are the defining equations of the interior parameters. -/
theorem interior_product_evaluation_bound {m : ℕ} (r x C₀ t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (hx : 0 < x) (hxr : x < r) (hr : r < 1) (ht : 0 < t)
    (hu : ∀ i, 0 ≤ u i) (hn : t + ∑ i, u i = 1) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hC : 0 < C₀) (he : C₀*x*(1-r*x) = r-x) (he' : C₀*(t+(1-r*x)*(1-t))=t) :
    ‖(numerator (r:ℂ) t z u).eval (x:ℂ)‖ ≤ C₀ * ‖(x:ℂ)^m * (numerator (r:ℂ) t z u).eval ((x:ℂ)⁻¹)‖ := by
  classical
  let s := 1-r*x
  have hs : 0 < s := by dsimp [s]; nlinarith [mul_lt_mul_of_pos_right hr hx]
  let a (i : Fin m) := 1-(x:ℂ)*z i
  let b (i : Fin m) := conj (z i)-(x:ℂ)
  let u' (i : Fin m) : ℂ := u i
  let P := mix (C (t:ℂ)) (C (s:ℂ)) (fun i => C (u' i)) (fun i => affine (a i) (b i))
    (fun i => affine 1 (conj (z i)))
  obtain ⟨ev,de,co⟩ := mixed_affine (t:ℂ) (s:ℂ) u' a b (fun _ => 1) (fun i => conj (z i))
  have hnon (v : ℂ) (hv : ‖v‖ < 1) : P.eval v ≠ 0 := by
    rw [show P.eval v = _ from ev v]
    let d (i : Fin m) := 1+conj (z i)*v
    let g (i : Fin m) := (v+z i)/d i
    have hd (i : Fin m) : d i ≠ 0 := (mobius_disk v (z i) hv (hz i)).1
    have hg (i : Fin m) : ‖g i‖ ≤ 1 := (mobius_disk v (z i) hv (hz i)).2
    have hk (i : Fin m) : ‖(x:ℂ)*g i‖ < 1 := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
      nlinarith [mul_le_mul_of_nonneg_left (hg i) hx.le]
    have ht' (i : Fin m) : (x:ℂ)*g i ≠ 1 := by
      intro heq
      have hi := hk i
      simp [heq] at hi
    have half (i : Fin m) := inverse_re_half ((x:ℂ)*g i) (hk i).le (ht' i)
    have hfac (i : Fin m) : a i+b i*v = d i*(1-(x:ℂ)*g i) := by
      dsimp [g,a,b]
      field_simp [hd]
      dsimp [d]
      ring
    apply mix_nz t s u _ d ht hs hu
    · intro i
      rw [hfac]
      exact mul_ne_zero (hd i) (sub_ne_zero.mpr (ht' i).symm)
    · intro i
      rw [hfac]
      have heq : d i / (d i*(1-(x:ℂ)*g i)) = (1-(x:ℂ)*g i)⁻¹ := by
        field_simp [hd,sub_ne_zero.mpr (ht' i).symm]
      rw [heq]
      linarith [half i]
  have I := coeff_le_eval_zero (P:=P) de hnon
  have hk0 : P.eval 0 = (x:ℂ)^m * (numerator (r:ℂ) t z u).eval ((x:ℂ)⁻¹) := by
    rw [scaled_eval r x t z u hx.ne', show P.eval 0 = _ from ev 0]
    simp [a,u',s]
  rw [hk0] at I
  have link : (numerator (r:ℂ) t z u).eval (x:ℂ) = (C₀:ℂ)*(-1)^m*conj (P.coeff m) := by
    rw [show P.coeff m = _ from co]
    exact reflected_top r x C₀ t s z u hn he he'
  rw [link,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,Complex.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left I hC.le

end WeightedRadius

end
end

/-! ## Classification -/

section

noncomputable section
open Polynomial
open scoped BigOperators Polynomial

namespace WeightedRadius

/-- The prescribed distinct level nodes give every factor of the monic level polynomial. -/
private theorem complete_level_factorization {m : ℕ} (c : ℝ) (z : Fin m → ℂ)
    (hi : Function.Injective z) (ha : ∀ i, z i ≠ 1)
    (he : ∀ i, (polePoly m c).IsRoot (z i)) :
    polePoly m c = (X-C 1) * ∏ i, (X-C (z i)) := by
  classical
  let v : Option (Fin m) → ℂ := fun i => i.elim 1 z
  have hinj : Function.Injective v :=
    Option.injective_iff.mpr ⟨hi, fun ⟨j, hj⟩ => ha j hj⟩
  have roots (i : Option (Fin m)) : (polePoly m c).IsRoot (v i) := by
    cases i with
    | none => exact polePoly_one m c
    | some j => exact he j
  have hD : polePoly m c = ∏ i, (X-C (v i)) := by
    apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C v Finset.univ) (polePoly_monic m c)
    · exact Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj)
        (fun j => dvd_iff_isRoot.mpr (roots j))
    · rw [polePoly_natDegree, natDegree_finset_prod_X_sub_C_eq_card]
      simp
  simpa only [Fintype.prod_option, v, Option.elim_none, Option.elim_some] using hD

/-- An admissible configuration attains the boundary radius precisely when its complete
denominator is the level polynomial and each unmarked mass is its Clark mass.
The marked mass is fixed by the radius parameter. -/
theorem boundary_classification_iff {m : ℕ} (hm : 0 < m) {t : ℝ} {z : Fin m → ℂ}
    {u : Fin m → ℝ} (A : Admissible 1 t z u) :
    (∀ w : ℂ, (numerator 1 t z u).IsRoot w → radius m t ≤ ‖1 - w‖) ↔
      polePoly m (1-radius m t) = (X-C 1) * ∏ i, (X-C (z i)) ∧
      ∀ i, u i = clarkMass m (1-radius m t) (z i) := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  have hp : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => A.otherMass i) Finset.univ_nonempty
  have ht : t < 1 := by linarith [A.normalized]
  let c := 1-radius m t
  obtain ⟨hc₁, hc₂, htm⟩ := radius_parameters hm A.markedMass ht
  change -1 < c at hc₁
  change c < 1 at hc₂
  change clarkMass m c 1 = t at htm
  let F := (X-C (c:ℂ))^m
  have atNode (hD : polePoly m c = (X-C 1)*∏ i, (X-C (z i))) (i : Fin m) :
      (polePoly m c).IsRoot (z i) := by
    rw [hD]
    change ((X-C 1)*∏ j, (X-C (z j))).eval (z i) = 0
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (i := i) (Finset.mem_univ _)]
    · exact mul_zero _
    · simp
  have canonical (hD : polePoly m c = (X-C 1)*∏ i, (X-C (z i))) :
      F = numerator 1 t z (fun i => clarkMass m c (z i)) := by
    apply (residues_reconstruct (polePoly m c) F 1 t z _ A.distinct A.unmarked hD
      ((monic_X_sub_C _).pow m) (by simp [F, natDegree_pow]) ?_ ?_).1
    · have e := polePoly_residue m hc₁ hc₂ (polePoly_one m c)
      simpa [F, htm] using e
    · intro i
      simpa [F] using polePoly_residue m hc₁ hc₂ (atNode hD i)
  constructor
  · intro h
    obtain ⟨hunit, hnum⟩ := boundary_equality_power hm t z u A.markedMass A.otherMass
      A.normalized A.unmarked A.otherDisk h
    have hnum' : numerator 1 t z u = F := by simpa [F,c] using hnum
    have hlev := confluent_nodes_on_level t z u c hc₂.ne hunit hnum'
    have hD := complete_level_factorization c z A.distinct A.unmarked (fun i => by
      simpa [IsRoot] using sub_eq_zero.mpr (hlev i))
    refine ⟨hD, ?_⟩
    have hu := (masses_unique 1 t t z u _ A.distinct A.unmarked (hnum'.trans (canonical hD))).2
    exact fun i => congrFun hu i
  · rintro ⟨hD, hu⟩ w hw
    have he : u = fun i => clarkMass m c (z i) := funext hu
    rw [he, ← canonical hD] at hw
    have hpow : (w-(c:ℂ))^m = 0 := by simpa [IsRoot,F] using hw
    have hwc := sub_eq_zero.mp (pow_eq_zero hpow)
    rw [hwc]
    have hdist : (1:ℂ)-(c:ℂ) = (radius m t : ℂ) := by dsimp [c]; push_cast; ring
    rw [hdist, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (boundary_radius_pos hm A.markedMass)]

end WeightedRadius

end
end

/-! ## Exact -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- The explicit optimal boundary radius is attained by an admissible configuration. -/
theorem boundary_greatest {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    IsGreatest (nearestDistances m 1 t) (radius m t) := by
  apply isGreatest_nearestDistances
  · exact fun z u h => boundary_upper hm t z u ht h.otherMass h.normalized h.unmarked h.otherDisk
  · obtain ⟨z, u, hi, him, hu, hp, hn, heq⟩ := boundary_attainment hm ht ht1
    let c : ℂ := ((1 - radius m t : ℝ) : ℂ)
    have hconf : Admissible 1 t z u :=
      ⟨by simp, fun i => (hu i).le, hi, him, ht, hp, hn⟩
    have hr := boundary_radius_pos hm ht
    have habs : ‖(1 : ℂ) - c‖ = radius m t := by
      have he : (1 : ℂ) - c = (radius m t : ℂ) := by dsimp [c]; push_cast; ring
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    refine ⟨z, u, hconf, ⟨c, ?_, habs⟩, ?_⟩
    · rw [heq]
      simp [Polynomial.IsRoot, c, hm.ne']
    · intro w hw
      rw [heq] at hw
      have hpow : (w - c)^m = 0 := by simpa [Polynomial.IsRoot, c] using hw
      have hwc : w = c := sub_eq_zero.mp (pow_eq_zero hpow)
      rw [hwc, habs]

theorem envelope_boundary {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    envelope m 1 t = radius m t := (boundary_greatest hm ht ht1).csSup_eq

/-- The same optimal radius at every point of the unit circle. -/
theorem envelope_unit {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (a : ℂ) (ha : ‖a‖ = 1) :
    envelope m a t = radius m t := by
  simpa only [mul_one] using (envelope_rotation a 1 t ha).trans (envelope_boundary hm ht ht1)

/-- The geometric-mean bound at a marked central node is also attained. -/
theorem center_greatest {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    IsGreatest (nearestDistances m 0 t) (t ^ (1 / (m : ℝ))) := by
  apply isGreatest_nearestDistances
  · intro z u h
    simpa only [zero_sub, norm_neg] using center_bound hm t ht z u h.otherDisk h.normalized
  · obtain ⟨z, u, hi, him, hu, hp, hn, ⟨w, hw⟩, hall⟩ := center_attainment hm ht ht1
    refine ⟨z, u, ⟨by simp, hu, hi, him, ht, hp, hn⟩, ⟨w, hw, ?_⟩, ?_⟩
    · simpa using hall w hw
    · intro w hw
      simpa using (hall w hw).ge

theorem envelope_center {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    envelope m 0 t = t ^ (1 / (m : ℝ)) := (center_greatest hm ht ht1).csSup_eq

/-- Exactly the marked masses for which every boundary arrangement has a numerator
zero within one unit of the marked pole. -/
theorem boundary_unit_threshold {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∀ (z : Fin m → ℂ) (u : Fin m → ℝ), Admissible 1 t z u →
      ∃ w : ℂ, (numerator 1 t z u).IsRoot w ∧ ‖1 - w‖ ≤ 1) ↔ t ≤ 1 / ((m : ℝ) + 1) := by
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hd : 0 < 1 + ((m : ℝ) - 1) * t :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sub_nonneg.mpr hm1) ht.le)
  have hplus : 0 < (m : ℝ) + 1 := by linarith
  have he : radius m t ≤ 1 ↔ t ≤ 1 / ((m : ℝ) + 1) := by
    rw [radius, div_le_iff₀ hd, le_div_iff₀ hplus]
    constructor <;> intro h <;> linarith
  constructor
  · intro hall
    obtain ⟨z, u, H, _, hmin⟩ := (boundary_greatest hm ht ht1).1
    obtain ⟨w, hw, hdw⟩ := hall z u H
    exact he.mp ((hmin w hw).trans hdw)
  · intro htmax z u H
    obtain ⟨w, hw, hdw⟩ := boundary_upper hm t z u ht H.otherMass H.normalized H.unmarked H.otherDisk
    exact ⟨w, hw, hdw.trans (he.mpr htmax)⟩

end WeightedRadius

end
end

/-! ## InteriorConstruction -/

section

open Polynomial
open scoped Polynomial ComplexConjugate
noncomputable section
namespace WeightedRadius

/-- Polynomial whose quadratic factor removes the two reciprocal fixed points. -/
def interiorLevelPoly (m : ℕ) (r b : ℂ) : ℂ[X] :=
  X * (1-C r*X) * (X-C b)^m + (X-C r)*(1-C b*X)^m

/-- The quadratic fixed by the marked pole and its mass. -/
def interiorCancelPoly (r t : ℂ) : ℂ[X] :=
  (X-C r)*(1-C r*X) + C (t*(1-r^2))*X

@[simp] theorem eval_interiorLevelPoly (m : ℕ) (r b z : ℂ) :
    (interiorLevelPoly m r b).eval z =
      z*(1-r*z)*(z-b)^m+(z-r)*(1-b*z)^m := by simp [interiorLevelPoly]

@[simp] theorem eval_interiorCancelPoly (r t z : ℂ) :
    (interiorCancelPoly r t).eval z = (z-r)*(1-r*z)+t*(1-r^2)*z := by
  simp [interiorCancelPoly]

private lemma rev_eval (m : ℕ) (r b x : ℂ) (hx : x ≠ 0) :
    (interiorLevelPoly m r b).eval x⁻¹ =
       x⁻¹^(m+2) * (interiorLevelPoly m r b).eval x := by
  simp only [eval_interiorLevelPoly]
  have h1 : x⁻¹-b = x⁻¹*(1-b*x) := by
    rw [mul_sub,mul_one,show x⁻¹*(b*x)=b by rw [mul_comm b x,←mul_assoc,inv_mul_cancel₀ hx,one_mul]]
  have h2 : 1-b*x⁻¹ = x⁻¹*(x-b) := by field_simp
  have h3 : x⁻¹-r = x⁻¹*(1-r*x) := by
    rw [mul_sub,mul_one,show x⁻¹*(r*x)=r by rw [mul_comm r x,←mul_assoc,inv_mul_cancel₀ hx,one_mul]]
  have h4 : 1-r*x⁻¹ = x⁻¹*(x-r) := by field_simp
  rw [h2,h3,h4,h1]
  simp only [mul_pow,pow_add,pow_two]
  field_simp [hx]; ring

private lemma factor_cancel (r t x : ℂ) (hx : x ≠ 0)
    (hl : (interiorCancelPoly r t).eval x = 0) :
    interiorCancelPoly r t = C (-r)*(X-C x)*(X-C x⁻¹) := by
  rw [eval_interiorCancelPoly] at hl
  have h : (1+r^2+t*(1-r^2)) = r*(x+x⁻¹) := by
    apply mul_right_cancel₀ hx
    field_simp
    linear_combination hl
  have he : C (1+r^2+t*(1-r^2)) = (C (r*(x+x⁻¹)) : ℂ[X]) := congrArg C h
  have hx' : (C x : ℂ[X]) * C x⁻¹ = 1 := by rw [← C_mul]; simp [hx]
  simp only [map_add,map_pow,map_mul,map_one,map_sub] at he
  simp only [interiorCancelPoly,map_mul,map_sub,map_one,map_pow,map_neg]
  linear_combination X * he + C r * (hx')

private lemma level_degree (m : ℕ) (r b : ℂ) (hr : r ≠ 0) :
    (interiorLevelPoly m r b).natDegree = m+2 ∧
      (interiorLevelPoly m r b).leadingCoeff = -r := by
  let p : ℂ[X] := X * (1-C r*X) * (X-C b)^m
  let s : ℂ[X] := (X-C r)*(1-C b*X)^m
  have degR : (1-C r * X).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp [hr]
  have lcR : (1-C r * X).leadingCoeff = -r := by
    rw [← neg_sub,leadingCoeff_neg,leadingCoeff_sub_of_degree_lt] <;> simp [hr]
  have degB : (1 - C b*X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) (by simpa using natDegree_C_mul_X_pow_le (R:=ℂ) b 1)
  have pp : p.natDegree = m+2 := by
    dsimp [p]
    have hR : (1-C r*X) ≠ 0 := ne_zero_of_natDegree_gt (degR ▸ (by decide : 0 < 1))
    rw [natDegree_mul (mul_ne_zero X_ne_zero hR) (((monic_X_sub_C b).pow m).ne_zero),
      natDegree_mul X_ne_zero hR,degR,natDegree_pow,natDegree_X_sub_C,natDegree_X]
    omega
  have ss : s.natDegree ≤ m+1 := by
    dsimp [s]
    refine (natDegree_mul_le.trans ?_)
    rw [natDegree_X_sub_C,natDegree_pow]
    have := Nat.mul_le_mul_left m degB
    omega
  have H : s.natDegree < p.natDegree := by omega
  constructor
  · exact (natDegree_add_eq_left_of_natDegree_lt H).trans pp
  · change (p+s).leadingCoeff = _
    rw [add_comm,leadingCoeff_add_of_degree_lt (degree_lt_degree H)]
    simp [p,lcR]

/-- Construct the monic degree-m pole polynomial directly from the two scalar
    cancellation identities. Its evaluation at the marked point gives the prescribed residue. -/
theorem interior_construct_denominator (m : ℕ) (r t b x : ℂ)
    (hr : r ≠ 0) (hr' : 1-r^2 ≠ 0) (hx : x ≠ 0) (hxx : x⁻¹ ≠ x)
    (hl : (x-r)*(1-r*x)+t*(1-r^2)*x = 0)
    (hb : x*(1-r*x)*(x-b)^m = (r-x)*(1-b*x)^m) :
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = m ∧
      interiorLevelPoly m r b = interiorCancelPoly r t * Q ∧
      (r-b)^m = t * Q.eval r := by
  have hL : (interiorCancelPoly r t).eval x = 0 := by simpa using hl
  have hN : (interiorLevelPoly m r b).eval x = 0 := by
    rw [eval_interiorLevelPoly, hb]; ring
  have hN' : (interiorLevelPoly m r b).eval x⁻¹ = 0 := by
    rw [rev_eval _ _ _ _ hx,hN,mul_zero]
  obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr (show (interiorLevelPoly m r b).IsRoot x from hN)
  rw [hV,eval_mul,eval_sub,eval_X,eval_C] at hN'
  obtain ⟨W,hW⟩ := dvd_iff_isRoot.mpr
    (show V.IsRoot x⁻¹ from (mul_eq_zero.mp hN').resolve_left (sub_ne_zero.mpr hxx))
  let Q := C (-r)⁻¹ * W
  have hf := factor_cancel r t x hx hL
  have he : interiorLevelPoly m r b = interiorCancelPoly r t * Q := by
    rw [hV,hW,hf]
    dsimp [Q]
    have hrr : (C (-r) : ℂ[X]) * C (-r)⁻¹ = 1 := by rw [← C_mul]; simp [hr]
    linear_combination -((X-C x)*(X-C x⁻¹)*W) * hrr
  obtain ⟨hd,hlc⟩ := level_degree m r b hr
  have hn : interiorLevelPoly m r b ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by rw [hd]; omega)
  have hQ : Q ≠ 0 := fun eq => hn (by rw [he,eq,mul_zero])
  have hLne : interiorCancelPoly r t ≠ 0 := fun eq => hn (by rw [he,eq,zero_mul])
  have hmon : Q.Monic := by
    change Q.leadingCoeff = 1
    rw [he,leadingCoeff_mul,hf] at hlc
    simp only [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_sub_C,mul_one] at hlc
    exact mul_left_cancel₀ (neg_ne_zero.mpr hr) (hlc.trans (mul_one _).symm)
  have hdeg : Q.natDegree = m := by
    rw [he,natDegree_mul hLne hQ,hf] at hd
    have hfdeg : (C (-r) * (X - C x) * (X - C x⁻¹)).natDegree = 2 := by
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr hr)) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
        natDegree_C_mul (neg_ne_zero.mpr hr),natDegree_X_sub_C,natDegree_X_sub_C]
    rw [hfdeg] at hd
    omega
  refine ⟨Q,hmon,hdeg,he,?_⟩
  have e := congrArg (fun p : ℂ[X] => p.eval r) he
  simp only [eval_interiorLevelPoly,eval_mul,eval_interiorCancelPoly,sub_self,zero_mul,
    zero_add,add_zero] at e
  apply mul_left_cancel₀ (mul_ne_zero hr hr')
  linear_combination e

/-- Angular speed of the level map at a point on the unit circle. -/
def interiorAngularSpeed (m : ℕ) (r b : ℝ) (z : ℂ) : ℝ :=
  1 + (m:ℝ)*((1-b^2)/‖z-(b:ℂ)‖^2) - (1-r^2)/‖z-(r:ℂ)‖^2

/-- Explicit unmarked residue at the constructed circle poles. -/
def interiorMass (m : ℕ) (r t b : ℝ) (z : ℂ) : ℝ :=
  (1+t*((1-r^2)/‖z-(r:ℂ)‖^2)) / interiorAngularSpeed m r b z

private lemma chord (b : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (z-(b:ℂ))*(1-(b:ℂ)*z) = z*((‖z-(b:ℂ)‖^2:ℝ):ℂ) := by
  have h : z * conj z = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have h' : 1-(b:ℂ)*z = z * conj (z-b) := by
    rw [map_sub, Complex.conj_ofReal,mul_sub,h,mul_comm z]
  rw [h',← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  ring

private lemma chord_nonzero (b : ℝ) (hb : |b| < 1) {z : ℂ} (hz : ‖z‖=1) :
    z-(b:ℂ) ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h,Complex.norm_real,Real.norm_eq_abs] at hz
  exact hb.ne hz

private lemma level_derivative (m : ℕ) (r b z : ℂ) (h1 : z-b ≠ 0)
    (h2 : 1-b*z ≠ 0) (h3 : z-r ≠ 0) (h4 : 1-r*z ≠ 0)
    (hroot : (interiorLevelPoly m r b).IsRoot z) :
    (interiorLevelPoly m r b).derivative.eval z = (1-r*z)*(z-b)^m*
         (1+(m:ℂ)*(z*(1-b^2)/((z-b)*(1-b*z)))-z*(1-r^2)/((z-r)*(1-r*z))) := by
  have H : z*(1-r*z)*(z-b)^m + (z-r)*(1-b*z)^m = 0 := by
    simpa [Polynomial.IsRoot] using hroot
  have d1 : (((X-C b)^m).derivative.eval z) = (m:ℂ)*(z-b)^m/(z-b) := by
    cases m with
    | zero => simp
    | succ k =>
      rw [derivative_pow_succ]
      simp
      apply (eq_div_iff h1).mpr
      rw [pow_succ]
      ring
  have d2 : (((1-C b*X)^m).derivative.eval z) = -(m:ℂ)*b*(1-b*z)^m/(1-b*z) := by
    cases m with
    | zero => simp
    | succ k =>
      rw [derivative_pow_succ]
      simp [derivative_mul]
      rw [pow_succ]
      field_simp [h2]
      ring
  have dh : (interiorLevelPoly m r b).derivative.eval z =
      ((1-r*z)-z*r)*(z-b)^m + z*(1-r*z)*((m:ℂ)*(z-b)^m/(z-b)) +
        (1-b*z)^m + (z-r)*(-(m:ℂ)*b*(1-b*z)^m/(1-b*z)) := by
    unfold interiorLevelPoly
    simp only [derivative_add,derivative_mul,eval_add,eval_mul,eval_sub,eval_pow,eval_C,eval_X,
      eval_one,derivative_X,derivative_one,derivative_sub,derivative_C,eval_zero,d1,d2]
    ring
  have e : (1-b*z)^m = -(z*(1-r*z)*(z-b)^m)/(z-r) := by
    apply (eq_div_iff h3).mpr
    linear_combination H
  have decompose (a : ℂ) (ha₁ : z-a ≠ 0) (ha₂ : 1-a*z ≠ 0) :
      z*(1-a^2)/((z-a)*(1-a*z)) = z/(z-a) + z*a/(1-a*z) := by
    rw [div_add_div _ _ ha₁ ha₂]
    congr 1
    ring
  rw [dh,e,decompose b h1 h2,decompose r h3 h4]
  generalize (z-b)^m = g
  generalize z-b = c₁ at h1 ⊢
  generalize 1-b*z = c₂ at h2 ⊢
  generalize z-r = c₃ at h3 ⊢
  generalize 1-r*z = c₄ at h4 ⊢
  field_simp [h1,h2,h3,h4]
  ring

/-- The polynomial derivative gives the unmarked residues of the cancelled quotient. -/
theorem interior_nodal_residue {m : ℕ} {r t b : ℝ} {z : ℂ} (hr : |r|<1)
    (hb : |b|<1) (hu : ‖z‖ = 1) (Q : ℂ[X])
    (hf : interiorLevelPoly m r b = interiorCancelPoly r t * Q)
    (hq : Q.IsRoot z) (hp : 0 < interiorAngularSpeed m r b z) :
    (z-(b:ℂ))^m = (interiorMass m r t b z:ℂ) *
      ((X-C (r:ℂ))*Q).derivative.eval z := by
  have hz : z ≠ 0 := by intro e; simp [e] at hu
  have h1 := chord_nonzero b hb hu
  have h3 := chord_nonzero r hr hu
  have Cs (a : ℝ) (ha : |a|<1) : ((‖z-(a:ℂ)‖^2 : ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (chord_nonzero a ha hu)))
  have U (a : ℝ) (ha : |a|<1) : 1-(a:ℂ)*z ≠ 0 := by
    intro H
    have e := chord a hu
    rw [H,mul_zero] at e
    exact (mul_ne_zero hz (Cs a ha)) e.symm
  have Hr : (interiorLevelPoly m r b).IsRoot z := by
    change (interiorLevelPoly m r b).eval z=0
    rw [hf,eval_mul,hq,mul_zero]
  have H := level_derivative m r b z h1 (U b hb) h3 (U r hr) Hr
  have Hp (a : ℝ) (ha : |a|<1) :
      z*(1-(a:ℂ)^2)/((z-(a:ℂ))*(1-(a:ℂ)*z)) =
        (((1-a^2)/‖z-(a:ℂ)‖^2 : ℝ):ℂ) := by
    rw [chord a hu]
    push_cast
    rw [mul_div_mul_left _ _ hz]
  rw [Hp b hb,Hp r hr] at H
  have Hspeed : (interiorLevelPoly m r b).derivative.eval z =
      (1-(r:ℂ)*z)*(z-(b:ℂ))^m * ((interiorAngularSpeed m r b z:ℝ):ℂ) := by
    simpa [interiorAngularSpeed] using H
  rw [hf,derivative_mul,eval_add,eval_mul,hq,mul_zero,zero_add,eval_mul,eval_interiorCancelPoly] at Hspeed
  have hp' : ((interiorAngularSpeed m r b z:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [interiorMass,Complex.ofReal_div,div_mul_eq_mul_div,eq_div_iff hp']
  rw [derivative_mul,eval_add,eval_mul,hq,mul_zero,zero_add,eval_mul,eval_sub,eval_X,eval_C]
  apply mul_left_cancel₀ (U r hr)
  push_cast
  have Cq : (‖z-(r:ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h3)
  field_simp [Cq]
  have ch := chord r hu
  push_cast at ch
  linear_combination (‖z-(r:ℂ)‖ : ℂ)^2 * -Hspeed +
    ((t:ℂ)*(1-(r:ℂ)^2)*Q.derivative.eval z)*(-ch)

theorem interior_circle_cancel_nonzero {r t:ℝ} (hr : |r|<1) (ht : 0<t) {v:ℂ} (hv:‖v‖=1) :
    (interiorCancelPoly (r:ℂ) t).eval v ≠ 0 := by
  have hn : v ≠ 0 := by intro e; simp [e] at hv
  have hh := abs_lt.mp hr
  have hg : 0<1-r^2 := by nlinarith [mul_pos (by linarith : 0<1+r) (by linarith : 0<1-r)]
  have hp : 0<‖v-(r:ℂ)‖^2+t*(1-r^2) := by positivity
  have he : (interiorCancelPoly (r:ℂ) t).eval v = v*((‖v-(r:ℂ)‖^2+t*(1-r^2):ℝ):ℂ) := by
    rw [eval_interiorCancelPoly,chord r hv]
    push_cast
    ring
  rw [he]
  exact mul_ne_zero hn (Complex.ofReal_ne_zero.mpr hp.ne')

theorem interior_nodes_factor {m:ℕ} (Q:ℂ[X]) (hm:Q.Monic) (hd:Q.natDegree=m)
    (z:Fin m→ℂ) (hi:Function.Injective z) (hroot:∀ i,Q.IsRoot (z i)) :
    Q = ∏ i, (X-C (z i)) := by
  classical
  let P := ∏ i, (X-C (z i))
  have hp : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdp : P.natDegree=m := by simp [P,natDegree_prod_of_monic _ (fun i : Fin m => X-C (z i)) (fun i _ => monic_X_sub_C _)]
  apply Classical.byContradiction
  intro H
  have hne : Q - P ≠ 0 := sub_ne_zero.mpr H
  have heq : Q.degree=P.degree := by rw [degree_eq_natDegree hm.ne_zero,degree_eq_natDegree hp.ne_zero,hd,hdp]
  have hlt := degree_sub_lt heq hm.ne_zero (hm.trans hp.symm)
  rw [degree_eq_natDegree hne,degree_eq_natDegree hm.ne_zero,hd, Nat.cast_lt] at hlt
  apply hne
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    rw [eval_sub,hroot i]
    simp [P,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  · simpa using hlt

/-- Circle level nodes with positive angular speed carry the explicit residues.
The resulting weighted numerator is the required pure power. -/
theorem interior_construct_witness {m:ℕ} {r t b : ℝ} (hr : |r|<1) (ht : 0<t) (hb : |b|<1)
    (Q:ℂ[X]) (hmon:Q.Monic) (hdeg:Q.natDegree=m)
    (hf:interiorLevelPoly m (r:ℂ) b = interiorCancelPoly r t * Q)
    (hmark:((r:ℂ)-(b:ℂ))^m = (t:ℂ) * Q.eval (r:ℂ))
    (z:Fin m→ℂ) (hinj:Function.Injective z) (hu:∀ i,‖z i‖=1)
    (hlevel:∀ i, (interiorLevelPoly m (r:ℂ) b).IsRoot (z i))
    (hspeed:∀ i, 0 < interiorAngularSpeed m r b (z i)) :
    ∃ (u:Fin m→ℝ), Admissible (r:ℂ) t z u ∧
      numerator (r:ℂ) t z u = (X-C (b:ℂ))^m := by
  have hq (i) : Q.IsRoot (z i) := by
    have e := hlevel i
    rw [Polynomial.IsRoot,hf,eval_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (interior_circle_cancel_nonzero hr ht (hu i))
  let D := (X-C (r:ℂ))*Q
  let u := fun i => interiorMass m r t b (z i)
  have hne (i):z i ≠ (r:ℂ) := fun h => chord_nonzero r hr (hu i) (sub_eq_zero.mpr h)
  have hs : (X-C (b:ℂ))^m = numerator (r:ℂ) t z u ∧ t+∑ i,u i=1 := by
    apply residues_reconstruct D _ _ t z u hinj hne _ ((monic_X_sub_C _).pow m)
    · simp [natDegree_pow]
    · simpa [D,derivative_mul] using hmark
    · intro i
      simpa [D,u] using interior_nodal_residue hr hb (hu i) Q hf (hq i) (hspeed i)
    · rw [← interior_nodes_factor Q hmon hdeg z hinj hq]
  have hh := abs_lt.mp hr
  have hg : 0<1-r^2 := by nlinarith [mul_pos (by linarith : 0<1+r) (by linarith : 0<1-r)]
  have hpos (i) : 0 < u i := by
    apply div_pos _ (hspeed i)
    positivity
  refine ⟨u,⟨?_,fun i => (hu i).le,hinj,hne,ht,hpos,hs.2⟩,hs.1.symm⟩
  simpa [Complex.norm_real, Real.norm_eq_abs] using hr.le

/-- All prescribed interior parameters are attained by an admissible positive
    weighted derivative whose numerator zeros coincide at the left tip. -/
theorem interior_attainment {m:ℕ} (hm:2≤m) {r t:ℝ} (hr:0<r) (hr1:r<1)
    (ht:0<t) (ht1:t<1) :
    let x := interiorAnchor r t
    let q := (interiorLevel r x)^(1/(m:ℝ))
    let b := interiorTip x q
    ∃ (z:Fin m→ℂ) (u:Fin m→ℝ), Admissible (r:ℂ) t z u ∧
      numerator (r:ℂ) t z u = (X-C (b:ℂ))^m := by
  let x := interiorAnchor r t
  let q := (interiorLevel r x)^(1/(m:ℝ))
  let b := interiorTip x q
  change ∃ (z:Fin m→ℂ) (u:Fin m→ℝ), Admissible (r:ℂ) t z u ∧
      numerator (r:ℂ) t z u = (X-C (b:ℂ))^m
  obtain ⟨hx,hxr,hL,_,_⟩ := interior_anchor_parameters hr hr1 ht ht1
  change 0<x at hx
  change x<r at hxr
  change (x-r)*(1-r*x)+t*x*(1-r^2)=0 at hL
  obtain ⟨_,_,hbmin,hbx,hB⟩ := interior_tip_parameters (m:=m) (by omega) hr hr1 ht ht1
  change -1<b at hbmin
  change b<x at hbx
  change x*(1-r*x)*(x-b)^m=(r-x)*(1-b*x)^m at hB
  have hb : |b|<1 := abs_lt.mpr ⟨hbmin,hbx.trans (hxr.trans hr1)⟩
  have hrab : |r|<1 := by rwa [abs_of_pos hr]
  have hLr : (x-r)*(1-r*x)+t*(1-r^2)*x=0 := by linear_combination hL
  have hLc : ((x:ℂ)-r)*(1-(r:ℂ)*x)+(t:ℂ)*(1-(r:ℂ)^2)*x=0 := by exact_mod_cast hLr
  have hBc : (x:ℂ)*(1-(r:ℂ)*x)*((x:ℂ)-b)^m=((r:ℂ)-x)*(1-(b:ℂ)*x)^m := by exact_mod_cast hB
  have hc : (x:ℂ)*(1-(r:ℂ)*x)*((x:ℂ)-b)^m+((x:ℂ)-r)*(1-(b:ℂ)*x)^m=0 := by
    rw [hBc]; ring
  have hg : 0<1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr1) (by linarith:0<1+r)]
  have hx1 := hxr.trans hr1
  have hxi : x⁻¹ ≠ x := by
    have : 1 < x⁻¹ := by rwa [one_lt_inv₀ hx]
    linarith
  obtain ⟨Q,hmon,hdeg,hf,hmark⟩ := interior_construct_denominator m (r:ℂ) t b x
    (Complex.ofReal_ne_zero.mpr hr.ne') (by exact_mod_cast hg.ne') (Complex.ofReal_ne_zero.mpr hx.ne')
    (by exact_mod_cast hxi) hLc hBc
  obtain ⟨s,_,hi,heq,_⟩ := interior_phase_nodes (m:=m) hrab hb
  let z := fun j => phasePoint (s j)
  have hu (j) : ‖z j‖=1 := phasePoint_norm _
  have hnode (j) : (interiorLevelPoly m r b).IsRoot (z j) := by simpa [Polynomial.IsRoot,z] using heq j
  have hspeed (j) : 0 < interiorAngularSpeed m r b (z j) :=
    interior_phase_pos m hr hr1 hb hx hxr (hu j) (heq j) hc
  exact ⟨z,interior_construct_witness hrab ht hb Q hmon hdeg hf hmark z hi hu hnode hspeed⟩

end WeightedRadius

end
end

/-! ## InteriorExample -/

section

noncomputable section
namespace WeightedRadius

/-- Seven poles with average marked mass give an interior radius strictly above one. -/
theorem seven_pole_interior_radius_gt_one :
    let r : ℝ := 3/4
    let x := interiorAnchor r (1/7)
    let C := interiorLevel r x
    1 < r - interiorTip x (C ^ ((1 : ℝ)/6)) := by
  have hx : interiorAnchor (3/4) (1/7) = 2/3 := by
    have h25 : Real.sqrt 25 = 5 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    have h64 : Real.sqrt 64 = 8 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
    norm_num [interiorAnchor, Real.sqrt_div, h25, h64]
  have hc : interiorLevel (3/4) (2/3) = 1/4 := by norm_num [interiorLevel]
  dsimp only
  rw [hx,hc]
  let q := ((1/4 : ℝ) ^ ((1 : ℝ)/6))
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hp : q^6 = (1/4 : ℝ) := by
    apply center_rpow_pow (m := 6) (by decide) (by norm_num)
  have hl : 11/14 < q := by
    apply lt_of_not_ge
    intro hn
    have h := pow_le_pow_left₀ hq.le hn 6
    rw [hp] at h
    norm_num at h
  change 1 < (3/4 : ℝ) - ((2/3-q)/(1-2/3*q))
  have hden : 0 < 1-2/3*q := by linarith
  have hfrac : (2/3-q)/(1-2/3*q) < -(1/4) := (div_lt_iff₀ hden).2 (by linarith)
  linarith

end WeightedRadius

end
end

/-! ## InteriorStrict -/

section

open Polynomial
open scoped BigOperators Polynomial ComplexConjugate
noncomputable section
namespace WeightedRadius
open InteriorProof

private theorem scale_inputs {m : ℕ} (T S : ℂ) (u v d η : Fin m → ℂ) :
    mix T S u (fun i => η i * v i) (fun i => η i * d i) =
      (∏ i, η i) * mix T S u v d := by
  unfold mix cofactor
  simp only [Finset.prod_mul_distrib, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    have eq (j : Fin m) : (if j=i then η i*d i else η j * v j) =
      η j * (if j=i then d i else v j) := by split <;> simp_all
    simp_rw [eq, Finset.prod_mul_distrib]
    ring

private lemma slack_mobius (x : ℝ) (b v : ℂ) (hx : 0 < x) (hx1 : x < 1)
    (hb : ‖b‖ < 1) (hv : ‖v‖ < 1) :
    let e := (1-x)*(1-‖b‖)/4
    let p := (1+(e:ℂ))*v
    1+conj b*p ≠ 0 ∧ ‖(x:ℂ)*((p+b)/(1+conj b*p))‖ < 1 := by
  dsimp only
  let e := (1-x)*(1-‖b‖)/4
  let p := (1+(e:ℂ))*v
  change 1+conj b*p ≠ 0 ∧ ‖(x:ℂ)*((p+b)/(1+conj b*p))‖ < 1
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hb)) (by norm_num)
  have hev : ‖(e:ℂ)*v‖ ≤ e := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
    exact le_of_lt (mul_lt_of_lt_one_right he hv)
  have hdi : 1-‖b‖ ≤ ‖1+conj b*v‖ := by
    have h := norm_sub_le (1+conj b*v) (conj b*v)
    rw [add_sub_cancel_right,norm_one,norm_mul,Complex.norm_conj] at h
    nlinarith [mul_le_of_le_one_right (norm_nonneg b) hv.le]
  obtain ⟨hd,hg⟩ := mobius_disk v b hv hb.le
  rw [norm_div, div_le_one (norm_pos_iff.mpr hd)] at hg
  have hn : ‖p+b‖ ≤ ‖v+b‖+e := by
    have h : p+b = (v+b)+(e:ℂ)*v := by dsimp [p]; ring
    rw [h]; exact (norm_add_le _ _).trans (add_le_add_left hev _)
  have herr : ‖conj b*((e:ℂ)*v)‖ ≤ e := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.le).trans hev
  have hd' : ‖1+conj b*v‖ ≤ ‖1+conj b*p‖+e := by
    have h : 1+conj b*v = 1+conj b*p - conj b*((e:ℂ)*v) := by dsimp [p];ring
    calc
      _ = _ := congrArg norm h
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left herr _)
  have gap : x*‖p+b‖ < ‖1+conj b*p‖ := by
    have g := mul_le_mul_of_nonneg_left hdi (sub_nonneg.mpr hx1.le)
    have hh := mul_le_mul_of_nonneg_left (hn.trans (add_le_add_right hg e)) hx.le
    have heq : 4*e=(1-x)*(1-‖b‖) := by dsimp [e]; ring
    nlinarith only [g,hh,hd',heq,he,mul_lt_of_lt_one_left he hx1]
  have pos : 0 < ‖1+conj b*p‖ := lt_of_le_of_lt (mul_nonneg hx.le (norm_nonneg _)) gap
  refine ⟨norm_pos_iff.mp pos,?_⟩
  rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,norm_div,← mul_div_assoc,div_lt_one pos]
  exact gap

/-- Moving even one unmarked pole into the open disk makes the transformed
product bound strict. No distinctness hypothesis is needed. -/
theorem interior_product_strict {m : ℕ} (r x C₀ t : ℝ) (z : Fin m → ℂ) (u : Fin m → ℝ)
    (hx : 0 < x) (hxr : x < r) (hr : r < 1) (ht : 0 < t)
    (hu : ∀ i, 0 ≤ u i) (hn : t + ∑ i, u i = 1) (hz : ∀ i, ‖z i‖ ≤ 1)
    (hC : 0 < C₀) (he : C₀*x*(1-r*x) = r-x) (he' : C₀*(t+(1-r*x)*(1-t))=t)
    (hin : ∃ i, ‖z i‖ < 1) :
    ‖(numerator (r:ℂ) t z u).eval (x:ℂ)‖ < C₀ * ‖(x:ℂ)^m * (numerator (r:ℂ) t z u).eval ((x:ℂ)⁻¹)‖ := by
  classical
  obtain ⟨j,hj⟩ := hin
  let e := (1-x)*(1-‖z j‖)/4
  have hx1 := hxr.trans hr
  have epos : 0 < e := div_pos (mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hj)) (by norm_num)
  let η (i : Fin m) : ℂ := if i=j then 1+(e:ℂ) else 1
  let s := 1-r*x
  have hs : 0 < s := by dsimp [s]; nlinarith [mul_lt_mul_of_pos_right hr hx]
  let a (i : Fin m) := 1-(x:ℂ)*z i
  let b (i : Fin m) := conj (z i)-(x:ℂ)
  let u' (i : Fin m) : ℂ := u i
  let P := mix (C (t:ℂ)) (C (s:ℂ)) (fun i => C (u' i)) (fun i => affine (a i) (η i*b i))
    (fun i => affine 1 (η i*conj (z i)))
  obtain ⟨ev,de,co⟩ := mixed_affine (t:ℂ) (s:ℂ) u' a (fun i => η i*b i) (fun _ => 1) (fun i => η i*conj (z i))
  have hnon (v : ℂ) (hv : ‖v‖ < 1) : P.eval v ≠ 0 := by
    rw [show P.eval v = _ from ev v]
    let d (i : Fin m) := 1+η i*conj (z i)*v
    let g (i : Fin m) := (η i*v+z i)/d i
    have good (i : Fin m) : d i ≠ 0 ∧ ‖(x:ℂ)*g i‖ < 1 := by
      have fac : d i = 1+conj (z i)*(η i*v) := by dsimp [d];ring
      dsimp only [g]
      rw [fac]
      by_cases hi : i=j
      · subst i
        simpa only [η,if_pos rfl] using slack_mobius x (z j) v hx hx1 hj hv
      · simp only [η,if_neg hi,one_mul]
        obtain ⟨hd,hg⟩ := mobius_disk v (z i) hv (hz i)
        refine ⟨hd,?_⟩
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
        exact lt_of_le_of_lt (mul_le_of_le_one_right hx.le hg) hx1
    have hfac (i : Fin m) : a i+η i*b i*v = d i*(1-(x:ℂ)*g i) := by
      dsimp [g]; field_simp [(good i).1]
      dsimp [a,b,d];ring
    have non (i : Fin m) : 1-(x:ℂ)*g i ≠ 0 := by
      apply sub_ne_zero.mpr; intro h
      have hh := (good i).2
      rw [← h,norm_one] at hh
      exact lt_irrefl _ hh
    apply mix_nz t s u _ d ht hs hu
    · intro i
      rw [hfac]
      exact mul_ne_zero (good i).1 (non i)
    · intro i
      rw [hfac]
      have heq : d i/(d i*(1-(x:ℂ)*g i))=(1-(x:ℂ)*g i)⁻¹ := by field_simp [(good i).1,non i]
      rw [heq]
      linarith [inverse_re_half ((x:ℂ)*g i) (good i).2.le (fun h => non i (sub_eq_zero.mpr h.symm))]
  have I := coeff_le_eval_zero (P:=P) de hnon
  let M := mix (t:ℂ) (s:ℂ) u' b (fun i => conj (z i))
  have prodη : (∏ i, η i) = 1+(e:ℂ) := by simp [η,Finset.prod_ite_eq']
  have eq : P.coeff m = (1+(e:ℂ))*M := by
    rw [show P.coeff m = _ from co,scale_inputs,prodη]
  have hk0 : P.eval 0 = (x:ℂ)^m * (numerator (r:ℂ) t z u).eval ((x:ℂ)⁻¹) := by
    rw [scaled_eval r x t z u hx.ne', show P.eval 0 = _ from ev 0]
    simp [a,u',s]
  have hh0 := norm_pos_iff.mpr (hnon 0 (by simp))
  have so : ‖1+(e:ℂ)‖=1+e := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0<1+e)]
  rw [eq,norm_mul,so] at I
  have strict : ‖M‖ < ‖P.eval 0‖ := by
    rcases eq_or_lt_of_le (norm_nonneg M) with h|h
    · rw [← h];exact hh0
    · nlinarith [mul_pos epos h]
  rw [hk0] at strict
  have link := reflected_top r x C₀ t s z u hn he he'
  change (numerator (r:ℂ) t z u).eval (x:ℂ) = (C₀:ℂ)*(-1)^m*conj M at link
  rw [link,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one,Complex.norm_conj,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
  exact mul_lt_mul_of_pos_left strict hC

end WeightedRadius

end
end

/-! ## InteriorUpper -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- Sharp nearest-zero distance at a real marked point strictly inside the disk. -/
def interiorSharpRadius (m : ℕ) (r t : ℝ) : ℝ :=
  let x := interiorAnchor r t
  r - interiorTip x ((interiorLevel r x) ^ (1 / (m : ℝ)))

/-- The new formula agrees with the two-pole affine formula. -/
theorem interior_radius_one {r t : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : 0 < t) (ht1 : t < 1) : interiorSharpRadius 1 r t = t * (1 + r) := by
  let x := interiorAnchor r t
  let c := interiorLevel r x
  obtain ⟨hx, hxr, hL, hc, hc1⟩ := interior_anchor_parameters hr hr1 ht ht1
  change 0 < x at hx
  change x < r at hxr
  change (x-r)*(1-r*x)+t*x*(1-r^2)=0 at hL
  change c < 1 at hc1
  change r-interiorTip x (c^(1/((1:ℕ):ℝ)))=_
  norm_num only [Nat.cast_one,div_one,Real.rpow_one]
  have hx1 := hxr.trans hr1
  have hxc : 0<1-x*c := by nlinarith [mul_lt_mul_of_pos_left hc1 hx]
  have hd : 0<1-r*x := by nlinarith [mul_lt_mul_of_pos_left hx1 hr]
  have hp : x*(1-r*x) ≠ 0 := (mul_pos hx hd).ne'
  have he : x*(1-r*x)*c = r-x := by
    change x*(1-r*x)*((r-x)/(x*(1-r*x)))=r-x
    exact mul_div_cancel₀ _ hp
  suffices h : interiorTip x c = r-t*(1+r) by linarith
  rw [interiorTip,div_eq_iff hxc.ne']
  apply mul_left_cancel₀ hp
  linear_combination (x+1)*hL + (-1+(r-t*(1+r))*x)*he

/-- Every admissible configuration has an actual numerator zero in the sharp disk. -/
theorem interior_sharp_upper {m : ℕ} (hm : 0<m) {r t : ℝ} (hr : 0<r) (hr1 : r<1)
    (ht : 0<t) (ht1 : t<1) {z : Fin m → ℂ} {u : Fin m → ℝ}
    (H : Admissible (r:ℂ) t z u) :
    ∃ w, (numerator (r:ℂ) t z u).IsRoot w ∧ ‖(r:ℂ)-w‖ ≤ interiorSharpRadius m r t := by
  let x := interiorAnchor r t
  let c := interiorLevel r x
  let q := c^(1/(m:ℝ))
  obtain ⟨hx,hxr,_,hc,_⟩ := interior_anchor_parameters hr hr1 ht ht1
  obtain ⟨hq,hq1,_,_,_⟩ := interior_tip_parameters hm hr hr1 ht ht1
  obtain ⟨he,he'⟩ := interior_level_equations hr hr1 ht ht1
  have h := interior_product_evaluation_bound r x c t z u hx hxr hr1 ht
    (fun i => (H.otherMass i).le) H.normalized H.otherDisk hc he he'
  apply interior_nearest_of_eval_bound hm hx hxr hr1 hq hq1 (numerator (r:ℂ) t z u)
    (monic_numerator _ _ _ _ H.normalized) (natDegree_numerator _ _ _ _ H.normalized)
  have hpow : q^m=c := center_rpow_pow hm.ne' hc.le
  change _ ≤ q^m * _
  rwa [hpow]

end WeightedRadius

end
end

/-! ## FixedProfile -/

section

noncomputable section
open Polynomial
namespace WeightedRadius

private theorem unit_chord_sq {z : ℂ} (c : ℝ) (h : ‖z‖ = 1) :
    ‖z - (c : ℂ)‖ ^ 2 = 1 - 2*c*z.re + c^2 := by
  have hs := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at hs
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith

/-- With three or more equally weighted unmarked poles and nonzero extremal
center, some actual numerator root is strictly closer than the joint optimum. -/
theorem fixed_profile_strict {m : ℕ} (hm : 3 ≤ m) {t : ℝ} {z : Fin m → ℂ}
    {u : Fin m → ℝ} (A : Admissible 1 t z u) (hu : ∀ i j, u i = u j)
    (hc : 1-radius m t ≠ 0) :
    ∃ w : ℂ, (numerator 1 t z u).IsRoot w ∧ ‖1-w‖ < radius m t := by
  classical
  by_contra! heq
  have hm' : 0 < m := by omega
  letI : NeZero m := ⟨hm'.ne'⟩
  have hp := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) => A.otherMass i) Finset.univ_nonempty
  have ht : t < 1 := by linarith [A.normalized]
  let c := 1-radius m t
  change c ≠ 0 at hc
  have hpar := radius_parameters hm' A.markedMass ht
  have hl : -1 < c := hpar.1
  have hr : c < 1 := hpar.2.1
  have hmR : (0:ℝ) < m := by exact_mod_cast hm'
  let K := (m:ℝ)*(1-c^2)
  have hK : 0 < K := mul_pos hmR (by nlinarith [mul_pos (by linarith : 0<1+c) (by linarith : 0<1-c)])
  have hs := (boundary_equality hm' t z u A.markedMass A.otherMass A.normalized A.unmarked A.otherDisk heq).1
  have hcl := ((boundary_classification_iff hm' A).mp heq).2
  have hre (i j : Fin m) : (z i).re = (z j).re := by
    have E := (hcl i).symm.trans ((hu i j).trans (hcl j))
    change ‖z i - (c:ℂ)‖^2 / (‖z i - (c:ℂ)‖^2+K) = ‖z j - (c:ℂ)‖^2 / (‖z j - (c:ℂ)‖^2+K) at E
    have hi : 0 < ‖z i - (c:ℂ)‖^2+K := by positivity
    have hj : 0 < ‖z j - (c:ℂ)‖^2+K := by positivity
    have H := (div_eq_div_iff hi.ne' hj.ne').mp E
    have H' : ‖z i - (c:ℂ)‖^2 = ‖z j - (c:ℂ)‖^2 := by
      apply mul_right_cancel₀ hK.ne'
      linarith only [H]
    rw [unit_chord_sq c (hs i), unit_chord_sq c (hs j)] at H'
    apply mul_left_cancel₀ hc
    linarith only [H']
  have him (i j : Fin m) (hij : i ≠ j) : (z i).im = -(z j).im := by
    have hi := Complex.sq_norm (z i)
    have hj := Complex.sq_norm (z j)
    rw [hs i, Complex.normSq_apply, hre i j] at hi
    rw [hs j, Complex.normSq_apply] at hj
    have he : (z i).im^2 = (z j).im^2 := by nlinarith only [hi,hj]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left
      (fun h => hij (A.distinct (Complex.ext (hre i j) h)))
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  let d : Fin m := ⟨2, by omega⟩
  have hb := him b a (by simp [b,a])
  have hd := him d a (by simp [d,a])
  have eq := A.distinct (Complex.ext (hre b d) (hb.trans hd.symm))
  have neq : b ≠ d := by simp [b,d]
  exact neq eq

end WeightedRadius

end
end

/-! ## InteriorCanonical -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- Canonical pole polynomial and residues force the pure-power weighted numerator. -/
theorem interior_power_of_canonical {m : ℕ} {r t b : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hb : |b| < 1)
    {z : Fin m → ℂ} {u : Fin m → ℝ} (H : Admissible (r:ℂ) t z u)
    (hunit : ∀ i, ‖z i‖ = 1)
    (hf : interiorLevelPoly m (r:ℂ) b = interiorCancelPoly r t * ∏ i, (X-C (z i)))
    (hu : ∀ i, u i = interiorMass m r t b (z i)) :
    numerator (r:ℂ) t z u = (X-C (b:ℂ))^m := by
  let Q := ∏ i, (X-C (z i))
  let D := (X-C (r:ℂ))*Q
  have hab : |r| < 1 := by rwa [abs_of_pos hr]
  have hg : 0 < 1-r^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr1) (by linarith : 0<1+r)]
  have hmark : ((r:ℂ)-(b:ℂ))^m = (t:ℂ)*Q.eval (r:ℂ) := by
    change interiorLevelPoly m (r:ℂ) b = interiorCancelPoly r t * Q at hf
    have he := congrArg (fun p : ℂ[X] => p.eval (r:ℂ)) hf
    simp only [eval_interiorLevelPoly,eval_mul,eval_interiorCancelPoly,sub_self,zero_mul,
      zero_add,add_zero] at he
    have hc : (1-(r:ℂ)^2) ≠ 0 := by exact_mod_cast hg.ne'
    apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hc)
    linear_combination he
  have hspeed (i) : 0 < interiorAngularSpeed m r b (z i) := by
    have h := H.otherMass i
    rw [hu i,interiorMass] at h
    have hp : 0 < 1+t*((1-r^2)/‖z i-(r:ℂ)‖^2) :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg H.markedMass.le (div_nonneg hg.le (sq_nonneg _)))
    exact (div_pos_iff.mp h).elim (fun h => h.2) (fun h => ((not_lt_of_ge hp.le) h.1).elim)
  have hnode (i) : Q.IsRoot (z i) := by
    simp only [Q,IsRoot,eval_prod,eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hres (i) := interior_nodal_residue hab hb (hunit i) Q hf (hnode i) (hspeed i)
  exact (residues_reconstruct D ((X-C (b:ℂ))^m) (r:ℂ) t z u H.distinct H.unmarked
    rfl ((monic_X_sub_C _).pow m) (by simp [natDegree_pow]) (by simpa [D,derivative_mul] using hmark)
    (fun i => by simpa [D,hu i] using hres i)).1.symm

end WeightedRadius

end
end

/-! ## InteriorRigidity -/

section

noncomputable section
open Polynomial
open scoped BigOperators Polynomial ComplexConjugate
namespace WeightedRadius
open InteriorProof

private lemma uconj {w : ℂ} (hw : ‖w‖=1) : w*conj w=1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hw]; norm_num

private lemma scale_mix {m : ℕ} (T S : ℂ) (u v d s : Fin m → ℂ) :
   mix T S u (fun i => s i*v i) (fun i => s i*d i) = (∏ i, s i)*mix T S u v d := by
  classical
  have co (i : Fin m) :
      cofactor (fun j => s j*v j) (fun j => s j*d j) i = (∏ j,s j)*cofactor v d i := by
    rw [cofactor,cofactor,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro j _
    by_cases h : j=i <;> simp [h]
  simp only [mix,Finset.prod_mul_distrib,co]
  simp_rw [show ∀ i, u i * ((∏ j,s j)*cofactor v d i) = (∏ j,s j)*(u i*cofactor v d i) by intro i; ring]
  rw [←Finset.mul_sum]; ring

/-- On the distinguished torus the phase factor in the anchor reflection identity
is the signed product of the unmarked poles. A real confluent numerator fixes it to one. -/
lemma interior_circle_signed_product {m : ℕ} {x r t b k : ℝ} (hx : x≠0) (hk : k≠0)
    (hxb : 1-b*x ≠ 0) (hpar : (x-b)^m=k*(1-b*x)^m)
    (he : k*x*(1-r*x)=r-x) (he' : k*(t+(1-r*x)*(1-t))=t)
    (z : Fin m → ℂ) (u : Fin m → ℝ) (hn : t+∑i,u i=1)
    (hz : ∀ i, ‖z i‖=1) (hp : numerator (r:ℂ) t z u = (X-C (b:ℂ))^m) :
    (∏ i, -z i) = 1 := by
  classical
  let p := numerator (r:ℂ) t z u
  let s := 1-r*x
  let u' (i : Fin m) : ℂ := u i
  let v (i : Fin m) : ℂ := 1-(x:ℂ)*z i
  have hb (i) : conj (z i)-(x:ℂ)=conj (z i)*v i := by
    dsimp [v]
    linear_combination (x:ℂ) * uconj (hz i)
  have H := reflected_top r x k t s z u hn he he'
  rw [show (fun i => conj (z i)-(x:ℂ)) = fun i => conj (z i)*v i from funext hb] at H
  change p.eval (x:ℂ) = (k:ℂ) * (-1)^m * conj (mix (t:ℂ) (s:ℂ) u'
      (fun i => conj (z i)*v i) (fun i => conj (z i))) at H
  have hmix : mix (t:ℂ) (s:ℂ) u' (fun i => conj (z i)*v i) (fun i => conj (z i)) =
      (∏ i, conj (z i)) * mix (t:ℂ) (s:ℂ) u' v (fun _ => 1) := by
    simpa only [mul_one] using scale_mix (t:ℂ) (s:ℂ) u' v (fun _ => 1) (fun i => conj (z i))
  have hscaled : (x:ℂ)^m * p.eval ((x:ℂ)⁻¹) = mix (t:ℂ) (s:ℂ) u' v (fun _ => 1) :=
    by simpa [p,s,v,u'] using scaled_eval r x t z u hx
  rw [hmix,← hscaled] at H
  change numerator (r:ℂ) t z u = _ at hp
  have hpp : p=(X-C (b:ℂ))^m := hp
  rw [hpp] at H
  simp only [eval_pow,eval_sub,eval_X,eval_C,map_mul,map_prod,Complex.conj_conj,map_pow,
    Complex.conj_ofReal,map_sub,map_inv₀] at H
  have nx : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  have e : (x:ℂ)^m*((x:ℂ)⁻¹-(b:ℂ))^m = (1-(b:ℂ)*x)^m := by
    rw [← mul_pow, mul_sub, mul_inv_cancel₀ nx, mul_comm (x:ℂ) (b:ℂ)]
  rw [e] at H
  have hp' : ((x:ℂ)-(b:ℂ))^m = (k:ℂ)*(1-(b:ℂ)*x)^m := by exact_mod_cast hpar
  rw [hp'] at H
  have n : (k:ℂ)*(1-(b:ℂ)*x)^m ≠ 0 := mul_ne_zero (by exact_mod_cast hk)
    (pow_ne_zero _ (by exact_mod_cast hxb))
  have hprod : (∏ i, -z i) = (-1:ℂ)^m*(∏ i,z i) := by
    calc
      _ = ∏ i, (-1:ℂ)*z i := by simp
      _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [hprod]
  apply mul_left_cancel₀ n
  linear_combination -H

private lemma eval_unmarked_factor {m : ℕ} (r t : ℝ) (z : Fin m → ℂ)
    (u : Fin m → ℝ) (i : Fin m) :
    (numerator (r:ℂ) t z u).eval (z i) =
      (u i:ℂ)*(z i-(r:ℂ))*(∏j ∈ (Finset.univ : Finset (Fin m)).erase i,(z i-z j)) := by
  classical
  rw [numerator_eval_unmarked, ← Finset.univ.mul_prod_erase (fun j => X-C (z j)) (Finset.mem_univ i)]
  simp [derivative_mul,Polynomial.eval_prod]; ring

/-- Unit poles of any confluent numerator with the correct anchor phase solve the
same explicit level equation as the constructed poles. -/
theorem interior_circle_nodes_on_level {m : ℕ} {r t b : ℝ} (z : Fin m → ℂ)
    (u : Fin m → ℝ) (hz : ∀ i, ‖z i‖=1) (hprod : (∏ i, -z i)=1)
    (hp : numerator (r:ℂ) t z u=(X-C (b:ℂ))^m) :
    ∀ i, (interiorLevelPoly m (r:ℂ) (b:ℂ)).IsRoot (z i) := by
  classical
  intro i
  let s : Finset (Fin m) := Finset.univ.erase i
  have hm : s.card+1=m := by
    simp only [s,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    have := i.isLt; omega
  have H := eval_unmarked_factor r t z u i
  rw [hp, eval_pow,eval_sub,eval_X,eval_C] at H
  change (z i-(b:ℂ))^m = (u i:ℂ)*(z i-(r:ℂ))*∏j ∈ s,(z i-z j) at H
  have HC := congrArg (fun v : ℂ => conj v) H
  simp only [map_pow,map_mul,Complex.conj_ofReal,map_prod] at HC
  have one (v : ℝ) : z i * conj (z i-(v:ℂ)) = 1-(v:ℂ)*z i := by
    rw [map_sub,Complex.conj_ofReal,mul_sub,uconj (hz i),mul_comm (z i)]
  have two (j) : (z i*conj (z i-z j))*(-z j)=z i-z j := by
    rw [map_sub]; linear_combination (-z j)*uconj (hz i) + z i*uconj (hz j)
  have eq : (1-(b:ℂ)*z i)^m * (∏j ∈ s,-z j) =
      (u i:ℂ)*(1-(r:ℂ)*z i)*(∏j ∈ s,(z i-z j)) := by
    rw [← one b,mul_pow,HC,← one r]
    have hh : z i ^m = z i * ∏_j ∈ s,z i := by
      simp only [Finset.prod_const,←hm,pow_succ]; ring
    rw [hh]
    have eprod : ((∏_j ∈ s,z i)*(∏j ∈ s,conj (z i-z j)))*(∏j ∈ s,-z j)
        = ∏j ∈ s,(z i-z j) := by simp only [←Finset.prod_mul_distrib,two]
    linear_combination (u i:ℂ)*(z i*conj (z i-(r:ℂ)))*eprod
  have eU : (∏j ∈ s,-z j) * (-z i) = 1 :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).trans hprod
  simp only [IsRoot,eval_interiorLevelPoly]
  linear_combination z i*(1-(r:ℂ)*z i)*H -
    z i*(z i-(r:ℂ))*eq + (z i-(r:ℂ))*(1-(b:ℂ)*z i)^m*eU.symm
/-- At a fixed admissible, labeled configuration the level polynomial and all
masses are recovered from a pure-power numerator and unit unmarked poles. -/
theorem interior_circle_classification {m : ℕ} (hm : 0<m) {r t : ℝ}
    (hr : 0<r) (hr1 : r<1) (ht : 0<t) (ht1 : t<1)
    {z : Fin m → ℂ} {u : Fin m → ℝ} (H : Admissible (r:ℂ) t z u)
    (hu : ∀ i, ‖z i‖=1) :
    let x := interiorAnchor r t
    let q := (interiorLevel r x)^(1/(m:ℝ))
    let b := interiorTip x q
    numerator (r:ℂ) t z u=(X-C (b:ℂ))^m →
    interiorLevelPoly m r b = interiorCancelPoly r t * ∏ i,(X-C (z i)) ∧
      ∀ i,u i=interiorMass m r t b (z i) := by
  classical
  let x := interiorAnchor r t
  let k := interiorLevel r x
  let q := k^(1/(m:ℝ))
  let b := interiorTip x q
  change numerator (r:ℂ) t z u=(X-C (b:ℂ))^m → _
  intro hp
  change interiorLevelPoly m r b = interiorCancelPoly r t * ∏ i,(X-C (z i)) ∧
    ∀ i,u i=interiorMass m r t b (z i)
  obtain ⟨hx,hxr,hL,hk,_⟩ := interior_anchor_parameters hr hr1 ht ht1
  change 0<x at hx
  change x<r at hxr
  change 0<k at hk
  change (x-r)*(1-r*x)+t*x*(1-r^2)=0 at hL
  obtain ⟨_,_,hbm,hbx,hB⟩ := interior_tip_parameters hm hr hr1 ht ht1
  change -1<b at hbm
  change b<x at hbx
  change x*(1-r*x)*(x-b)^m=(r-x)*(1-b*x)^m at hB
  obtain ⟨he,he'⟩ := interior_level_equations hr hr1 ht ht1
  change k*x*(1-r*x)=r-x at he
  change k*(t+(1-r*x)*(1-t))=t at he'
  have hx1 := hxr.trans hr1
  have hbx1 := hbx.trans hx1
  have hb : |b|<1 := abs_lt.mpr ⟨hbm,hbx1⟩
  have hrab : |r|<1 := by rwa [abs_of_pos hr]
  have hs : 0<1-r*x := by nlinarith [mul_lt_mul_of_pos_left hx1 hr]
  have hxb : 0<1-b*x := by nlinarith [mul_lt_mul_of_pos_right hbx1 hx]
  have hpar : (x-b)^m=k*(1-b*x)^m := by
    apply mul_left_cancel₀ (mul_pos hx hs).ne'
    linear_combination hB - (1-b*x)^m*he
  have hU := interior_circle_signed_product hx.ne' hk.ne' hxb.ne' hpar he he' z u H.normalized hu hp
  have hn := interior_circle_nodes_on_level z u hu hU hp
  have hLr : (x-r)*(1-r*x)+t*(1-r^2)*x=0 := by linear_combination hL
  have hLc : ((x:ℂ)-r)*(1-(r:ℂ)*x)+(t:ℂ)*(1-(r:ℂ)^2)*x=0 := by exact_mod_cast hLr
  have hBc : (x:ℂ)*(1-(r:ℂ)*x)*((x:ℂ)-b)^m=((r:ℂ)-x)*(1-(b:ℂ)*x)^m := by exact_mod_cast hB
  have hc : (x:ℂ)*(1-(r:ℂ)*x)*((x:ℂ)-b)^m+((x:ℂ)-r)*(1-(b:ℂ)*x)^m=0 := by rw [hBc]; ring
  have hg : 0<1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr1) (by linarith:0<1+r)]
  have hxi : x⁻¹ ≠ x := by
    have : 1 < x⁻¹ := by rwa [one_lt_inv₀ hx]
    linarith
  obtain ⟨Q,hmon,hdeg,hf,_⟩ := interior_construct_denominator m (r:ℂ) t b x
    (Complex.ofReal_ne_zero.mpr hr.ne') (by exact_mod_cast hg.ne') (Complex.ofReal_ne_zero.mpr hx.ne')
    (by exact_mod_cast hxi) hLc hBc
  have Hq (i) : Q.IsRoot (z i) := by
    have hh := hn i
    rw [IsRoot,hf,eval_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (interior_circle_cancel_nonzero hrab ht (hu i))
  have Qnodes := interior_nodes_factor Q hmon hdeg z H.distinct Hq
  refine ⟨by rwa [← Qnodes],?_⟩
  intro i
  have hsp : 0 < interiorAngularSpeed m r b (z i) :=
    interior_phase_pos m hr hr1 hb hx hxr (hu i) (by simpa [IsRoot] using hn i) hc
  have hrm := interior_nodal_residue hrab hb (hu i) Q hf (Hq i) hsp
  have hu' := numerator_eval_unmarked (r:ℂ) t z u i
  rw [hp,eval_pow,eval_sub,eval_X,eval_C,← Qnodes] at hu'
  have hch : z i-(b:ℂ) ≠ 0 := by
    intro e
    have h0 := hu i
    rw [sub_eq_zero.mp e,Complex.norm_real,Real.norm_eq_abs] at h0
    exact hb.ne h0
  have hnon : ((X-C (r:ℂ))*Q).derivative.eval (z i) ≠ 0 := by
    intro e
    rw [e,mul_zero] at hu'
    exact (pow_ne_zero _ hch) hu'
  exact Complex.ofReal_injective (mul_right_cancel₀ hnon (hu'.symm.trans hrm))
end WeightedRadius

end
end

/-! ## InteriorExact -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

/-- At every noncentral interior marked point on the real radius, the stated
value is an attained maximum of actual nearest-zero distances. -/
theorem interior_greatest {m : ℕ} (hm : 0<m) {r t : ℝ} (hr : 0<r) (hr1 : r<1)
    (ht : 0<t) (ht1 : t<1) :
    IsGreatest (nearestDistances m (r:ℂ) t) (interiorSharpRadius m r t) := by
  by_cases hm1 : m=1
  · subst m
    rw [interior_radius_one hr hr1 ht ht1]
    exact one_pole_greatest r t hr.le hr1.le ht ht1
  let x := interiorAnchor r t
  let q := (interiorLevel r x)^(1/(m:ℝ))
  let b := interiorTip x q
  obtain ⟨hx,hxr,_,_,_⟩ := interior_anchor_parameters hr hr1 ht ht1
  obtain ⟨_,_,_,hbx,_⟩ := interior_tip_parameters hm hr hr1 ht ht1
  obtain ⟨z,u,H,heq⟩ := interior_attainment (m:=m) (by omega) hr hr1 ht ht1
  change numerator (r:ℂ) t z u = (X-C (b:ℂ))^m at heq
  have hbr : b<r := lt_trans hbx hxr
  have hd : ‖(r:ℂ)-(b:ℂ)‖ = interiorSharpRadius m r t := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hbr)]
    rfl
  apply isGreatest_nearestDistances
  · exact fun _ _ h => interior_sharp_upper hm hr hr1 ht ht1 h
  · refine ⟨z,u,H,⟨(b:ℂ),?_,hd⟩,?_⟩
    · rw [heq]
      simp [Polynomial.IsRoot,hm.ne']
    · intro w hw
      rw [heq] at hw
      have hw' : (w-(b:ℂ))^m=0 := by simpa [Polynomial.IsRoot] using hw
      rw [sub_eq_zero.mp (pow_eq_zero hw'),hd]

theorem envelope_interior {m : ℕ} (hm : 0<m) {r t : ℝ} (hr : 0<r) (hr1 : r<1)
    (ht : 0<t) (ht1 : t<1) :
    envelope m (r:ℂ) t = interiorSharpRadius m r t :=
  (interior_greatest hm hr hr1 ht ht1).csSup_eq

/-- The radius depends only on the modulus of the marked point. -/
theorem envelope_interior_complex {m : ℕ} (hm : 0<m) (a : ℂ) {t : ℝ}
    (ha : 0<‖a‖) (ha1 : ‖a‖<1) (ht : 0<t) (ht1 : t<1) :
    envelope m a t = interiorSharpRadius m ‖a‖ t := by
  let s : ℂ := (‖a‖:ℝ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hunit : ‖a/s‖=1 := by
    simp [s,Complex.norm_real,ha.ne']
  have he : a/s*s=a := div_mul_cancel₀ a hs
  calc
    _ = envelope m (a/s*s) t := by rw [he]
    _ = envelope m s t := envelope_rotation _ _ _ hunit
    _ = _ := envelope_interior hm ha ha1 ht ht1

/-- Positive normalized masses with the marked mass exactly 1/7 can
put every numerator zero more than one unit away from a mark at 3/4. -/
theorem seven_poles_beyond_one :
    ∃ (z : Fin 6 → ℂ) (u : Fin 6 → ℝ), Admissible ((3/4:ℝ):ℂ) (1/7) z u ∧
      ∀ w, (numerator ((3/4:ℝ):ℂ) (1/7) z u).IsRoot w → 1 < ‖((3/4:ℝ):ℂ)-w‖ := by
  obtain ⟨z,u,H,_,hmin⟩ := (interior_greatest (m:=6) (r:=3/4) (t:=1/7)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  have hlt : 1 < interiorSharpRadius 6 (3/4) (1/7) := by
    simpa only [interiorSharpRadius, Nat.cast_ofNat] using seven_pole_interior_radius_gt_one
  exact ⟨z,u,H,fun w hw => hlt.trans_le (hmin w hw)⟩

end WeightedRadius

end
end

/-! ## InteriorTwo -/

section

noncomputable section
namespace WeightedRadius

set_option maxHeartbeats 800000 in
/-- With two unmarked poles the sharp radius satisfies a quadratic in the original parameters. -/
theorem interior_radius_two_quadratic {r t : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (ht : 0 < t) (ht1 : t < 1) :
    (1+t)*(interiorSharpRadius 2 r t)^2 - 4*r*t*(interiorSharpRadius 2 r t)
      - t*(1+t)*(1-r^2) = 0 := by
  let x := interiorAnchor r t
  let c := interiorLevel r x
  let q := c^(1/((2:ℕ):ℝ))
  obtain ⟨hx,hxr,_,hc,_⟩ := interior_anchor_parameters hr hr1 ht ht1
  obtain ⟨hq,hq1,_,_,_⟩ := interior_tip_parameters (m:=2) (by decide) hr hr1 ht ht1
  obtain ⟨ha,hb⟩ := interior_level_equations hr hr1 ht ht1
  change c*x*(1-r*x) = r-x at ha
  change c*(t+(1-r*x)*(1-t))=t at hb
  change 0 < q at hq
  change q < 1 at hq1
  have hqc : q^2 = c := center_rpow_pow (m:=2) (by decide) hc.le
  rw [← hqc] at ha hb
  have hD : 0 < 1+x^2*q^2 := by positivity
  have hxs : x < 1 := hxr.trans hr1
  have hxq : x*q < 1 := (mul_lt_mul_of_pos_left hq1 hx).trans_le (by linarith)
  have hxq2 : x*q^2 < 1 := by
    have h : q^2 < q := by nlinarith [mul_pos hq (sub_pos.mpr hq1)]
    nlinarith only [hxq,mul_lt_mul_of_pos_left h hx]
  have hT : 1-x^2*q^4 ≠ 0 := by
    have hh := mul_pos (sub_pos.mpr hxq2) (by positivity : 0<1+x*q^2)
    nlinarith
  have hr' : r = x*(1+q^2)/(1+x^2*q^2) := by
    rw [eq_div_iff hD.ne']
    linear_combination -ha
  have ht' : t = q^2*(1-x^2)/(1-x^2*q^4) := by
    rw [eq_div_iff hT]
    rw [hr'] at hb
    field_simp [hD.ne'] at hb
    linear_combination -hb
  change (1+t)*(r-(x-q)/(1-x*q))^2 -4*r*t*(r-(x-q)/(1-x*q)) - t*(1+t)*(1-r^2)=0
  rw [ht',hr']
  have hqD : 1 + q^2 * x^2 ≠ 0 := by simpa only [mul_comm (q^2) (x^2)] using hD.ne'
  have hqT : 1 - q^4 * x^2 ≠ 0 := by simpa only [mul_comm (q^4) (x^2)] using hT
  have hqx : 1 - q*x ≠ 0 := by simpa only [mul_comm q x] using (sub_pos.mpr hxq).ne'
  field_simp [hD.ne', hT, (sub_pos.mpr hxq).ne', hqD, hqT, hqx]
  ring

/-- Explicit positive root of the sharp-radius quadratic for three poles. -/
theorem interior_radius_two {r t : ℝ} (hr : 0 < r) (hr1 : r < 1) (ht : 0 < t) (ht1 : t < 1) :
    interiorSharpRadius 2 r t =
      (2*r*t+Real.sqrt ((2*r*t)^2+t*(1+t)^2*(1-r^2)))/(1+t) := by
  let R := interiorSharpRadius 2 r t
  obtain ⟨hx,hxr,_,_,_⟩ := interior_anchor_parameters hr hr1 ht ht1
  obtain ⟨_,_,_,hb,_⟩ := interior_tip_parameters (m:=2) (by decide) hr hr1 ht ht1
  have hpos : 0<R := sub_pos.mpr (hb.trans hxr)
  have hquad := interior_radius_two_quadratic hr hr1 ht ht1
  change (1+t)*R^2 -4*r*t*R-t*(1+t)*(1-r^2)=0 at hquad
  have hgap : 0<1-r^2 := by nlinarith [mul_pos (sub_pos.mpr hr1) (by linarith : 0<1+r)]
  have hlin : 0<(1+t)*R - 2*r*t := by
    have hp : 0 < t*(1+t)*(1-r^2) := by positivity
    apply pos_of_mul_pos_right (a:=R) _ hpos.le
    nlinarith only [hp,hquad,mul_pos (mul_pos hr ht) hpos]
  have he : ((1+t)*R-2*r*t)^2 = (2*r*t)^2+t*(1+t)^2*(1-r^2) := by
    linear_combination (1+t)*hquad
  change R=_
  rw [← he,Real.sqrt_sq hlin.le,eq_div_iff (by positivity : 1+t ≠ 0)]
  ring

end WeightedRadius

end
end

/-! ## InteriorClassification -/

section

open Polynomial
open scoped BigOperators Polynomial
noncomputable section
namespace WeightedRadius

private theorem pure_evaluation_ratio {m : ℕ} {x b k : ℝ} (hx : 0<x) (hk : 0<k)
    (h : (x-b)^m = k*(1-x*b)^m) :
    let P := (X-C (b:ℂ))^m
    ‖P.eval (x:ℂ)‖ = k * ‖(x:ℂ)^m * P.eval ((x:ℂ)⁻¹)‖ := by
  have hx' : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have he : (x:ℂ)*((x:ℂ)⁻¹-(b:ℂ))=1-(x:ℂ)*(b:ℂ) := by
    rw [mul_sub,mul_inv_cancel₀ hx']
  have hc : ((x:ℂ)-(b:ℂ))^m=(k:ℂ)*(1-(x:ℂ)*(b:ℂ))^m := by exact_mod_cast h
  simp only [eval_pow,eval_sub,eval_X,eval_C]
  rw [← mul_pow,he,hc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]

/-- Equality in the interior radius determines the unmarked pole polynomial
and every individual mass, and these data suffice for equality. -/
theorem interior_classification_iff {m : ℕ} (hm : 0<m) {r t : ℝ}
    (hr : 0<r) (hr1 : r<1) (ht : 0<t) (ht1 : t<1)
    {z : Fin m → ℂ} {u : Fin m → ℝ} (H : Admissible (r:ℂ) t z u) :
    let x := interiorAnchor r t
    let q := (interiorLevel r x)^(1/(m:ℝ))
    let b := interiorTip x q
    (∀ w, (numerator (r:ℂ) t z u).IsRoot w → interiorSharpRadius m r t ≤ ‖(r:ℂ)-w‖) ↔
    (∀ i, ‖z i‖=1) ∧
      interiorLevelPoly m r b = interiorCancelPoly r t * ∏ i, (X-C (z i)) ∧
      ∀ i, u i=interiorMass m r t b (z i) := by
  let x := interiorAnchor r t
  let k := interiorLevel r x
  let q := k^(1/(m:ℝ))
  let b := interiorTip x q
  obtain ⟨hx,hxr,_,hk,_⟩ := interior_anchor_parameters hr hr1 ht ht1
  obtain ⟨hq,hq1,hbm,hbx,htip⟩ := interior_tip_parameters hm hr hr1 ht ht1
  obtain ⟨he,he'⟩ := interior_level_equations hr hr1 ht ht1
  have hbx' : b<r := lt_trans hbx hxr
  have hab : |b|<1 := abs_lt.mpr ⟨hbm,hbx'.trans hr1⟩
  constructor
  · intro hfar
    have hpow : q^m=k := center_rpow_pow hm.ne' hk.le
    have hbnd := interior_product_evaluation_bound r x k t z u hx hxr hr1 ht
      (fun i => (H.otherMass i).le) H.normalized H.otherDisk hk he he'
    have hbnd' : ‖(numerator (r:ℂ) t z u).eval (x:ℂ)‖ ≤ q^m * ‖(x:ℂ)^m * (numerator (r:ℂ) t z u).eval ((x:ℂ)⁻¹)‖ := by rwa [hpow]
    have hp := interior_confluent_of_eval_bound hx hxr hr1 hq hq1 (numerator (r:ℂ) t z u)
      (monic_numerator _ _ _ _ H.normalized) (natDegree_numerator _ _ _ _ H.normalized) hbnd' hfar
    change numerator (r:ℂ) t z u=(X-C (b:ℂ))^m at hp
    have hid : (x-b)^m = k*(1-x*b)^m := by
      have hs : 0<1-r*x := by nlinarith [mul_lt_mul_of_pos_left (lt_trans hxr hr1) hr]
      apply mul_left_cancel₀ (mul_pos hx hs).ne'
      calc
        _ = (r-x)*(1-b*x)^m := htip
        _ = _ := by change k*x*(1-r*x)=r-x at he; rw [← he]; ring
    have hu (i) : ‖z i‖=1 := by
      apply (H.otherDisk i).antisymm
      by_contra! hi
      have hh := interior_product_strict r x k t z u hx hxr hr1 ht (fun j => (H.otherMass j).le)
        H.normalized H.otherDisk hk he he' ⟨i,hi⟩
      rw [hp] at hh
      exact (pure_evaluation_ratio hx hk hid).not_lt hh
    exact ⟨hu,interior_circle_classification hm hr hr1 ht ht1 H hu hp⟩
  · rintro ⟨hu,hf,hw⟩ w hroot
    have hp := interior_power_of_canonical hr hr1 hab H hu hf hw
    rw [hp] at hroot
    have heq : (w-(b:ℂ))^m=0 := by simpa [Polynomial.IsRoot] using hroot
    rw [sub_eq_zero.mp (pow_eq_zero heq),← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hbx')]
    rfl

end WeightedRadius

end
end

/-! ## InteriorLimit -/

section

open Filter Topology
noncomputable section
namespace WeightedRadius

private theorem average_mass_root_limit :
    Tendsto (fun m : ℕ => (1/((m:ℝ)+1))^(1/(m:ℝ))) atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have H := (tendsto_rpow_div_mul_add (-1) 1 (-1) zero_ne_one).comp h
  apply H.congr
  intro m
  simp only [Function.comp_apply,one_mul,add_neg_cancel_right,neg_div]
  rw [one_div ((m:ℝ)+1), Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]

/-- For average marked mass the sharp distance approaches the diameter available
    from the mark, although the marked mass itself tends to zero. -/
theorem interior_average_mass_limit {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    Tendsto (fun m : ℕ => interiorSharpRadius m r (1/((m:ℝ)+1))) atTop (𝓝 (1+r)) := by
  let K := (1+r)/(1-r)
  have hK : 0<K := div_pos (by linarith) (sub_pos.mpr hr1)
  let U (m : ℕ) := (1/((m:ℝ)+1))^(1/(m:ℝ))
  have piece : ∀ᶠ m : ℕ in atTop,
      (1+r)-K*(1-U m) ≤ interiorSharpRadius m r (1/((m:ℝ)+1)) ∧
        interiorSharpRadius m r (1/((m:ℝ)+1)) ≤ 1+r := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
    let t := 1/((m:ℝ)+1)
    let x := interiorAnchor r t
    let C := interiorLevel r x
    let q := C^(1/(m:ℝ))
    have hmR : 0<(m:ℝ) := by exact_mod_cast hm
    have ht : 0<t := by dsimp [t]; positivity
    have ht1 : t<1 := (div_lt_one (by linarith)).2 (by linarith)
    obtain ⟨hx,hxr,_,hc,_⟩ := interior_anchor_parameters hr hr1 ht ht1
    obtain ⟨hq,hq1,hb,_,_⟩ := interior_tip_parameters hm hr hr1 ht ht1
    obtain ⟨_,he⟩ := interior_level_equations hr hr1 ht ht1
    change C*(t+(1-r*x)*(1-t))=t at he
    change 0<C at hc
    change 0<x at hx
    change x<r at hxr
    change 0<q at hq
    change q<1 at hq1
    change -1 < interiorTip x q at hb
    have htC : t ≤ C := by
      nlinarith only [he,mul_nonneg (mul_nonneg (mul_nonneg hc.le hr.le) hx.le) (sub_nonneg.mpr ht1.le)]
    have hUq : U m ≤ q := Real.rpow_le_rpow ht.le htC (by positivity)
    have hxq1 : x*q < r := (mul_lt_mul_of_pos_left hq1 hx).trans (by simpa using hxr)
    have hd := sub_pos.mpr (hxq1.trans hr1)
    have hfrac : (1+x)/(1-x*q) ≤ K := by
      apply div_le_div₀ (by linarith) (by linarith) (sub_pos.mpr hr1) (by linarith)
    have htip : 1+interiorTip x q = (1-q)*((1+x)/(1-x*q)) := by
      unfold interiorTip
      field_simp [hd.ne']; ring
    have hbnd : 1+interiorTip x q ≤ K*(1-U m) := by
      rw [htip,mul_comm K]
      exact mul_le_mul (sub_le_sub_left hUq 1) hfrac (div_nonneg (by linarith) hd.le)
        (sub_nonneg.mpr (hUq.trans hq1.le))
    change (1+r)-K*(1-U m) ≤ r-interiorTip x q ∧ r-interiorTip x q ≤ 1+r
    constructor <;> linarith
  have hu : Tendsto U atTop (𝓝 1) := average_mass_root_limit
  have lo : Tendsto (fun m => (1+r)-K*(1-U m)) atTop (𝓝 (1+r)) := by
    simpa using ((tendsto_const_nhds (x := 1+r)).sub
      ((tendsto_const_nhds (x := K)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hu)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
    (piece.mono fun _ H => H.1) (piece.mono fun _ H => H.2)

/-- The same limit for the extremum over the actual admissible configurations. -/
theorem envelope_average_mass_limit {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    Tendsto (fun m : ℕ => envelope m (r:ℂ) (1/((m:ℝ)+1))) atTop (𝓝 (1+r)) := by
  apply (interior_average_mass_limit hr hr1).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  exact (envelope_interior hm hr hr1 (by positivity)
    ((div_lt_one (by linarith)).2 (by linarith))).symm

end WeightedRadius

end
end

/-! ## Axiom audit -/

#print axioms WeightedRadius.polePoly_natDegree
#print axioms WeightedRadius.polePoly_monic
#print axioms WeightedRadius.eval_polePoly
#print axioms WeightedRadius.polePoly_one
#print axioms WeightedRadius.polePoly_unit
#print axioms WeightedRadius.clarkMass_pos
#print axioms WeightedRadius.polePoly_residue
#print axioms WeightedRadius.polePoly_simple
#print axioms WeightedRadius.polePoly_nodup
#print axioms WeightedRadius.clarkMass_one
#print axioms WeightedRadius.eval_derivative_linearFactors
#print axioms WeightedRadius.inverse_re_half
#print axioms WeightedRadius.re_sum_reciprocals
#print axioms WeightedRadius.sum_mapped_lt
#print axioms WeightedRadius.numerator_eq_sum
#print axioms WeightedRadius.monic_basis
#print axioms WeightedRadius.natDegree_basis
#print axioms WeightedRadius.natDegree_numerator_le
#print axioms WeightedRadius.coeff_numerator
#print axioms WeightedRadius.coeff_numerator_normalized
#print axioms WeightedRadius.monic_numerator
#print axioms WeightedRadius.natDegree_numerator
#print axioms WeightedRadius.phasePoint_zero
#print axioms WeightedRadius.phasePoint_norm
#print axioms WeightedRadius.phasePoint_two_pi
#print axioms WeightedRadius.first_phase_crossings
#print axioms WeightedRadius.interior_phase_nodes
#print axioms WeightedRadius.boundary_trace
#print axioms WeightedRadius.boundary_radius_pos
#print axioms WeightedRadius.boundary_reciprocal_witness
#print axioms WeightedRadius.boundary_disk
#print axioms WeightedRadius.boundary_upper
#print axioms WeightedRadius.boundary_equality
#print axioms WeightedRadius.boundary_equality_power
#print axioms WeightedRadius.nearest_exists
#print axioms WeightedRadius.isGreatest_nearestDistances
#print axioms WeightedRadius.interior_example_eval
#print axioms WeightedRadius.interior_example_roots
#print axioms WeightedRadius.interior_example_nearest
#print axioms WeightedRadius.numerator_eval_marked
#print axioms WeightedRadius.numerator_eval_unmarked
#print axioms WeightedRadius.residues_reconstruct
#print axioms WeightedRadius.enumerate_unmarked
#print axioms WeightedRadius.rigidity_of_nodal_values
#print axioms WeightedRadius.one_affine_zero
#print axioms WeightedRadius.one_pole_greatest
#print axioms WeightedRadius.one_pole_envelope
#print axioms WeightedRadius.center_rpow_pow
#print axioms WeightedRadius.marked_product_identity
#print axioms WeightedRadius.product_distance_bound
#print axioms WeightedRadius.envelope_product_bound
#print axioms WeightedRadius.numerator_eval_rotated
#print axioms WeightedRadius.nearestDistances_rotation
#print axioms WeightedRadius.envelope_rotation
#print axioms WeightedRadius.interior_phase_pos
#print axioms WeightedRadius.radius_parameters
#print axioms WeightedRadius.boundary_attainment
#print axioms WeightedRadius.confluent_nodes_on_level
#print axioms WeightedRadius.masses_unique
#print axioms WeightedRadius.center_witness_numerator
#print axioms WeightedRadius.center_nodes
#print axioms WeightedRadius.center_bound
#print axioms WeightedRadius.center_attainment
#print axioms WeightedRadius.interior_disk_farthest
#print axioms WeightedRadius.interior_anchor_parameters
#print axioms WeightedRadius.interior_nearest_of_eval_bound
#print axioms WeightedRadius.interior_tip_parameters
#print axioms WeightedRadius.interior_level_equations
#print axioms WeightedRadius.interior_confluent_of_eval_bound
#print axioms WeightedRadius.InteriorProof.cofactor_eq
#print axioms WeightedRadius.InteriorProof.mixed_affine
#print axioms WeightedRadius.InteriorProof.mobius_disk
#print axioms WeightedRadius.InteriorProof.coeff_le_eval_zero
#print axioms WeightedRadius.InteriorProof.mix_nz
#print axioms WeightedRadius.InteriorProof.scaled_eval
#print axioms WeightedRadius.InteriorProof.reflected_top
#print axioms WeightedRadius.interior_product_evaluation_bound
#print axioms WeightedRadius.boundary_classification_iff
#print axioms WeightedRadius.boundary_greatest
#print axioms WeightedRadius.envelope_boundary
#print axioms WeightedRadius.envelope_unit
#print axioms WeightedRadius.center_greatest
#print axioms WeightedRadius.envelope_center
#print axioms WeightedRadius.boundary_unit_threshold
#print axioms WeightedRadius.eval_interiorLevelPoly
#print axioms WeightedRadius.eval_interiorCancelPoly
#print axioms WeightedRadius.interior_construct_denominator
#print axioms WeightedRadius.interior_nodal_residue
#print axioms WeightedRadius.interior_circle_cancel_nonzero
#print axioms WeightedRadius.interior_nodes_factor
#print axioms WeightedRadius.interior_construct_witness
#print axioms WeightedRadius.interior_attainment
#print axioms WeightedRadius.seven_pole_interior_radius_gt_one
#print axioms WeightedRadius.interior_product_strict
#print axioms WeightedRadius.interior_radius_one
#print axioms WeightedRadius.interior_sharp_upper
#print axioms WeightedRadius.fixed_profile_strict
#print axioms WeightedRadius.interior_power_of_canonical
#print axioms WeightedRadius.interior_circle_signed_product
#print axioms WeightedRadius.interior_circle_nodes_on_level
#print axioms WeightedRadius.interior_circle_classification
#print axioms WeightedRadius.interior_greatest
#print axioms WeightedRadius.envelope_interior
#print axioms WeightedRadius.envelope_interior_complex
#print axioms WeightedRadius.seven_poles_beyond_one
#print axioms WeightedRadius.interior_radius_two_quadratic
#print axioms WeightedRadius.interior_radius_two
#print axioms WeightedRadius.interior_classification_iff
#print axioms WeightedRadius.interior_average_mass_limit
#print axioms WeightedRadius.envelope_average_mass_limit


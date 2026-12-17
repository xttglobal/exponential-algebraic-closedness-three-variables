/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeRegion

/-!
# The logarithm of a root has bounded real part

Apply the Cauchy bound to a polynomial and its reverse. The coefficient
estimates are uniform on the cone, including for the leading and constant
coefficients of every specialized polynomial.
-/

open MvPolynomial Metric Set
open scoped NNReal

namespace Eac3.Cone

lemma root_upper {Q s : ℝ} {N : ℕ} (hQ : 1 ≤ Q) (hs : 1 ≤ s) {p : Polynomial ℂ}
    (hp : p ≠ 0) (hb : ∀ j, p.coeff j ≠ 0 → 1 ≤ Q * ‖p.coeff j‖ ∧ ‖p.coeff j‖ ≤ Q * s^N)
    {w : ℂ} (hw : p.IsRoot w) : ‖w‖ ≤ (Q ^ 2 + 1) * s ^ N := by
  have hl := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlead : 1 ≤ Q * ‖p.leadingCoeff‖ := (hb _ hl).1
  have hmax : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤
      (⟨Q * s^N, by positivity⟩ : ℝ≥0) := by
    apply Finset.sup_le
    intro j _
    apply NNReal.coe_le_coe.mp
    change ‖p.coeff j‖ ≤ Q * s^N
    by_cases h : p.coeff j = 0
    · rw [h,norm_zero]; positivity
    exact (hb j h).2
  refine (NNReal.coe_le_coe.mpr (hw.norm_lt_cauchyBound hp).le).trans ?_
  rw [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one]
  rw [add_mul, one_mul]
  refine add_le_add ?_ (one_le_pow₀ hs)
  apply (div_le_iff₀ (norm_pos_iff.mpr hl)).mpr
  refine (NNReal.coe_le_coe.mpr hmax).trans ?_
  change Q * s^N ≤ Q^2 * s^N * ‖p.leadingCoeff‖
  calc
    _ ≤ Q * s^N * (Q * ‖p.leadingCoeff‖) := le_mul_of_one_le_right (by positivity) hlead
    _ = _ := by ring

lemma inverse_root {w : ℂ} {p : Polynomial ℂ} (hw : w ≠ 0) (hp : p.IsRoot w) :
    p.reverse.IsRoot w⁻¹ := by
  let := invertibleOfNonzero hw
  have he := Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id ℂ) w p
  rw [invOf_eq_inv, Polynomial.eval₂_id, Polynomial.eval₂_id] at he
  exact he.mpr hp

lemma log_upper {Q s : ℝ} {N : ℕ} (hQ : 1 ≤ Q) (hs : 1 ≤ s) {x : ℝ}
    (h : Real.exp x ≤ (Q ^ 2 + 1) * s ^ N) :
    x ≤ (Real.log (Q^2+1) + N) * (1 + Real.log s) := by
  have h1 := Real.log_le_log (Real.exp_pos _) h
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have h2 := Real.log_nonneg (show 1 ≤ Q^2 + 1 by nlinarith)
  nlinarith [mul_nonneg h2 (Real.log_nonneg hs)]

lemma root_log {Q s : ℝ} {N : ℕ} (hQ : 1 ≤ Q) (hs : 1 ≤ s) {p : Polynomial ℂ}
    (hp : p ≠ 0) (hb : ∀ j, p.coeff j ≠ 0 → 1 ≤ Q * ‖p.coeff j‖ ∧ ‖p.coeff j‖ ≤ Q * s^N)
    {w : ℂ} (hw : p.IsRoot (Complex.exp w)) :
    |w.re| ≤ (Real.log (Q^2+1) + N) * (1 + Real.log s) := by
  rw [abs_le, neg_le]
  constructor
  · have h' := inverse_root (Complex.exp_ne_zero _) hw
    rw [← Complex.exp_neg] at h'
    have hrev : p.reverse ≠ 0 := mt Polynomial.reverse_eq_zero.mp hp
    have h := root_upper (N := N) hQ hs hrev (by
      intro j
      rw [Polynomial.coeff_reverse]
      exact hb _) h'
    rw [Complex.norm_exp, Complex.neg_re] at h
    exact log_upper hQ hs h
  · have h := root_upper hQ hs hp hb hw
    rw [Complex.norm_exp] at h
    exact log_upper hQ hs h

end Eac3.Cone

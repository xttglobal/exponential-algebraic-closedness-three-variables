/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertRadial

/-!
# Growth rates at the two real ends

The slope of log |P(x,exp x)| is the largest t-exponent as x goes
to positive infinity and the smallest t-exponent as x goes to negative
infinity. If the numerator grows faster at either end, the ratio grows
at least exponentially.
-/

open Filter MvPolynomial
noncomputable section
namespace Eac3.Inert

variable {P Q : TPoly}

def Rate (P : TPoly) (x : ℂ → ℂ) (m : ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop, evalT (x R) P ≠ 0 ∧
    |Real.log ‖evalT (x R) P‖ - m*R| ≤ M * Real.log R

lemma rate_pos (hp : P ≠ 0) : Rate P id P.natDegree := by
  obtain ⟨M,hM,hu⟩ := radial_growth hp (v := 1) one_ne_zero
  refine ⟨M,hM,?_⟩
  filter_upwards [hu] with R h
  simpa only [id_eq,evalT_eq,mul_one] using h

lemma evalT_neg (P : TPoly) (R : ℝ) :
    evalT (-(R:ℂ)) P =
      (P.reverse.map (eval ![-(R:ℂ)])).eval (Complex.exp R) *
      Complex.exp (-(R:ℂ)) ^ P.natDegree := by
  let := invertibleOfNonzero (Complex.exp_ne_zero (-(R:ℂ)))
  have h := Polynomial.eval₂_reverse_mul_pow (eval ![-(R:ℂ)]) (Complex.exp (-(R:ℂ))) P
  rw [invOf_eq_inv,← Complex.exp_neg,neg_neg] at h
  rw [Polynomial.eval_map]
  exact h.symm

lemma rate_neg (hp : P ≠ 0) : Rate P (fun z => -z) (-(P.natTrailingDegree:ℝ)) := by
  obtain ⟨M,hM,hu⟩ := radial_growth (mt Polynomial.reverse_eq_zero.mp hp) (v := -1)
    (neg_ne_zero.mpr one_ne_zero)
  refine ⟨M,hM,?_⟩
  filter_upwards [hu] with R h
  simp only [mul_neg,mul_one] at h
  rw [evalT_neg]
  have he := pow_ne_zero P.natDegree (Complex.exp_ne_zero (-(R:ℂ)))
  refine ⟨mul_ne_zero h.1 he,?_⟩
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h.1) (norm_ne_zero_iff.mpr he),
    norm_pow,Real.log_pow,Complex.norm_exp,Real.log_exp,Complex.neg_re,Complex.ofReal_re]
  convert h.2 using 2
  have hh : (P.natDegree:ℝ) = P.reverse.natDegree + (P.natTrailingDegree:ℝ) := by
    exact_mod_cast P.natDegree_eq_reverse_natDegree_add_natTrailingDegree
  rw [hh]
  ring

lemma compare_rate {x : ℂ → ℂ} {m n : ℝ} (hx : x = id ∨ x = (fun z => -z))
    (hp : Rate P x m) (hq : Rate Q x n) (h : n < m) : Fast P Q := by
  obtain ⟨A,hA,hp⟩ := hp
  obtain ⟨B,hB,hq⟩ := hq
  let c := (m-n)/2
  have hc : 0 < c := by unfold c; linarith
  refine ⟨x,c,hx.imp_right Or.inl,hc,?_⟩
  filter_upwards [hp,hq,eventually_ge_atTop (1:ℝ),
    Real.isLittleO_log_id_atTop.bound (div_pos hc (add_pos hA hB))] with R hp' hq' hR hh
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hR),id_eq,Real.norm_of_nonneg (by linarith)] at hh
  have hu := mul_le_mul_of_nonneg_left hh (add_pos hA hB).le
  rw [← mul_assoc,mul_div_cancel₀ _ (add_pos hA hB).ne'] at hu
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hq'.1))
    (norm_pos_iff.mpr hp'.1),Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hq'.1),
    Real.log_exp]
  unfold c at *
  linarith [(abs_le.mp hp'.2).1,(abs_le.mp hq'.2).2]

lemma exponents_nested (hp : P ≠ 0) (hq : Q ≠ 0) (h : ¬Fast P Q) :
    P.natDegree ≤ Q.natDegree ∧ Q.natTrailingDegree ≤ P.natTrailingDegree := by
  constructor
  · by_contra! hlt
    exact h (compare_rate (Or.inl rfl) (rate_pos hp) (rate_pos hq) (by exact_mod_cast hlt))
  · by_contra! hlt
    exact h (compare_rate (Or.inr rfl) (rate_neg hp) (rate_neg hq)
      (neg_lt_neg (by exact_mod_cast hlt)))

end Eac3.Inert

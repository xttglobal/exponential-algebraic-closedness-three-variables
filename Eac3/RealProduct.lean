/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# No cancellation on separated rays

If the argument is uniformly separated from the directions of all roots,
each term is bounded by a fixed multiple of the polynomial value. The
estimate is stable under small relative changes of the coefficients.
-/

namespace Eac3.RealCase

open Polynomial

variable {p q : ℂ[X]} {t : ℂ} {d : ℝ}

lemma term_step {z : ℂ} {K : ℝ} (h : ∀ i, ‖p.coeff i‖ * ‖t‖ ^ i ≤ K) (hK : 0 ≤ K) (i : ℕ) :
    ‖((X - C z) * p).coeff i‖ * ‖t‖ ^ i ≤ (‖t‖ + ‖z‖) * K := by
  rw [sub_mul,coeff_sub,coeff_C_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)) ?_
  rw [add_mul,add_mul,norm_mul,mul_assoc ‖z‖]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))
  cases i with
  | zero => rw [coeff_X_mul_zero,norm_zero,zero_mul]; positivity
  | succ i =>
    rw [coeff_X_mul,pow_succ,← mul_assoc,mul_comm _ ‖t‖]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

lemma term_lower (hd : 0 < d) (hp : p ≠ 0)
    (hs : ∀ z, p.IsRoot z → d * (‖t‖ + ‖z‖) ≤ ‖t-z‖) :
    ∀ i, ‖p.coeff i‖ * ‖t‖ ^ i ≤ (d⁻¹)^p.natDegree * ‖p.eval t‖ := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases hn : n = 0
    · have he := eq_C_of_natDegree_eq_zero (hdeg.trans hn)
      intro i
      rw [he,hn,pow_zero,one_mul,eval_C,coeff_C]
      split
      · subst i; simp
      · simp
    have hpos := Nat.pos_of_ne_zero hn
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root p
      (natDegree_pos_iff_degree_pos.mp (hdeg.symm ▸ hpos)).ne'
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
    have hq0 : q ≠ 0 := fun h => hp (by rw [hq,h,mul_zero])
    have hn' : n = 1 + q.natDegree := by
      rw [← hdeg,hq,natDegree_mul (X_sub_C_ne_zero _) hq0,natDegree_X_sub_C]
    have hb := ih q.natDegree (by omega) hq0 (fun y hy => hs y (by
      rw [hq,IsRoot.def,eval_mul,show q.eval y = 0 from hy,mul_zero])) rfl
    intro i
    rw [hq,hn',eval_mul,eval_sub,eval_X,eval_C,norm_mul,pow_add,pow_one]
    refine le_trans (term_step (z := z) hb (by positivity) i) ?_
    have hsep : ‖t‖ + ‖z‖ ≤ d⁻¹ * ‖t-z‖ := (le_inv_mul_iff₀ hd).mpr (hs z hz)
    refine le_trans (mul_le_mul_of_nonneg_right hsep (by positivity)) ?_
    exact le_of_eq (by ring)

def Relative (p q : ℂ[X]) (ε : ℝ) : Prop :=
  ∀ i, ‖q.coeff i - p.coeff i‖ ≤ ε * ‖p.coeff i‖

open scoped BigOperators

lemma eval_bound {N : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i ∈ p.support, i ≤ N ∧ ‖p.coeff i‖ * ‖t‖ ^ i ≤ K) :
    ‖p.eval t‖ ≤ (N+1:ℝ) * K := by
  have hs : p.support ⊆ Finset.range (N+1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (h i hi).1)
  rw [eval_eq_sum,sum_def]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_card_nsmul _ _ K ?_) ?_)
  · intro i hi
    rw [norm_mul,norm_pow]
    exact (h i hi).2
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_range _).le

lemma close_eval {N : ℕ} {A ε : ℝ} (hN : p.natDegree ≤ N) (hA : 0 < A) (hε : 0 < ε)
    (hsmall : (N+1:ℝ)*ε*A ≤ 1/2)
    (h : ∀ i, ‖p.coeff i‖ * ‖t‖ ^ i ≤ A * ‖p.eval t‖)
    (hr : Relative p q ε) : ‖q.eval t - p.eval t‖ ≤ ‖p.eval t‖ / 2 := by
  have he (i) (hi : i ∈ (q - p).support) :
      i ≤ N ∧ ‖(q-p).coeff i‖ * ‖t‖ ^ i ≤ ε * (A * ‖p.eval t‖) := by
    have hne : p.coeff i ≠ 0 := by
      intro he
      have hu := hr i
      rw [he,norm_zero,mul_zero] at hu
      exact mem_support_iff.mp hi (by rw [coeff_sub,he]; exact norm_eq_zero.mp (le_antisymm hu (norm_nonneg _)))
    refine ⟨(le_natDegree_of_mem_supp _ (mem_support_iff.mpr hne)).trans hN,?_⟩
    rw [coeff_sub]
    refine le_trans (mul_le_mul_of_nonneg_right (hr i) (by positivity)) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i) hε.le
  rw [← eval_sub]
  refine le_trans (eval_bound (by positivity) he) ?_
  linarith [mul_le_mul_of_nonneg_right hsmall (norm_nonneg (p.eval t))]

lemma log_close {a b : ℂ} (ha : a ≠ 0) (h : ‖b - a‖ ≤ ‖a‖ / 2) :
    b ≠ 0 ∧ |Real.log ‖b‖ - Real.log ‖a‖| ≤ Real.log 2 := by
  have ha' := norm_pos_iff.mpr ha
  have hl := norm_sub_norm_le a b
  rw [norm_sub_rev] at hl
  have hb : 0 < ‖b‖ := by linarith
  have h1 := Real.log_le_log ha' (show ‖a‖ ≤ 2 * ‖b‖ by linarith)
  have h2 := Real.log_le_log hb (show ‖b‖ ≤ 2 * ‖a‖ by linarith [norm_sub_norm_le b a])
  rw [Real.log_mul (by norm_num) hb.ne'] at h1
  rw [Real.log_mul (by norm_num) ha'.ne'] at h2
  exact ⟨norm_pos_iff.mp hb,abs_le.mpr ⟨by linarith,by linarith⟩⟩

lemma eval_ratio {t' : ℂ} {N : ℕ} {A : ℝ} (hN : p.natDegree ≤ N) (hA : 0 < A)
    (h : ∀ i, ‖p.coeff i‖ * ‖t‖ ^ i ≤ A * ‖p.eval t‖)
    (ht : ‖t'‖ ≤ Real.exp 1 * ‖t‖) :
    ‖p.eval t'‖ ≤ ((N+1:ℝ) * ((Real.exp 1)^N * A)) * ‖p.eval t‖ := by
  rw [mul_assoc,mul_assoc]
  refine eval_bound (by positivity) fun i hi => ?_
  have hi' := (le_natDegree_of_mem_supp _ hi).trans hN
  refine ⟨hi',?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht i)
    (norm_nonneg _)) ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul (pow_le_pow_right₀ (Real.one_le_exp_iff.mpr zero_le_one) hi') (h i)
    (by positivity) (by positivity)

end Eac3.RealCase

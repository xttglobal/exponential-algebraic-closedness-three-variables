/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Estimates for a polynomial at a large argument

When the nonzero coefficients have norms between R⁻ᴺ and Rᴺ and there
are at most R terms, an argument of norm at least R^(2N+2) separates
the leading term from all the lower terms.
-/

namespace Eac3.Leg

open Polynomial

variable {R : ℝ} {N : ℕ} {p : ℂ[X]} {t : ℂ}

lemma growth_bounds (hR : 2 ≤ R) (hp : p ≠ 0) (hc : (p.support.card : ℝ) ≤ R)
    (hb : ∀ i ∈ p.support, (R ^ N)⁻¹ ≤ ‖p.coeff i‖ ∧ ‖p.coeff i‖ ≤ R ^ N)
    (ht : R ^ (2 * N + 2) ≤ ‖t‖) :
    ‖t‖ ^ p.natDegree / R ^ (N + 1) ≤ ‖p.eval t‖ ∧
      ‖p.eval t‖ ≤ R ^ (N + 1) * ‖t‖ ^ p.natDegree := by
  have hr : 0 < R := by linarith
  have ht1 : 1 ≤ ‖t‖ := (one_le_pow₀ (show 1 ≤ R by linarith)).trans ht
  have ht0 : 0 < ‖t‖ := lt_of_lt_of_le zero_lt_one ht1
  let a := fun i => p.coeff i * t ^ i
  have hs : p.eval t = ∑ i ∈ p.support, a i := by rw [eval_eq_sum,sum_def]
  have hn := natDegree_mem_support_of_ne_zero hp
  constructor
  · let L := ‖t‖ ^ p.natDegree / R ^ (N + 1)
    have hl : 2 * L ≤ ‖a p.natDegree‖ := by
      unfold a L
      rw [norm_mul,norm_pow,pow_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb _ hn).1 (by positivity))
      field_simp
      nlinarith [show 0 ≤ ‖t‖ ^ p.natDegree by positivity]
    have hrest : ‖∑ i ∈ p.support.erase p.natDegree, a i‖ ≤ L := by
      have hs' (i) (hi : i ∈ p.support.erase p.natDegree) :
          ‖a i‖ ≤ R ^ N * ‖t‖ ^ p.natDegree / ‖t‖ := by
        obtain ⟨hi',hi⟩ := Finset.mem_erase.mp hi
        have hlt := lt_of_le_of_ne (le_natDegree_of_mem_supp _ hi) hi'
        rw [le_div_iff₀ ht0]
        unfold a
        rw [norm_mul,norm_pow,mul_assoc,← pow_succ]
        exact mul_le_mul (hb i hi).2 (pow_le_pow_right₀ ht1 hlt) (by positivity) (by positivity)
      calc
        _ ≤ ∑ i ∈ p.support.erase p.natDegree, ‖a i‖ := norm_sum_le _ _
        _ ≤ _ := by
          refine le_trans (Finset.sum_le_card_nsmul _ _ _ hs') ?_
          rw [nsmul_eq_mul]
          have hc' : ((p.support.erase p.natDegree).card : ℝ) ≤ R :=
            le_trans (by exact_mod_cast Finset.card_erase_le) hc
          refine le_trans (mul_le_mul_of_nonneg_right hc' (by positivity)) ?_
          unfold L
          field_simp
          rw [show 2 * N + 2 = (N + 1) + (N + 1) by omega,pow_add,pow_succ] at ht
          rw [pow_succ]
          linarith
    rw [Finset.sum_erase_eq_sub hn, ← hs] at hrest
    have htri := norm_sub_le (p.eval t) (p.eval t - a p.natDegree)
    rw [sub_sub_cancel] at htri
    change L ≤ _
    linarith
  · rw [hs]
    have hall (i) (hi : i ∈ p.support) : ‖a i‖ ≤ R ^ N * ‖t‖ ^ p.natDegree := by
      unfold a
      rw [norm_mul,norm_pow]
      exact mul_le_mul (hb i hi).2 (pow_le_pow_right₀ ht1 (le_natDegree_of_mem_supp _ hi))
        (by positivity) (by positivity)
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_card_nsmul _ _ _ hall) ?_)
    rw [nsmul_eq_mul,pow_succ]
    apply le_trans (mul_le_mul_of_nonneg_right hc (by positivity))
    exact le_of_eq (by ring)

theorem growth (hR : 2 ≤ R) (hp : p ≠ 0) (hc : (p.support.card : ℝ) ≤ R)
    (hb : ∀ i ∈ p.support, (R ^ N)⁻¹ ≤ ‖p.coeff i‖ ∧ ‖p.coeff i‖ ≤ R ^ N)
    (ht : R ^ (2 * N + 2) ≤ ‖t‖) :
    p.eval t ≠ 0 ∧ |Real.log ‖p.eval t‖ - p.natDegree * Real.log ‖t‖| ≤
      (N + 1 : ℝ) * Real.log R := by
  have hr : 0 < R := by linarith
  have ht0 : 0 < ‖t‖ := lt_of_lt_of_le (by positivity) ht
  obtain ⟨hl,hu⟩ := growth_bounds hR hp hc hb ht
  have hl' := Real.log_le_log (by positivity) hl
  have hn : 0 < ‖p.eval t‖ := lt_of_lt_of_le (by positivity) hl
  have hu' := Real.log_le_log hn hu
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hl'
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hu'
  push_cast at hl' hu'
  exact ⟨norm_pos_iff.mp hn,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Eac3.Leg

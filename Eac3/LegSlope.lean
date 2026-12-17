/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# A finite list of logarithmic slopes for polynomial roots

A coefficient of weight d has logarithmic size d u up to an additive
error L.  At a nonzero root, two terms are within a fixed factor of
the maximal term.  Their two integral weights give a rational slope.
-/

namespace Eac3.Leg

open Polynomial

noncomputable section

def slope (d : ℕ → ℕ) (i j : ℕ) : ℚ := ((d i : ℚ) - d j) / ((j : ℚ) - i)

def slopes (s : Finset ℕ) (d : ℕ → ℕ) : Finset ℚ :=
  (s ×ˢ s).image fun ij => slope d ij.1 ij.2

variable {p : ℂ[X]} {x : ℂ} {u L : ℝ} {d : ℕ → ℕ}

lemma log_term {i : ℕ} (hi : i ∈ p.support) (hx : x ≠ 0) :
    Real.log ‖p.coeff i * x ^ i‖ = Real.log ‖p.coeff i‖ + i * Real.log ‖x‖ := by
  rw [norm_mul,norm_pow,Real.log_mul (norm_ne_zero_iff.mpr (mem_support_iff.mp hi))
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)),Real.log_pow]

/-- For any particular term there is another term at least as large
up to a factor equal to the number of terms. -/
lemma competing_term (hr : p.IsRoot x) (hx : x ≠ 0) {i : ℕ} (hi : i ∈ p.support) :
    ∃ j ∈ p.support, j ≠ i ∧
      Real.log ‖p.coeff i * x ^ i‖ ≤ Real.log p.support.card + Real.log ‖p.coeff j * x ^ j‖ := by
  let a := fun j => p.coeff j * x ^ j
  have hsum : ∑ j ∈ p.support, a j = 0 := by
    rw [IsRoot.def,eval_eq_sum,sum_def] at hr
    exact hr
  have hs : ∑ j ∈ p.support.erase i, a j = -a i := by
    rw [Finset.sum_erase_eq_sub hi,hsum,zero_sub]
  have ha {j} (hj : j ∈ p.support) : a j ≠ 0 :=
    mul_ne_zero (mem_support_iff.mp hj) (pow_ne_zero _ hx)
  have hne : (p.support.erase i).Nonempty := by
    by_contra! he
    rw [he,Finset.sum_empty] at hs
    exact ha hi (neg_eq_zero.mp hs.symm)
  obtain ⟨j,hj,hjmax⟩ := Finset.exists_max_image _ (fun j => ‖a j‖) hne
  obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
  have hl : ‖a i‖ ≤ (p.support.card : ℝ) * ‖a j‖ := by
    calc
      _ = ‖∑ j ∈ p.support.erase i, a j‖ := by rw [hs,norm_neg]
      _ ≤ ∑ j ∈ p.support.erase i, ‖a j‖ := norm_sum_le _ _
      _ ≤ (p.support.erase i).card • ‖a j‖ := Finset.sum_le_card_nsmul _ _ _ hjmax
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact_mod_cast (Finset.card_erase_le (s := p.support) (a := i))
  have hcard : 0 < p.support.card := Finset.card_pos.mpr ⟨i,hi⟩
  have hlog := Real.log_le_log (norm_pos_iff.mpr (ha hi)) hl
  rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr (ha hj'))] at hlog
  exact ⟨j,hj',hji,hlog⟩

private lemma gap_ge_one {i j : ℕ} (h : j ≠ i) : 1 ≤ |(j : ℝ) - i| := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [abs_sub_comm]
    have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i from h)
    exact le_trans (by linarith : 1 ≤ (i : ℝ) - j) (le_abs_self _)
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from h)
    exact le_trans (by linarith : 1 ≤ (j : ℝ) - i) (le_abs_self _)

lemma near_slope (hp : p ≠ 0) (hr : p.IsRoot x) (hx : x ≠ 0)
    (hb : ∀ i ∈ p.support, |Real.log ‖p.coeff i‖ - d i * u| ≤ L) :
    ∃ a ∈ slopes p.support d,
      |Real.log ‖x‖ - (a : ℝ) * u| ≤ 2 * L + Real.log p.support.card := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image p.support
    (fun i => Real.log ‖p.coeff i * x ^ i‖) (support_nonempty.mpr hp)
  obtain ⟨j,hj,hji,hij⟩ := competing_term hr hx hi
  have hji' := hmax j hj
  rw [log_term hi hx,log_term hj hx] at hij hji'
  have hc : 0 ≤ Real.log p.support.card := Real.log_nonneg
    (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨i,hi⟩))
  refine ⟨slope d i j,Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩,?_⟩
  have hz : (j : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hji)
  have he : ((j : ℝ) - i) * ((slope d i j : ℝ) * u) = ((d i : ℝ) - d j) * u := by
    unfold slope
    push_cast
    field_simp
  refine le_trans (le_mul_of_one_le_left (abs_nonneg _) (gap_ge_one hji)) ?_
  rw [← abs_mul,mul_sub,he,abs_le]
  obtain ⟨hi1,hi2⟩ := abs_le.mp (hb i hi)
  obtain ⟨hj1,hj2⟩ := abs_le.mp (hb j hj)
  constructor <;> linarith

end
end Eac3.Leg

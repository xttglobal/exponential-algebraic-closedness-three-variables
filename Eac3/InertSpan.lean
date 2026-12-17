/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertDisk
import Eac3.DepPhase

/-!
# The phase differences control both remaining coordinates

Two independent differences give an invertible two by two matrix.
Its inverse works uniformly on every sheet and for every radius.
-/

open MvPolynomial
noncomputable section
namespace Eac3.Inert

variable {s : Finset Exponent}

lemma diff_eval (i j : Exponent) (b : BasePoint) :
    eval b (phase i) - eval b (phase j) =
      (diff i j 0 : ℂ) * addCoords b 1 + (diff i j 1 : ℂ) * addCoords b 2 := by
  rw [eval_phase,eval_phase]
  simp only [diff,Int.cast_sub,Int.cast_natCast]
  ring

lemma linear_bound {a b c d : ℂ} (h : a*d - b*c ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {y z : ℂ} {D : ℝ}, 0 ≤ D → ‖a*y + b*z‖ ≤ D → ‖c*y + d*z‖ ≤ D →
      ‖y‖ ≤ K*D ∧ ‖z‖ ≤ K*D := by
  let M := ‖a*d - b*c‖⁻¹
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨M * max (‖d‖ + ‖b‖) (‖a‖ + ‖c‖),by positivity,?_⟩
  intro y z D hD h₁ h₂
  have aux {v u w r t : ℂ} (he : (a*d-b*c)*v = u*r - w*t)
      (hr : ‖r‖ ≤ D) (ht : ‖t‖ ≤ D) :
      ‖v‖ ≤ M*(‖u‖+‖w‖)*D := by
    calc
      _ = M * ‖(a*d-b*c)*v‖ := by
        unfold M
        rw [norm_mul,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h),one_mul]
      _ ≤ M * (‖u‖*D + ‖w‖*D) := by
        rw [he]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hm
        rw [norm_mul,norm_mul]
        gcongr
      _ = _ := by ring
  constructor
  · refine (aux (u := d) (w := b) (by ring) h₁ h₂).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (aux (u := a) (w := c) (by ring) h₂ h₁).trans ?_
    gcongr
    exact le_max_right _ _

lemma span_bound (hs : fullSupport s) {G : Test}
    (hG : G = X (.inl 1) ∨ G = X (.inl 2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {b : BasePoint} {D : ℝ}, 0 ≤ D →
      Differences (fun i : s => i.val) b D → ‖eval b G‖ ≤ K*D := by
  obtain ⟨i,j,hij⟩ := hs 0 1 (by simp)
  have h0 : diff i j 0 ≠ 0 := by simpa [diff] using hij
  obtain ⟨k,l,hkl⟩ := hs (diff i j 0) (diff i j 1) (.inl h0)
  have hdet : (diff k l 0 : ℂ) * diff i j 1 - (diff k l 1 : ℂ) * diff i j 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    change diff k l 0 * diff i j 1 ≠ diff k l 1 * diff i j 0 at hkl
    exact_mod_cast hkl
  obtain ⟨K,hK,h⟩ := linear_bound hdet
  refine ⟨K,hK,fun {b D} hD hd => ?_⟩
  have h₁ := hd k l
  have h₂ := hd i j
  rw [diff_eval] at h₁ h₂
  have hh := h hD h₁ h₂
  rcases hG with rfl|rfl
  · rw [eval_X]; exact hh.1
  · rw [eval_X]; exact hh.2

end Eac3.Inert

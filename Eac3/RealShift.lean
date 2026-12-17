/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealTests
import Eac3.TubeZero

/-!
# Real and imaginary displacements on a sheet

The centre fixes the imaginary parts and takes the last two real parts
of the logarithm. The real slope sees no purely imaginary displacement
in the real part of its value.
-/

open Set Metric

noncomputable section
namespace Eac3.RealCase

def centre (a : YSpace) (w : ZSpace) : YSpace :=
  fun i => a i + ((w i.succ).re : ℂ)

def slopeValue (g : Fin 2 → ℝ) (u : YSpace) : ℂ := ∑ i, (g i : ℂ) * u i

def slopeNorm (g : Fin 2 → ℝ) : ℝ := ∑ i, |g i|

lemma slopeNorm_nonneg (g : Fin 2 → ℝ) : 0 ≤ slopeNorm g :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma slopeValue_sub (g : Fin 2 → ℝ) (u v : YSpace) :
    slopeValue g (u-v) = slopeValue g u - slopeValue g v := by
  simp [slopeValue,mul_sub,Finset.sum_sub_distrib]

lemma slopeValue_re (g : Fin 2 → ℝ) (u : YSpace) :
    (slopeValue g u).re = ∑ i, g i * (u i).re := by
  simp [slopeValue]

lemma slopeValue_norm (g : Fin 2 → ℝ) (u : YSpace) :
    ‖slopeValue g u‖ ≤ slopeNorm g * ‖u‖ := by
  rw [slopeNorm,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (abs_nonneg _)

lemma slopeValue_re_bound (g : Fin 2 → ℝ) (u : YSpace) {r : ℝ}
    (h : ∀ i, |(u i).re| ≤ r) : |(slopeValue g u).re| ≤ slopeNorm g * r := by
  rw [slopeValue_re,slopeNorm,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

lemma centre_re {a : YSpace} (ha : ∀ i, (a i).re = 0) (w : ZSpace) (i : Fin 2) :
    (centre a w i).re = (w i.succ).re := by simp [centre,ha]

lemma centre_lip (a : YSpace) (x y : ZSpace) : ‖centre a x - centre a y‖ ≤ ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simp only [centre,Pi.sub_apply,add_sub_add_left_eq_sub,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (x-y) i.succ)

lemma tail_lip (x y : ZSpace) : ‖Fin.tail x - Fin.tail y‖ ≤ ‖x-y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm (x-y) i.succ

lemma initial_shift (a : YSpace) (ha : ∀ i, (a i).re = 0) (w : ZSpace) :
    ∃ d : YSpace, ‖d‖ ≤ Real.pi ∧ (∀ i, (d i).re = 0) ∧ cexp (centre a w + d) = cexp (Fin.tail w) := by
  let t := fun i : Fin 2 => w i.succ - centre a w i
  let d := fun i => Complex.log (Complex.exp (t i))
  have h0 (i) : (d i).re = 0 := by
    simp [d,Complex.log_re,Complex.norm_exp,t,centre_re ha]
  refine ⟨d,?_,h0,?_⟩
  · apply (pi_norm_le_iff_of_nonneg Real.pi_pos.le).mpr
    intro i
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [h0,abs_zero,zero_add]
    simpa only [d,Complex.log_im] using Complex.abs_arg_le_pi (Complex.exp (t i))
  · funext i
    change Complex.exp (centre a w i + Complex.log (Complex.exp (t i))) = Complex.exp (w i.succ)
    rw [Complex.exp_add,Complex.exp_log (Complex.exp_ne_zero _),← Complex.exp_add]
    simp [t]

end Eac3.RealCase

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealPeriod

/-!
# Corrections for the logarithmic section

First match the exponentials of the two free coordinates. Then correct
the first equation up to an arbitrarily small error by changing a period
in a coordinate with irrational slope.
-/

open Set Metric

noncomputable section
namespace Eac3.RealCase

theorem choose_correction (g : Fin 2 → ℝ) (hg : ∃ i, Irrational (g i))
    {η : ℝ} (hη : 0 < η) :
    ∃ P : ℝ, 0 < P ∧ ∀ (a : YSpace) (w : ZSpace) (l : ℂ),
      (∀ i, (a i).re = 0) → l.re = (w 0).re →
      ∃ (d : YSpace) (p : ℂ), ‖d‖ ≤ P ∧ (∀ i, (d i).re = 0) ∧
        cexp (centre a w + d) = cexp (Fin.tail w) ∧ Complex.exp p = 1 ∧ p.re = 0 ∧
        ‖l + slopeValue g d - w 0 - p‖ < η := by
  obtain ⟨i,hi⟩ := hg
  obtain ⟨K,hK,hc⟩ := cancel_imaginary hi hη
  refine ⟨Real.pi + K, by positivity, fun a w l ha hl => ?_⟩
  obtain ⟨d,hd,hd',hde⟩ := initial_shift a ha w
  obtain ⟨n,p,hn,hp,hp',he⟩ := hc (l + slopeValue g d - w 0)
    (by simp [slopeValue_re,hd',hl])
  let t : YSpace := Pi.single i (period n)
  have ht (j : Fin 2) : t j = if j = i then period n else 0 := by simp [t,Pi.single_apply]
  refine ⟨d - t,p,?_,?_,?_,hp,hp',?_⟩
  · refine (norm_sub_le _ _).trans (add_le_add hd ?_)
    refine (pi_norm_le_iff_of_nonneg hK.le).mpr fun j => ?_
    rw [ht]
    split
    · exact hn
    · simpa using hK.le
  · intro j
    rw [Pi.sub_apply,Complex.sub_re,hd',ht]
    split <;> simp [period_re]
  · rw [← hde]
    funext j
    change Complex.exp (_ + (d j - t j)) = Complex.exp (centre a w j + d j)
    rw [← add_sub_assoc,Complex.exp_sub,ht]
    split <;> simp [period_exp]
  · have hv : slopeValue g t = (g i : ℂ) * period n := by
      simp [slopeValue,ht]
    rw [slopeValue_sub,hv,← add_sub_assoc,sub_right_comm _ _ (w 0)]
    exact he

end Eac3.RealCase

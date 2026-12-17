/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealContraction

/-!
# Solve both equations in the free coordinates

Translate by the chosen displacement, then use a contraction on a ball
of fixed radius about the translated centre. Its radius depends only on
the variation of the logarithm along the strip.
-/

open Set Metric

noncomputable section
namespace Eac3.RealCase

lemma solve_tail {U : Set ℂ} (ho : IsOpen U) (a b d : YSpace) (w : ZSpace)
    (W : ℂ → YSpace → ZSpace) {D K ε : ℝ} (hK : 0 < K)
    (hd : ‖d‖ + K + 1 < D) (hε : ε ≤ 1/2)
    (hw : ∀ z ∈ U, ∀ y ∈ ball b D,
      DifferentiableAt ℂ (fun p : ℂ × YSpace => W p.1 p.2) (z,y))
    (ha : ∀ z ∈ U, ‖W z a - w‖ ≤ K)
    (hc : ∀ z ∈ U, ∀ y ∈ ball b D, ‖W z y - W z a‖ ≤ ε)
    (hl : ∀ z ∈ U, ∀ y ∈ ball b D, ∀ v ∈ ball b D, ‖W z y - W z v‖ ≤ ε * ‖y-v‖) :
    ∃ y : ℂ → YSpace, DifferentiableOn ℂ y U ∧
      ∀ z ∈ U, y z ∈ ball b D ∧ y z = b + d + (Fin.tail (W z (y z)) - Fin.tail w) := by
  let T := fun z x => b + d + (Fin.tail (W z x) - Fin.tail w)
  let S := closedBall (b+d) (K+1)
  have hs : S ⊆ ball b D := by
    intro x hx
    rw [mem_ball]
    refine (dist_triangle x (b+d) b).trans_lt ?_
    rw [dist_eq_norm (b+d),add_sub_cancel_left]
    linarith [show dist x (b+d) ≤ K+1 from hx]
  have ht (z) (hz : z ∈ U) (x) (hx : x ∈ S) :
      DifferentiableAt ℂ (fun p : ℂ × YSpace => T p.1 p.2) (z,x) := by
    refine differentiableAt_pi.mpr fun i => ?_
    exact ((differentiableAt_pi.mp (hw z hz x (hs hx)) i.succ).sub_const
      (w i.succ)).const_add ((b+d) i)
  have hm (z) (hz : z ∈ U) : MapsTo (T z) S S := by
    intro x hx
    change dist (b + d + (Fin.tail (W z x) - Fin.tail w)) (b+d) ≤ K+1
    rw [dist_eq_norm,add_sub_cancel_left]
    refine (tail_lip _ _).trans ?_
    have h := dist_triangle (W z x) (W z a) w
    simp only [dist_eq_norm] at h
    linarith [hc z hz x (hs hx),ha z hz]
  have hlip (z) (hz : z ∈ U) (x) (hx : x ∈ S) (v) (hv : v ∈ S) :
      ‖T z x - T z v‖ ≤ 1/2 * ‖x-v‖ := by
    unfold T
    rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_right]
    exact (tail_lip _ _).trans ((hl z hz x (hs hx) v (hs hv)).trans
      (mul_le_mul_of_nonneg_right hε (norm_nonneg _)))
  obtain ⟨y,hy,he⟩ := holomorphic_fixed_point ho (b+d) (show 0 ≤ K+1 by positivity)
    T ht hm hlip
  exact ⟨y,hy,fun z hz => ⟨hs (he z hz).1,(he z hz).2.symm⟩⟩

lemma exp_of_tail {b d y : YSpace} {w w' : ZSpace} {p l : ℂ}
    (ht : cexp (b+d) = cexp (Fin.tail w)) (hp : Complex.exp p = 1)
    (hy : y = b + d + (Fin.tail w' - Fin.tail w)) (he : l - w' 0 - p = 0) :
    cexp (Fin.cons l y) = cexp w' := by
  unfold cexp at ht ⊢
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,show l = w' 0 + p by linear_combination he,Complex.exp_add,hp,mul_one]
  | succ i =>
    have he' : Complex.exp ((b+d) i) = Complex.exp (Fin.tail w i) := congrFun ht i
    rw [Fin.cons_succ,hy,Pi.add_apply,Pi.sub_apply,Complex.exp_add,he',← Complex.exp_add,
      add_sub_cancel]
    rfl

end Eac3.RealCase

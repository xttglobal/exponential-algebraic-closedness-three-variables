/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealCharacter
import Eac3.ConeContraction

/-!
# Derivatives on a strip

A bound for the variation of the real part on a ball controls the
derivative at its centre. The two different available radii in the
strip and surface variables give two different Lipschitz bounds.
-/

open Set Metric
noncomputable section
namespace Eac3.RealCase

set_option maxHeartbeats 700000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma derivative_bound {g : E → ZSpace} {w : E} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hd : ∀ z ∈ ball w r, DifferentiableAt ℂ g z)
    (hb : ∀ z ∈ ball w r, ∀ i, |(g z i).re - (g w i).re| ≤ K) :
    ‖fderiv ℂ g w‖ ≤ 2 * (K+1)/r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl|hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hr' := div_pos hr hn
  have hball (t : ℂ) (ht : t ∈ ball 0 (r/‖v‖)) : w + t • v ∈ ball w r := by
    rw [mem_ball,dist_zero_right,lt_div_iff₀ hn] at ht
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
    exact ht
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hline (t : ℂ) : HasDerivAt (fun s : ℂ => w + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add w
  have hcomp (t) (ht : t ∈ ball (0 : ℂ) (r/‖v‖)) :
      HasDerivAt (fun s : ℂ => g (w+s • v) i - g w i) (fderiv ℂ g (w+t • v) v i) t := by
    have hh : HasDerivAt (fun s : ℂ => g (w+s • v)) (fderiv ℂ g (w+t • v) v) t :=
      (hd _ (hball _ ht)).hasFDerivAt.comp_hasDerivAt t (hline t)
    exact (hasDerivAt_pi.mp hh i).sub_const _
  have h0 := hcomp 0 (mem_ball_self hr')
  simp only [zero_smul,add_zero] at h0
  have h := caratheodory hr' hK (fun t ht => (hcomp t ht).differentiableAt.differentiableWithinAt)
    h0 (by simp) (fun t ht => by
      rw [Complex.sub_re]; exact (abs_le.mp (hb _ (hball t ht) i)).2)
  exact h.trans (by rw [div_div_eq_mul_div,div_mul_eq_mul_div])

lemma band_convex (δ : ℝ) : Convex ℝ (band δ) := by
  have h : band δ = Complex.imCLM ⁻¹' Ioo (-δ) δ := by
    ext z
    change |z.im| < δ ↔ -δ < z.im ∧ z.im < δ
    exact abs_lt
  rw [h]
  exact (convex_Ioo _ _).linear_preimage Complex.imCLM.toLinearMap

lemma band_add {z w : ℂ} {δ ξ : ℝ} (hξ : ξ ≤ δ/2) (hz : z ∈ band ξ)
    (hw : w ∈ ball z ξ) : w ∈ band δ := by
  change |w.im| < δ
  change |z.im| < ξ at hz
  have hh := Complex.abs_im_le_norm (w-z)
  rw [Complex.sub_im] at hh
  rw [mem_ball,dist_eq_norm] at hw
  linarith [abs_sub_abs_le_abs_sub w.im z.im]

lemma vary_strip (a : YSpace) (z : ℂ) :
    DifferentiableAt ℂ (fun t => (Fin.cons t a : ZSpace)) z := by
  apply differentiableAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact differentiableAt_id
  | succ j => simp only [Fin.cons_succ]; exact differentiableAt_const _

lemma vary_surface (z : ℂ) (y : YSpace) :
    DifferentiableAt ℂ (fun u : YSpace => (Fin.cons z u : ZSpace)) y := by
  apply differentiableAt_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact differentiableAt_const _
  | succ j => simp only [Fin.cons_succ]; fun_prop

theorem section_lip {δ K : ℝ} (hδ : 0 < δ) (hK : 1 ≤ K) :
    ∃ ξ J : ℝ, 0 < ξ ∧ ξ ≤ δ ∧ 0 < J ∧
      ∀ (a : YSpace) (r M : ℝ) (W : ZSpace → ZSpace), 0 < r →
      (∀ w ∈ domain (ball a r) δ, DifferentiableAt ℂ W w) →
      (∀ i, Bounds (domain (ball a r) δ) (fun w => W w i) M K) →
      (∀ z ∈ band ξ, ∀ z' ∈ band ξ, ‖W (Fin.cons z a) - W (Fin.cons z' a)‖ ≤ J * ‖z-z'‖) ∧
      (∀ z ∈ band ξ, ∀ y ∈ ball a (r/2), ∀ y' ∈ ball a (r/2),
        ‖W (Fin.cons z y) - W (Fin.cons z y')‖ ≤ J / r * ‖y-y'‖) := by
  let ξ := min (δ/2) 1
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξ' : ξ ≤ δ/2 := min_le_left _ _
  have hξ1 : ξ ≤ 1 := min_le_right _ _
  let J := max (2*(K+1)/ξ) (4*(K+1))
  have hK' : 0 ≤ K := by linarith
  refine ⟨ξ,J,hξ,by linarith,by unfold J; positivity,fun a r M W hr hd hb => ?_⟩
  have ha : a ∈ ball a r := mem_ball_self hr
  have hb' {z} (hz : z ∈ band ξ) : z ∈ band δ := band_add hξ' hz (mem_ball_self hξ)
  constructor
  · let g := fun t : ℂ => W (Fin.cons t a)
    have hdiff (t : ℂ) (ht : t ∈ band δ) : DifferentiableAt ℂ g t :=
      (hd _ (mem_domain ha ht)).comp t (vary_strip a t)
    have hbound (t : ℂ) (ht : t ∈ band ξ) : ‖fderiv ℂ g t‖ ≤ J := by
      refine (derivative_bound hξ hK' (fun u hu => hdiff u (band_add hξ' ht hu)) ?_).trans
        (le_max_left _ _)
      intro u hu i
      apply (hb i).2 _ (mem_domain ha (band_add hξ' ht hu)) _ (mem_domain ha (hb' ht))
      simp only [Fin.cons_zero,← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans ((show ‖u-t‖ < ξ by
        rwa [mem_ball,dist_eq_norm] at hu).le.trans hξ1)
    intro z hz z' hz'
    exact (band_convex ξ).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => hdiff t (hb' ht)) hbound hz' hz
  · intro z hz
    let g := fun y : YSpace => W (Fin.cons z y)
    have hdiff (y : YSpace) (hy : y ∈ ball a r) : DifferentiableAt ℂ g y :=
      (hd _ (mem_domain hy (hb' hz))).comp y (vary_surface z y)
    have hs : ball a (r/2) ⊆ ball a r := ball_subset_ball (by linarith)
    have hbound (y : YSpace) (hy : y ∈ ball a (r/2)) : ‖fderiv ℂ g y‖ ≤ J/r := by
      have hsub : ball y (r/2) ⊆ ball a r := ball_subset_ball' (by linarith [mem_ball.mp hy])
      refine (derivative_bound (half_pos hr) hK' (fun u hu => hdiff u (hsub hu)) ?_).trans ?_
      · intro u hu i
        exact (hb i).2 _ (mem_domain (hsub hu) (hb' hz)) _ (mem_domain (hs hy) (hb' hz))
          (by simp)
      · rw [div_div_eq_mul_div]
        exact div_le_div_of_nonneg_right (by
          nlinarith [show 4*(K+1) ≤ J from le_max_right _ _]) hr.le
    intro y hy y' hy'
    exact (convex_ball a (r/2)).norm_image_sub_le_of_norm_fderiv_le
      (fun t ht => hdiff t (hs ht)) hbound hy' hy

end Eac3.RealCase

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetBalls

/-!
# A uniform estimate for increments of the lifted roots

Use the Schwarz lemma on balls centered at each point to control the
oscillation of the error by its size. The limiting analytic graph has
a strict derivative at the central direction.
-/

open Filter Topology Metric Set

namespace Eac3.Sheet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a : E} {δ ε : ℝ} {L : ℝ → E → ℂ} {l : E → ℂ}

lemma small_oscillation (hδ : 0 < δ) (f : E → ℂ)
    (ha : AnalyticOnNhd ℂ f (ball a δ)) (hb : ∀ x ∈ ball a δ, ‖f x‖ < ε * δ / 4)
    {u v : E} (hu : u ∈ ball a (δ / 4)) (hv : v ∈ ball a (δ / 4)) :
    ‖f u - f v‖ ≤ ε * ‖u - v‖ := by
  have hsub : ball v (δ/2) ⊆ ball a δ := by
    intro x hx
    rw [mem_ball] at hx hv ⊢
    linarith [dist_triangle x v a]
  have hv' := hsub (mem_ball_self (x := v) (half_pos hδ))
  have hu' : u ∈ ball v (δ/2) := by
    rw [mem_ball] at hu hv ⊢
    linarith [dist_triangle u a v,dist_comm a v]
  have hm : MapsTo f (ball v (δ/2)) (closedBall (f v) (ε * (δ/2))) := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    linarith [norm_sub_le (f x) (f v),hb x (hsub hx),hb _ hv']
  have hd : DifferentiableOn ℂ f (ball v (δ/2)) :=
    fun z hz => (ha _ (hsub hz)).differentiableAt.differentiableWithinAt
  simpa only [mul_div_cancel_right₀ _ (half_pos hδ).ne',dist_eq_norm] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm hu'

lemma derivative_control (hδ : 0 < δ) (hl : AnalyticOnNhd ℂ l (ball a δ))
    (ha : ∀ᶠ R in atTop, AnalyticOnNhd ℂ (L R) (ball a δ))
    (hu : TendstoUniformlyOn L l atTop (ball a δ)) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ R in atTop, ∀ u ∈ ball a η, ∀ v ∈ ball a η,
      ‖L R u - L R v - fderiv ℂ l a (u-v)‖ ≤ ε * ‖u-v‖ := by
  have h := Asymptotics.isLittleO_iff.mp
    (hasStrictFDerivAt_iff_isLittleO.mp (hl _ (mem_ball_self hδ)).hasStrictFDerivAt) (half_pos hε)
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min ρ (δ/4),by positivity,?_⟩
  have hu' := Metric.tendstoUniformlyOn_iff.mp hu (ε/2 * δ / 4) (by positivity)
  filter_upwards [ha,hu'] with R hR he u hu v hv
  rw [mem_ball,lt_min_iff] at hu hv
  have h1 := hρ' (y := (u,v)) (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨hu.1,hv.1⟩)
  have h2 := small_oscillation hδ (fun z => L R z - l z)
    (hR.sub hl) (fun x hx => by rw [← dist_eq_norm,dist_comm]; exact he x hx)
    (mem_ball.mpr hu.2) (mem_ball.mpr hv.2)
  rw [show L R u - L R v - fderiv ℂ l a (u-v) =
    (L R u - l u - (L R v - l v)) + (l u - l v - fderiv ℂ l a (u-v)) by abel]
  refine (norm_add_le _ _).trans (le_trans (add_le_add h2 h1) ?_)
  dsimp
  linarith

end Eac3.Sheet

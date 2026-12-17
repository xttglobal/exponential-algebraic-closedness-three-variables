/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetBalls

/-!
# Undo the normalization on an expanding ball

Multiplication by the radius on the graph and its domain leaves the
linear approximation to graph increments unchanged.
-/

open Filter Topology Metric

noncomputable section
namespace Eac3.Sheet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a u v : E} {R δ ε : ℝ} {L : ℝ → E → ℂ}

def stretch (L : ℝ → E → ℂ) (R : ℝ) (u : E) : ℂ :=
  (R:ℂ) * L R ((R:ℂ)⁻¹ • u)

lemma normalize_mem (hr : 0 < R) (hu : u ∈ ball ((R:ℂ) • a) (δ*R)) :
    (R:ℂ)⁻¹ • u ∈ ball a δ := by
  have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he := dist_smul₀ (R:ℂ) ((R:ℂ)⁻¹ • u) a
  rw [smul_inv_smul₀ hn,Complex.norm_real,Real.norm_of_nonneg hr.le] at he
  rw [mem_ball,he,mul_comm δ, mul_lt_mul_iff_right₀ hr] at hu
  exact hu

lemma analytic_stretch (hr : 0 < R) (h : AnalyticOnNhd ℂ (L R) (ball a δ)) :
    AnalyticOnNhd ℂ (stretch L R) (ball ((R:ℂ) • a) (δ*R)) :=
  fun _ hu => analyticAt_const.mul ((h _ (normalize_mem hr hu)).comp
    (f := fun u => (R:ℂ)⁻¹ • u) (analyticAt_const.smul analyticAt_id))

lemma stretch_center (h : Tendsto (fun R => |(L R a).re| * Real.log R) atTop (𝓝 0)) :
    Tendsto (fun R => |(stretch L R ((R:ℂ) • a)).re| * Real.log R / R) atTop (𝓝 0) := by
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [stretch,inv_smul_smul₀ hn,Complex.re_ofReal_mul,abs_mul,abs_of_pos hR,
    mul_assoc,mul_div_cancel_left₀ _ hR.ne']

lemma stretch_increment {D : E →L[ℂ] ℂ} (hr : 0 < R)
    (h : ∀ x ∈ ball a δ, ∀ y ∈ ball a δ, ‖L R x - L R y - D (x-y)‖ ≤ ε * ‖x-y‖)
    (hu : u ∈ ball ((R:ℂ) • a) (δ*R)) (hv : v ∈ ball ((R:ℂ) • a) (δ*R)) :
    ‖stretch L R u - stretch L R v - D (u-v)‖ ≤ ε*‖u-v‖ := by
  have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he := mul_le_mul_of_nonneg_left
    (h _ (normalize_mem hr hu) _ (normalize_mem hr hv)) (norm_nonneg (R:ℂ))
  rw [← norm_mul,mul_sub,mul_sub,← smul_sub,map_smul,smul_eq_mul,mul_inv_cancel_left₀ hn,
    mul_left_comm,← norm_smul,smul_inv_smul₀ hn] at he
  exact he

end Eac3.Sheet

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealLip
import Eac3.AnalyticFamily
import Eac3.ConeLog

/-!
# Relative control of polynomial coefficients on a smaller patch

An analytic logarithm of each coefficient has real part bounded by
N log R. The derivative estimate on the inner half ball bounds the
variation of the logarithm on balls of radius c R / log R.
-/

open MvPolynomial Metric Set Filter
noncomputable section
namespace Eac3.RealCase

set_option maxHeartbeats 700000

lemma log_variation {L : YSpace → ℂ} {a : YSpace} {s M : ℝ}
    (hs : 0 < s) (hM : 0 ≤ M) (ha : AnalyticOnNhd ℂ L (ball a s))
    (hb : ∀ z ∈ ball a s, |(L z).re| ≤ M)
    {z : YSpace} (hz : z ∈ ball a (s/2)) :
    ‖L z - L a‖ ≤ (4*(2*M+1)/s)*‖z-a‖ := by
  let g := fun y : YSpace => (fun _ : Fin 3 => L y)
  have hd (y) (hy : y ∈ ball a s) : DifferentiableAt ℂ g y :=
    differentiableAt_pi.mpr fun _ => (ha y hy).differentiableAt
  have hs' : ball a (s/2) ⊆ ball a s := ball_subset_ball (by linarith)
  have hbound (w) (hw : w ∈ ball a (s/2)) : ‖fderiv ℂ g w‖ ≤ 4*(2*M+1)/s := by
    have hsub : ball w (s/2) ⊆ ball a s := ball_subset_ball' (by linarith [mem_ball.mp hw])
    refine (derivative_bound (half_pos hs) (by positivity : 0 ≤ 2*M)
      (fun u hu => hd u (hsub hu)) ?_).trans ?_
    · intro u hu i
      exact (abs_sub _ _).trans (by
        change |(L u).re| + |(L w).re| ≤ _
        linarith [hb u (hsub hu),hb w (hs' hw)])
    · rw [div_div_eq_mul_div]
      exact le_of_eq (by ring)
  exact (norm_le_pi_norm (g z - g a) 0).trans
    ((convex_ball a _).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hd y (hs' hy)) hbound (mem_ball_self (half_pos hs)) hz)

lemma log_power_bound {N : ℕ} {R : ℝ} {u : ℂ} (hR : 0 < R)
    (h : (R^N)⁻¹ ≤ ‖u‖ ∧ ‖u‖ ≤ R^N) :
    u ≠ 0 ∧ |Real.log ‖u‖| ≤ (N:ℝ)*Real.log R := by
  have hn : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) h.1
  have hl := Real.log_le_log (by positivity) h.1
  have hu := Real.log_le_log hn h.2
  rw [Real.log_inv,Real.log_pow] at hl
  rw [Real.log_pow] at hu
  exact ⟨norm_pos_iff.mp hn,abs_le.mpr ⟨hl,hu⟩⟩

lemma variation_small {R N r d δ : ℝ} (hR : 0 < R) (hlog : 1 ≤ Real.log R)
    (hN : 0 ≤ N) (hr : 0 < r) (hδ : 0 < δ)
    (hs : r*Real.log R ≤ d*δ/(8*(N+1))*R) :
    4*(2*(N*Real.log R)+1)/(δ*R) * r ≤ d := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hs
  have h1 : 4*(2*(N*Real.log R)+1) ≤ 8*(N+1)*Real.log R := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hr.le]

theorem patch_of_powers {F : Leg.AddPoly} {H : Finset Leg.AddPoly} {δ ε : ℝ} {N : ℕ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R : ℝ in atTop, ∀ (a : YSpace) (Y : YSpace → ZSpace) (r : ℝ),
      0 < r → r*Real.log R ≤ c*R →
      (∀ i, AnalyticOnNhd ℂ (fun y => Y y i) (ball a (δ*R))) →
      (∀ y ∈ ball a (δ*R), eval (Y y) F = 0 ∧
        ∀ G ∈ H, (R^N)⁻¹ ≤ ‖eval (Y y) G‖ ∧ ‖eval (Y y) G‖ ≤ R^N) →
      Patch F H Y a (ball a r) ((N+1:ℝ)*Real.log R) ε := by
  obtain ⟨d,hd,he⟩ := Metric.continuousAt_iff.mp
    (Complex.continuous_exp.continuousAt (x := (0:ℂ))) ε hε
  let c := min (δ/2) (d*δ/(8*((N:ℝ)+1)))
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with R hR hlog a Y r hr hs hY h
  have hrad : r ≤ δ*R/2 := by
    have hmin : c ≤ δ/2 := min_le_left _ _
    nlinarith [mul_le_mul_of_nonneg_right hmin hR.le,mul_le_mul_of_nonneg_left hlog hr.le]
  have hs' : ball a r ⊆ ball a (δ*R) := ball_subset_ball (by linarith)
  have ha : a ∈ ball a (δ*R) := mem_ball_self (by positivity)
  refine ⟨mem_ball_self hr,fun y hy => (h _ (hs' hy)).1,fun G hG => ?_⟩
  let f := fun y => eval (Y y) G
  have hf : AnalyticOnNhd ℂ f (ball a (δ*R)) := Family.analytic_eval hY G
  have hb (y) (hy : y ∈ ball a (δ*R)) :
      f y ≠ 0 ∧ |Real.log ‖f y‖| ≤ (N:ℝ)*Real.log R :=
    log_power_bound hR ((h y hy).2 G hG)
  refine ⟨(hb a ha).1,(hb a ha).2.trans (by linarith),fun y hy => ?_⟩
  obtain ⟨L,hL,hLf⟩ := analytic_log_on_convex isOpen_ball (convex_ball a _) ⟨a,ha⟩ hf
    (fun y hy => (hb y hy).1)
  have hl (z) (hz : z ∈ ball a (δ*R)) : |(L z).re| ≤ (N:ℝ)*Real.log R := by
    have hk := (hb z hz).2
    rwa [← hLf z hz,Complex.norm_exp,Real.log_exp] at hk
  have hm : 0 ≤ (N:ℝ)*Real.log R := mul_nonneg (by positivity) (by linarith)
  have hv := log_variation (by positivity) hm hL hl (ball_subset_ball hrad hy)
  have hsmall := variation_small hR hlog (Nat.cast_nonneg (α := ℝ) N) hr hδ
    (hs.trans (mul_le_mul_of_nonneg_right (show c ≤ d*δ/(8*((N:ℝ)+1)) from min_le_right _ _)
      hR.le))
  have hdist : dist (L y - L a) 0 < d := by
    rw [dist_zero_right]
    rw [mem_ball,dist_eq_norm] at hy
    exact hv.trans_lt ((mul_lt_mul_of_pos_left hy (by positivity)).trans_le hsmall)
  have hnear := he hdist
  rw [Complex.exp_zero,dist_eq_norm] at hnear
  have heq : f y - f a = (Complex.exp (L y - L a) - 1) * f a := by
    rw [sub_mul,one_mul,← hLf a ha,← Complex.exp_add,sub_add_cancel,hLf y (hs' hy)]
  change ‖f y - f a‖ ≤ ε * ‖f a‖
  rw [heq,norm_mul]
  exact mul_le_mul_of_nonneg_right hnear.le (norm_nonneg _)

end Eac3.RealCase

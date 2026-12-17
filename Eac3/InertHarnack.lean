/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# A local bound for a zero-free analytic function

A half-plane Schwarz estimate controls an analytic logarithm on a smaller
disk. This converts a local lower bound for the supremum of the function
into a lower bound at the centre, even when the central value is tiny.
-/

open Metric Filter Topology Set

namespace Eac3.Inert

variable {c : ℂ} {r : ℝ} {f : ℂ → ℂ}

lemma log_disk (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball c r))
    (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L (ball c r) ∧
      ∀ z ∈ ball c r, (L z).re = Real.log ‖f z‖ := by
  have hs : IsSimplyConnected (ball c r) := by
    have := (convex_ball c r).contractibleSpace ⟨c,mem_ball_self hr⟩
    exact (inferInstance : SimplyConnectedSpace (ball c r))
  have hzero : 0 ∉ f '' ball c r := by
    rintro ⟨x,hx,h⟩
    exact hn _ hx h
  obtain ⟨L,hL,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_ball hf.continuousOn hzero
  change ∀ ⦃z⦄, z ∈ ball c r → Complex.exp (L z) = f z at he
  refine ⟨L,?_,fun z hz => ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ (fun x => Complex.log (f x / f z) + L z) z := by
      apply AnalyticAt.add _ analyticAt_const
      exact (hf z hz).div_const.clog (by rw [div_self (hn z hz)]; exact Complex.one_mem_slitPlane)
    apply ha.congr
    have hcont : ContinuousAt (fun x => (L x - L z).im) z :=
      Complex.continuous_im.continuousAt.comp
        ((hL.continuousAt (isOpen_ball.mem_nhds hz)).sub continuousAt_const)
    have hnear : ∀ᶠ x in 𝓝 z, (L x - L z).im ∈ Ioo (-Real.pi) Real.pi :=
      hcont (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
    filter_upwards [isOpen_ball.mem_nhds hz,hnear] with x hx hh
    rw [← he hx,← he hz,← Complex.exp_sub,Complex.log_exp hh.1 hh.2.le,sub_add_cancel]
  · rw [← he hz,Complex.norm_exp,Real.log_exp]

lemma half_plane {A t : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hu : ∀ z ∈ ball c r, (f z).re ≤ A) (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    {z : ℂ} (hz : dist z c ≤ t*r) :
    ‖f z - f c‖ ≤ 4*t*(A + 1 - (f c).re) := by
  let g := fun w => f w - f c
  let M := A + 1 - (f c).re
  have hm : 0 < M := by unfold M; linarith [hu c (mem_ball_self hr)]
  let d : ℂ := ((2*M : ℝ) : ℂ)
  have hb (w) (hw : w ∈ ball c r) : (g w).re < M := by
    simp only [g,M,Complex.sub_re]
    linarith [hu w hw]
  have hd (w) (hw : w ∈ ball c r) : d - g w ≠ 0 := by
    intro h
    have he := congrArg Complex.re (sub_eq_zero.mp h)
    rw [show d = _ from rfl,Complex.ofReal_re] at he
    linarith [hb w hw]
  have hg : DifferentiableOn ℂ g (ball c r) := hf.sub (differentiableOn_const _)
  let q := fun w => g w / (d - g w)
  have hq : DifferentiableOn ℂ q (ball c r) :=
    hg.div ((differentiableOn_const d).sub hg) hd
  have h0 : q c = 0 := by simp [q,g]
  have hmaps : MapsTo q (ball c r) (closedBall (q c) 1) := by
    intro w hw
    rw [h0,mem_closedBall,dist_zero_right,show q w = _ from rfl,norm_div,
      div_le_one (norm_pos_iff.mpr (hd w hw))]
    have hsq : Complex.normSq (g w) ≤ Complex.normSq (d - g w) := by
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,d,Complex.ofReal_re,Complex.ofReal_im]
      nlinarith [mul_pos hm (sub_pos.mpr (hb w hw))]
    exact Real.sqrt_le_sqrt hsq
  have hz' : z ∈ ball c r := by rw [mem_ball]; nlinarith
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hq hmaps hz'
  rw [h0,dist_zero_right,show q z = _ from rfl,norm_div] at hh
  have hk : ‖g z‖ ≤ t * ‖d - g z‖ := by
    apply (div_le_iff₀ (norm_pos_iff.mpr (hd z hz'))).mp
    refine hh.trans ?_
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hr]
    exact hz
  have hnorm : ‖d‖ = 2*M := by rw [show d = _ from rfl,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hh' := norm_sub_le d (g z)
  rw [hnorm] at hh'
  change ‖g z‖ ≤ 4*t*M
  nlinarith [mul_le_mul_of_nonneg_left hh' ht, mul_le_mul_of_nonneg_right ht' (norm_nonneg (g z))]

lemma centre_bound {M L x : ℝ} (hr : 0 < r) (hm : 1 ≤ M) (hL : 0 ≤ L)
    (hf : AnalyticOnNhd ℂ f (ball c r)) (hn : ∀ z ∈ ball c r, f z ≠ 0)
    (hu : ∀ z ∈ ball c r, Real.log ‖f z‖ ≤ M) (hx : -M ≤ x)
    (hnear : ∀ B : ℝ, (∀ z ∈ ball c (r / (8*M)), Real.log ‖f z‖ ≤ B) → x ≤ B + L) :
    x ≤ Real.log ‖f c‖ + 2*L + 3 := by
  have hm' : 0 < M := by linarith
  obtain ⟨g,hg,he⟩ := log_disk hr hf hn
  let t := 1 / (8*M)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hg' (z) (hz : z ∈ ball c r) : (g z).re ≤ M := (he z hz).trans_le (hu z hz)
  have hb : x ≤ (g c).re + 4*t*(M+1-(g c).re) + L := by
    apply hnear
    intro z hz
    have hz' : dist z c ≤ t*r := by
      rw [mem_ball] at hz
      unfold t
      rw [div_mul_eq_mul_div,one_mul]
      exact hz.le
    have hz'' : z ∈ ball c r := by rw [mem_ball]; nlinarith
    rw [← he z hz'']
    have h := (Complex.re_le_norm _).trans (half_plane hr hg.differentiableOn hg' ht ht' hz')
    rw [Complex.sub_re] at h
    linarith
  rw [← he c (mem_ball_self hr)]
  unfold t at hb
  field_simp at hb
  by_contra! hbad
  nlinarith [mul_pos (show 0 < 2*M-1 by linarith) (sub_pos.mpr hbad),
    mul_nonneg (sub_nonneg.mpr hm) hL]

end Eac3.Inert

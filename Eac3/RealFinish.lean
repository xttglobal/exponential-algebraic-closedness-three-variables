/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealCorrection
import Eac3.RealTail
import Eac3.RealResidual

/-!
# The final period adjustment and zero on a real sheet

The displacement is chosen before the transverse Lipschitz constant.
This keeps the strip bound on the scalar residual independent of how
accurate a period adjustment the zero lemma requires.
-/

open Set Metric

noncomputable section
namespace Eac3.RealCase

lemma choose_lipschitz {G D β η : ℝ} (hG : 0 ≤ G) (hD : 0 < D)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hβη : β ≤ η/4) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ β + ε*D ≤ 2 ∧ β + ε*D + (G+1)*ε < η ∧
      ε*(2*D) + G*ε + ε ≤ 1 := by
  let ε := β / (2*D+G+2)
  have he : 0 < ε := by unfold ε; positivity
  have h : ε * (2*D+G+2) = β := div_mul_cancel₀ _ (by positivity)
  have hd : 0 ≤ ε*D := by positivity
  have hg : 0 ≤ ε*G := by positivity
  refine ⟨ε,he,?_⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

set_option maxHeartbeats 800000 in
theorem finish (g : Fin 2 → ℝ) (hg : ∃ i, Irrational (g i)) (B δ K : ℝ)
    (hB : 0 < B) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧ ∀ (a : YSpace) (L : YSpace → ℂ) (W : ℂ → YSpace → ZSpace),
      (∀ i, (a i).re = 0) →
      let y₀ := centre a (W 0 a)
      let U := ball y₀ D
      AnalyticOnNhd ℂ L U →
      (∀ u ∈ U, ∀ v ∈ U, ‖L u - L v - ∑ i, (g i : ℂ)*(u i - v i)‖ ≤ ε*‖u-v‖) →
      (∀ z ∈ tube B δ, ∀ y ∈ U, DifferentiableAt ℂ (fun p : ℂ × YSpace => W p.1 p.2) (z,y)) →
      (∀ z ∈ tube B δ, ‖W z a - W 0 a‖ ≤ K) →
      (∀ z ∈ tube B δ, ∀ y ∈ U, ‖W z y - W z a‖ ≤ ε) →
      (∀ z ∈ tube B δ, ∀ y ∈ U, ∀ y' ∈ U, ‖W z y - W z y'‖ ≤ ε*‖y-y'‖) →
      (L y₀).re = (W 0 a 0).re →
      (∃ x ∈ Set.Icc (0:ℝ) B, 2 ≤ |(L (centre a (W (x:ℂ) a))).re - (W (x:ℂ) a 0).re|) →
      ∃ z ∈ tube B δ, ∃ y ∈ U, cexp (Fin.cons (L y) y) = cexp (W z y) := by
  have hG := slopeNorm_nonneg g
  let M := 2 + (slopeNorm g + 1)*(K+1)
  have hM : 1 ≤ M := by unfold M; linarith [mul_nonneg hG hK.le]
  obtain ⟨η,hη,hzero⟩ := tube_zero hB hδ hM
  let β := min η 1 / 4
  have hβ : 0 < β := by unfold β; positivity
  obtain ⟨P,hP,hcorr⟩ := choose_correction g hg hβ
  let D := P + K + 2
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨ε,hε,hhalf,hsup,hsmall,herr⟩ := choose_lipschitz hG hD hβ
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  refine ⟨ε,D,hε,hD,?_⟩
  intro a L W ha y₀ U hL hs hw hK' hc hl he hwit
  obtain ⟨d,p,hd,hdr,hde,hpe,hpr,hβ'⟩ := hcorr a (W 0 a) (L y₀) ha he
  obtain ⟨y,hyd,hy⟩ := solve_tail (open_tube B δ) a y₀ d (W 0 a) W hK
    (show ‖d‖ + K + 1 < D by unfold D; linarith) hhalf hw hK' hc hl
  let f := fun z => L (y z) - W z (y z) 0 - p
  have hf : AnalyticOnNhd ℂ f (tube B δ) := by
    apply DifferentiableOn.analyticOnNhd _ (open_tube B δ)
    intro z hz
    have hy' := hyd.differentiableAt ((open_tube B δ).mem_nhds hz)
    have h1 : DifferentiableAt ℂ (fun z => L (y z)) z :=
      (hL _ (hy z hz).1).differentiableAt.comp z hy'
    have h2 : DifferentiableAt ℂ (fun z => W z (y z)) z :=
      (hw z hz _ (hy z hz).1).comp (g := fun t : ℂ × YSpace => W t.1 t.2) z
        (differentiableAt_id.prodMk hy')
    exact ((h1.sub (differentiableAt_pi.mp h2 0)).sub_const p).differentiableWithinAt
  have hb (z) (hz : z ∈ tube B δ) :
      ‖f z‖ ≤ β + ε * D + (slopeNorm g + 1) * ‖W z (y z) - W 0 a‖ :=
    residual_norm hε.le (hy z hz).1 (hy z hz).2
      (hs _ (hy z hz).1 _ (mem_ball_self hD)) hβ'
  have hsup' (z) (hz : z ∈ tube B δ) : ‖f z‖ ≤ M := by
    refine (hb z hz).trans (add_le_add hsup (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    have h := dist_triangle (W z (y z)) (W z a) (W 0 a)
    simp only [dist_eq_norm] at h
    linarith [hc z hz _ (hy z hz).1,hK' z hz]
  have h0 : (0:ℂ) ∈ tube B δ := ⟨0,⟨le_rfl,hB.le⟩,by simpa using hδ⟩
  have hz0 : ‖f 0‖ < η :=
    (hb 0 h0).trans_lt (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hc 0 h0 _ (hy 0 h0).1) (by positivity))) hsmall)
  obtain ⟨x,hx,hx'⟩ := hwit
  have hxU : (x:ℂ) ∈ tube B δ := ⟨x,hx,by simpa using hδ⟩
  have hv : centre a (W x a) ∈ U := by
    unfold U y₀
    rw [mem_ball,dist_eq_norm]
    exact (centre_lip a _ _).trans_lt ((hK' x hxU).trans_lt (by unfold D; linarith))
  have hx1 : 1 ≤ ‖f x‖ := by
    have hx2 : |(f x).re - ((L (centre a (W x a))).re - (W x a 0).re)| ≤ 1 :=
      (residual_re hε.le ha hdr hpr (hy x hxU).1 hv (hy x hxU).2
        (hs _ (hy x hxU).1 _ hv) (hc x hxU _ (hy x hxU).1)).trans herr
    rw [abs_sub_comm] at hx2
    have ht := abs_sub_le ((L (centre a (W x a))).re - (W x a 0).re) (f x).re 0
    simp only [sub_zero] at ht
    linarith only [ht,hx',hx2,Complex.abs_re_le_norm (f x)]
  obtain ⟨z,hz,hfz⟩ := hzero f hf hsup' hz0 ⟨x,hx,hx1⟩
  exact ⟨z,hz,y z,(hy z hz).1,exp_of_tail hde hpe (hy z hz).2 hfz⟩

end Eac3.RealCase

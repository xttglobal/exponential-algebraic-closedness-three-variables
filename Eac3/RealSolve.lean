/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealLift
import Eac3.RealFinish

/-!
# Translate a real crossing into a zero of the exponential equations

A crossing at a real strip coordinate x determines a second centre,
given by the real parts of the two free logarithms. The ball at that
centre lies in the inner half of the original ball. On the translated
tube the residual test in `finish` therefore applies.
-/

open Set Metric

noncomputable section
namespace Eac3.RealCase

private lemma translate_tube {B ξ : ℝ} {z : ℂ} (hz : z ∈ tube B ξ) (x : ℝ) :
    (x : ℂ) + z ∈ band ξ ∧ ‖z‖ ≤ B + ξ := by
  obtain ⟨y,hy,hd⟩ := hz
  rw [dist_eq_norm] at hd
  constructor
  · change |((x:ℂ)+z).im| < ξ
    simpa only [Complex.add_im,Complex.ofReal_im,Complex.sub_im,zero_add,sub_zero]
      using (Complex.abs_im_le_norm _).trans_lt hd
  · have h := norm_add_le (z-(y:ℂ)) (y:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy.1] at h
    linarith [hy.2]

private lemma crossing_centre (a : YSpace) (W : LogMap) {K J A M x : ℝ}
    (hK : 1 ≤ K) (hJ : 0 < J) (hM : 1 ≤ M)
    (h0 : ∀ i, |(W 0 a i).re| ≤ K*M)
    (hx : |x| ≤ A*M) (hw : ‖W x a - W 0 a‖ ≤ J * ‖(x:ℂ)-0‖) :
    dist (centre a (W x a)) a ≤ (K+J*A)*M := by
  have hh : ‖centre a (W 0 a) - a‖ ≤ K*M := by
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K*M)).mpr fun i => ?_
    simpa only [centre,Pi.sub_apply,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
      using h0 i.succ
  rw [sub_zero,Complex.norm_real,Real.norm_eq_abs] at hw
  refine (dist_triangle _ (centre a (W 0 a)) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  linarith [centre_lip a (W x a) (W 0 a),mul_le_mul_of_nonneg_left hx hJ.le]

private lemma crossing_radius {C J ε : ℝ} (hC : 1 ≤ C) (hJ : 0 < J) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (M r : ℝ), 1 ≤ M → D*M < r →
      C*M < r/2 ∧ J/r ≤ ε ∧ J/r * (C*M) ≤ ε := by
  let D := 2*C + J*C/ε
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,fun M r hM hr => ?_⟩
  have hr0 : 0 < r := lt_trans (by positivity) hr
  unfold D at hr
  rw [add_mul] at hr
  have hp : 0 < J*C/ε*M := by positivity
  have hc : 1 ≤ C*M := one_le_mul_of_one_le_of_one_le hC hM
  have h1 : J/r * (C*M) ≤ ε := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hr0]
    have h2 : J*C*M/ε ≤ r := by rw [← div_mul_eq_mul_div]; linarith
    rw [div_le_iff₀ hε] at h2
    linarith
  exact ⟨by linarith,(le_mul_of_one_le_right (by positivity) hc).trans h1,h1⟩

set_option maxHeartbeats 750000 in
theorem solve_crossing (g : Fin 2 → ℝ) (hg : ∃ i, Irrational (g i)) (A B ξ K J : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hξ : 0 < ξ) (hK : 1 ≤ K) (hJ : 0 < J) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ (V : Set (Pt 3)) (m : Row) (a : YSpace)
      (L : YSpace → ℂ) (W : LogMap) (r M : ℝ), (∀ i, (a i).re = 0) → 1 ≤ M → D*M < r →
      AnalyticOnNhd ℂ L (ball a r) →
      (∀ u ∈ ball a r, ∀ v ∈ ball a r,
        ‖L u - L v - ∑ i, (g i : ℂ)*(u i-v i)‖ ≤ η*‖u-v‖) →
      Lifted V m L a r ξ M K J W → ∀ x : ℝ, |x| ≤ A*M →
      (L (centre a (W (x:ℂ) a))).re = (W (x:ℂ) a 0).re →
      (∃ y ∈ Set.Icc (0:ℝ) B,
        2 ≤ |(L (centre a (W ((x+y:ℝ):ℂ) a))).re - (W ((x+y:ℝ):ℂ) a 0).re|) →
      ∃ y ∈ ball a r, ExpPt V (sheet L y) := by
  obtain ⟨η,d,hη,hd,hfinish⟩ := finish g hg B ξ (J*(B+ξ)) hB hξ (by positivity)
  let C := K + J*A + d
  have hC : 1 ≤ C := by unfold C; linarith [mul_pos hJ hA]
  obtain ⟨D,hD,hlarge⟩ := crossing_radius hC hJ hη
  refine ⟨η,D,hη,hD,?_⟩
  rintro V m a L W r M ha hM hr hL hs ⟨hw,hv,h0,hz,hy⟩ x hx he hwit
  have hr0 : 0 < r := lt_trans (by positivity) hr
  obtain ⟨hCM,hsmall,hproduct⟩ := hlarge M r hM hr
  have hxξ := ofReal_band hξ x
  have h0ξ : (0:ℂ) ∈ band ξ := by simpa using ofReal_band hξ 0
  let b := centre a (W x a)
  have hb : dist b a ≤ (K+J*A)*M := crossing_centre a W hK hJ hM h0 hx (hz _ hxξ _ h0ξ)
  have hdist (y) (h : y ∈ ball b d) : dist y a ≤ C*M := by
    rw [mem_ball] at h
    unfold C
    linarith [dist_triangle y b a,le_mul_of_one_le_right hd.le hM]
  have hhalf : ball b d ⊆ ball a (r/2) := fun y h => (hdist y h).trans_lt hCM
  have hsub : ball b d ⊆ ball a r :=
    hhalf.trans (ball_subset_ball (by linarith))
  let T := fun (z : ℂ) y => W ((x:ℂ)+z) y
  have ht := hfinish a L T ha
  simp only [T,add_zero] at ht
  have hw' (z) (h : z ∈ tube B ξ) (y) (h' : y ∈ ball b d) :
      DifferentiableAt ℂ (fun p : ℂ × YSpace => W (x+p.1) p.2) (z,y) :=
    (hw _ (translate_tube h x).1 _ (hsub h')).comp
      (f := fun p : ℂ × YSpace => ((x:ℂ)+p.1,p.2)) (g := fun p : ℂ × YSpace => W p.1 p.2) (z,y)
      ((differentiableAt_fst.const_add (x:ℂ)).prodMk differentiableAt_snd)
  have hk (z) (h : z ∈ tube B ξ) : ‖T z a - W x a‖ ≤ J*(B+ξ) := by
    obtain ⟨h1,h2⟩ := translate_tube h x
    have h3 := hz _ h1 _ hxξ
    rw [add_sub_cancel_left] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hJ.le)
  have hc (z) (h : z ∈ tube B ξ) (y) (h' : y ∈ ball b d) : ‖T z y - T z a‖ ≤ η := by
    have h3 := hy _ (translate_tube h x).1 _ (hhalf h') _ (mem_ball_self (by positivity))
    rw [← dist_eq_norm y a] at h3
    exact h3.trans ((mul_le_mul_of_nonneg_left (hdist y h') (by positivity)).trans hproduct)
  have hl (z) (h : z ∈ tube B ξ) (y) (h' : y ∈ ball b d) (v) (hv : v ∈ ball b d) :
      ‖T z y - T z v‖ ≤ η * ‖y-v‖ :=
    (hy _ (translate_tube h x).1 _ (hhalf h') _ (hhalf hv)).trans
      (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  simp only [Complex.ofReal_add] at hwit
  obtain ⟨z,hzz,y,hyy,heq⟩ := ht (hL.mono hsub)
    (fun _ hu _ hv => hs _ (hsub hu) _ (hsub hv)) hw' hk hc hl he hwit
  refine ⟨y,hsub hyy,?_⟩
  unfold ExpPt sheet
  rw [heq]
  exact (hv _ (translate_tube hzz x).1 _ (hsub hyy)).1

end Eac3.RealCase

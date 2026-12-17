/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealLift
import Eac3.RealCrossing

/-!
# Crossing on a real slice of the logarithmic strip

At a real parameter value move the centre by the real parts of the
last two logarithms. The change of the additive sheet, after subtracting
its limiting linear part, has small Lipschitz constant on this path.
The finite family of affine functions for the normal component thus
controls the sign and the length of any interval of small residual.
-/

namespace Eac3.RealCase
noncomputable section

open Eac3.Leg Metric Set

variable {V : Set (Pt 3)} {H : Finset AddPoly} {g : Fin 2 → ℝ} {m : Row}
  {T : Finset Pair} {C ξ K J r M : ℝ} {a : YSpace} {L : YSpace → ℂ} {W : LogMap}

private lemma along_lip (hξ : 0 < ξ) (hW : Lifted V m L a r ξ M K J W)
    (x y : ℝ) : ‖W (x:ℂ) a - W (y:ℂ) a‖ ≤ J * |x-y| := by
  have h := hW.2.2.2.1 _ (ofReal_band hξ x) _ (ofReal_band hξ y)
  rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h

private lemma start_bound (hK : 1 ≤ K) (hM : 1 ≤ M) (hW : Lifted V m L a r ξ M K J W) :
    ‖centre a (W 0 a) - a‖ ≤ K*M := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ K*M)).mpr
  intro i
  simp only [centre,Pi.sub_apply,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
  exact hW.2.2.1 _

private lemma real_remainder {u v : YSpace} {η : ℝ}
    (h : ‖L u - L v - ∑ i, (g i : ℂ)*(u i - v i)‖ ≤ η*‖u-v‖) :
    |((L u).re - (slopeValue g u).re) - ((L v).re - (slopeValue g v).re)| ≤ η*‖u-v‖ := by
  change ‖L u - L v - slopeValue g (u-v)‖ ≤ _ at h
  have h' := (Complex.abs_re_le_norm _).trans h
  rwa [slopeValue_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re,sub_sub_sub_comm] at h'

private lemma along_continuous {f : ℝ → ZSpace} (hJ : 0 < J)
    (h : ∀ x y, ‖f x - f y‖ ≤ J*|x-y|) : Continuous f := by
  have hl : LipschitzWith ⟨J,hJ.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,Real.dist_eq]
    exact h x y
  exact hl.continuous

private lemma centre_continuous (a : YSpace) : Continuous (centre a) := by
  have hl : LipschitzWith 1 (centre a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    exact centre_lip a x y
  exact hl.continuous

theorem get_crossing (hC : 1 ≤ C) (hl : Lines V H g m T C) (hξ : 0 < ξ) (hK : 1 ≤ K)
    (hJ : 0 < J) :
    ∃ A B η D : ℝ, 0 < A ∧ 0 < B ∧ 0 < η ∧ 0 < D ∧
    ∀ (a : YSpace) (L : YSpace → ℂ) (W : LogMap) (r M : ℝ),
      (∀ i, (a i).re = 0) → 1 ≤ M → D*M < r → |(L a).re| ≤ M →
      Good H (sheet L a) M → AnalyticOnNhd ℂ L (ball a r) →
      (∀ u ∈ ball a r, ∀ v ∈ ball a r,
        ‖L u - L v - ∑ i, (g i : ℂ)*(u i - v i)‖ ≤ η*‖u-v‖) →
      Lifted V m L a r ξ M K J W →
      ∃ x : ℝ, |x| ≤ A*M ∧ (L (centre a (W (x:ℂ) a))).re = (W (x:ℂ) a 0).re ∧
        ∃ y ∈ Set.Icc (0:ℝ) B,
          2 ≤ |(L (centre a (W ((x+y:ℝ):ℂ) a))).re - (W ((x+y:ℝ):ℂ) a 0).re| := by
  let p := (1/C)/2
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨A,B,hA,hB,hcross⟩ := crossing T hp (show 1 ≤ C+K+1 by linarith)
  let η := min 1 (p/J)
  let D := K+J*(A+B)
  have hη : 0 < η := by unfold η; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A,B,η,D,hA,hB,hη,hD,?_⟩
  intro a L W r M ha hM hR h0 hgood hL hgrad hW
  have hM0 : 0 < M := by linarith
  have hr : 0 < r := (mul_pos hD hM0).trans hR
  let I := Set.Icc (-(A*M)) (A*M+B)
  let U := fun x : ℝ => W (x:ℂ) a
  let P := fun x : ℝ => centre a (U x)
  let f := fun x => (L (P x)).re - (U x 0).re
  let d := fun x => (L (P x)).re - (slopeValue g (P x)).re
  have hU : Continuous U := along_continuous hJ (along_lip hξ hW)
  have hP : Continuous P := (centre_continuous a).comp hU
  have hP' (x y : ℝ) : ‖P x - P y‖ ≤ J*|x-y| :=
    (centre_lip _ _ _).trans (along_lip hξ hW x y)
  have hP0 : ‖P 0 - a‖ ≤ K*M := by
    simpa only [P,U,Complex.ofReal_zero] using start_bound hK hM hW
  have hmem : MapsTo P I (ball a r) := by
    intro x hx
    have hx' : |x| ≤ (A+B)*M := by
      rw [abs_le]
      constructor <;> nlinarith [hx.1,hx.2]
    rw [mem_ball,dist_eq_norm]
    refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub (P x) (P 0) a) ?_
    have hh := hP' x 0
    rw [sub_zero] at hh
    apply lt_of_le_of_lt _ hR
    unfold D
    linarith [mul_le_mul_of_nonneg_left hx' hJ.le]
  have hfc : ContinuousOn f I :=
    (Complex.continuous_re.comp_continuousOn (hL.continuousOn.comp hP.continuousOn hmem)).sub
      (Complex.continuous_re.comp ((continuous_apply 0).comp hU)).continuousOn
  have hd0 : |d 0| ≤ (C+K+1)*M := by
    have hh := real_remainder (hgrad _ (hmem (show (0:ℝ) ∈ I from
      ⟨by linarith [mul_pos hA hM0], by linarith [mul_pos hA hM0]⟩)) _ (mem_ball_self hr))
    have hs : (slopeValue g a).re = 0 := by simp [slopeValue_re,ha]
    rw [hs,sub_zero] at hh
    change |d 0 - (L a).re| ≤ _ at hh
    have hη1 : η ≤ 1 := min_le_left _ _
    have hh' := hh.trans (mul_le_mul hη1 hP0 (norm_nonneg _) zero_le_one)
    rw [abs_le] at hh' h0 ⊢
    constructor <;> linarith [mul_nonneg (show 0 ≤ C by linarith) hM0.le]
  have hdl (x) (hx : x ∈ I) (y) (hy : y ∈ I) : |d x - d y| ≤ p*|x-y| := by
    have hh := real_remainder (hgrad _ (hmem hx) _ (hmem hy))
    have hηJ : η*J ≤ p := (le_div_iff₀ hJ).mp (min_le_right _ _)
    refine hh.trans ((mul_le_mul_of_nonneg_left (hP' x y) hη.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hηJ (abs_nonneg _)
  obtain ⟨s,b,hline⟩ := hl _ _ hM hgood
  have htrack (x) (_hx : x ∈ I) : ∃ i ∈ T, 2*p ≤ s i ∧ |b i| ≤ (C+K+1)*M ∧
      |f x - (d x - (s i*x+b i))| ≤ C+K+1 := by
    obtain ⟨hv,hdot⟩ := hW.2.1 _ (ofReal_band hξ x) _ (mem_ball_self hr)
    obtain ⟨i,hi,h1,h2,h3⟩ := hline _ hv
    rw [hdot, Complex.ofReal_re] at h3
    refine ⟨i,hi,by unfold p; linarith,
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) hM0.le),?_⟩
    have he : f x - (d x - (s i*x+b i)) = -(normal g (U x) - (s i*x+b i)) := by
      unfold f d
      rw [slopeValue_re]
      simp only [normal,P,centre_re ha]
      ring
    rw [he,abs_neg]
    exact h3.trans (by linarith)
  obtain ⟨x,hx,hfx,hbig⟩ := hcross M f d s b hM hfc hd0 hdl htrack
  exact ⟨x,hx,sub_eq_zero.mp hfx,hbig⟩

end
end Eac3.RealCase

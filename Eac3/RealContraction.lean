/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealShift

/-!
# Holomorphic fixed points on a common closed ball

The iterates converge uniformly on the open parameter set since they
start at the centre and the contraction constant is at most one half.
-/

open Set Metric Filter Topology

noncomputable section
namespace Eac3.RealCase

lemma open_tube (B δ : ℝ) : IsOpen (tube B δ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨x,hx,hz⟩
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hz))
    (fun _ hy => ⟨x,hx,hy⟩)

lemma holomorphic_fixed_point {U : Set ℂ} (ho : IsOpen U) (c : YSpace)
    {r : ℝ} (hr : 0 ≤ r) (T : ℂ → YSpace → YSpace)
    (hd : ∀ z ∈ U, ∀ y ∈ closedBall c r,
      DifferentiableAt ℂ (fun p : ℂ × YSpace => T p.1 p.2) (z,y))
    (hm : ∀ z ∈ U, MapsTo (T z) (closedBall c r) (closedBall c r))
    (hl : ∀ z ∈ U, ∀ u ∈ closedBall c r, ∀ v ∈ closedBall c r,
      ‖T z u - T z v‖ ≤ 1 / 2 * ‖u - v‖) :
    ∃ y : ℂ → YSpace, DifferentiableOn ℂ y U ∧
      ∀ z ∈ U, y z ∈ closedBall c r ∧ T z (y z) = y z := by
  have hp (z) (hz : z ∈ U) : ∃ x ∈ closedBall c r, T z x = x := by
    have hcontr : ContractingWith (1 / 2 : NNReal) ((hm z hz).restrict _ _ _) := by
      refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
      simp only [Subtype.dist_eq,MapsTo.val_restrict_apply,dist_eq_norm]
      push_cast
      exact hl z hz x x.2 y y.2
    obtain ⟨x,hx,hf,-,-⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
      (hm z hz) hcontr (mem_closedBall_self hr) (edist_ne_top _ _)
    exact ⟨x,hx,hf⟩
  choose! y hym hy using hp
  refine ⟨y,?_,fun z hz => ⟨hym z hz,hy z hz⟩⟩
  let f := fun (n : ℕ) z => (T z)^[n] c
  have hs (n : ℕ) (z) : f (n+1) z = T z (f n z) := Function.iterate_succ_apply' _ _ _
  have hmem (n : ℕ) (z) (hz : z ∈ U) : f n z ∈ closedBall c r := by
    induction n with
    | zero => exact mem_closedBall_self hr
    | succ n ih => rw [hs]; exact hm z hz ih
  have hdif (n : ℕ) (z) (hz : z ∈ U) : DifferentiableAt ℂ (f n) z := by
    induction n with
    | zero => exact differentiableAt_const _
    | succ n ih =>
      rw [show f (n+1) = fun w => T w (f n w) from funext (hs n)]
      exact (hd z hz _ (hmem n z hz)).comp z (differentiableAt_id.prodMk ih)
  have he (n : ℕ) (z) (hz : z ∈ U) : dist (y z) (f n z) ≤ (1/2:ℝ)^n * r := by
    induction n with
    | zero => rw [pow_zero,one_mul]; exact mem_closedBall.mp (hym z hz)
    | succ n ih =>
      have h := hl z hz _ (hym z hz) _ (hmem n z hz)
      rw [hy z hz,← dist_eq_norm,← dist_eq_norm] at h
      rw [hs,pow_succ',mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hu : TendstoUniformlyOn f y atTop U := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).mul_const r
    rw [zero_mul] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn z hz
    exact (he n z hz).trans_lt hn
  exact hu.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n z hz => (hdif n z hz).differentiableWithinAt) ho

end Eac3.RealCase

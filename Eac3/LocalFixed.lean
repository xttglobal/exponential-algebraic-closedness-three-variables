/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeContraction

/-!
# A fixed point modulo periods in a ball

A logarithm on a large ball can be translated by periods independently
on each ball. This avoids any continuity assumption as the centre moves.
-/

open Metric Set
noncomputable section
namespace Eac3

lemma local_exp_fixed {n : ℕ} {G : (Fin n → ℂ) → (Fin n → ℂ)} {b : Fin n → ℂ}
    {r M : ℝ} (hb : ∀ i, (b i).re = 0) (hM : 0 ≤ M) (hr : 8 * (M + Real.pi + 1) ≤ r)
    (hd : ∀ z ∈ ball b (2 * r), DifferentiableAt ℂ G z)
    (hre : ∀ z ∈ ball b (2 * r), ∀ i, |(G z i).re| ≤ M) :
    ∃ z ∈ closedBall b r, cexp z = cexp (G z) := by
  have hr0 : 0 < r := by linarith [Real.pi_pos]
  have hsub : closedBall b r ⊆ ball b (2*r) := closedBall_subset_ball (by linarith)
  have hderb : ∀ z ∈ closedBall b r, ‖fderiv ℂ G z‖ ≤ 1 / 2 := by
    intro z hz
    have hball : ball z r ⊆ ball b (2*r) := by
      intro y hy
      rw [mem_ball] at hy ⊢
      rw [mem_closedBall] at hz
      linarith [dist_triangle y z b]
    refine (fderiv_norm_le hr0 hM (fun y hy => hd y (hball hy))
      (fun y hy => hre y (hball hy))).trans ?_
    rw [div_le_iff₀ hr0]
    linarith [Real.pi_pos]
  have hlip : ∀ x ∈ closedBall b r, ∀ y ∈ closedBall b r,
      ‖G x - G y‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hd z (hsub hz)) hderb hy hx
  let t : Fin n → ℂ := fun i => Complex.log (Complex.exp (G b i - b i))
  have ht : ‖t‖ ≤ r / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    unfold t
    rw [Complex.log_re,Complex.norm_exp,Real.log_exp,Complex.sub_re,hb,sub_zero,
      Complex.log_im]
    linarith [hre b (mem_ball_self (by positivity)) i,
      Complex.abs_arg_le_pi (Complex.exp (G b i - b i)), Real.pi_pos]
  let u := b + t - G b
  have hmaps : MapsTo (fun z => u + G z) (closedBall b r) (closedBall b r) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,show u + G z - b = t + (G z - G b) by unfold u; abel]
    have h := hlip z hz b (mem_closedBall_self hr0.le)
    rw [mem_closedBall,dist_eq_norm] at hz
    linarith [norm_add_le t (G z - G b)]
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict _ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, add_sub_add_left_eq_sub]
    have := hlip x x.2 y y.2
    push_cast
    linarith
  obtain ⟨z, hz, hfz, -, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hmaps hcontr (mem_closedBall_self hr0.le) (edist_ne_top _ _)
  have hz' : u + G z = z := hfz
  refine ⟨z,hz,?_⟩
  funext i
  have hu : Complex.exp (u i) = 1 := by
    change Complex.exp (b i + Complex.log (Complex.exp (G b i - b i)) - G b i) = 1
    rw [Complex.exp_sub,Complex.exp_add,Complex.exp_log (Complex.exp_ne_zero _),
      ← Complex.exp_add,add_sub_cancel,div_self (Complex.exp_ne_zero _)]
  change Complex.exp (z i) = Complex.exp (G z i)
  conv_lhs => rw [← hz']
  rw [Pi.add_apply,Complex.exp_add,hu,one_mul]

end Eac3

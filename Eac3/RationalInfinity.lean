/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LocalFixed
import Eac3.RationalBounded

/-!
# Infinitely many points from logarithms of sublinear growth

The centres of the balls may be any purely imaginary multiples of
a fixed nonzero real vector. The logarithms need satisfy no compatibility
condition between different balls.
-/

open Set Filter Metric
noncomputable section
namespace Eac3.RationalFactor

variable {a e : ℕ} {b : Plane} {V : Set (Pt 3)} {δ M : ℝ}

lemma growing_radius (he : a < e) (hδ : 0 < δ) (_hM : 0 ≤ M) :
    ∀ᶠ R : ℝ in atTop, 8 * (M * R^a + Real.pi + 1) ≤ δ * R^e := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (8 * (M + Real.pi + 1) / δ)] with R hR hr
  have hpow : 1 ≤ R^a := one_le_pow₀ hR
  rw [div_le_iff₀ hδ] at hr
  calc
    _ ≤ 8 * (M + Real.pi + 1) * R^a := by nlinarith [Real.pi_pos]
    _ ≤ R * δ * R^a := mul_le_mul_of_nonneg_right hr (by linarith)
    _ = δ * R^(a+1) := by rw [pow_succ]; ring
    _ ≤ δ * R^e := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR he) hδ.le

theorem infinite_on_balls (he : a < e) (hb : b ≠ 0) (hi : ∀ i, (b i).re = 0)
    (hδ : 0 < δ) (hM : 0 ≤ M)
    (h : ∀ᶠ R : ℝ in atTop, ∃ G : Plane → Plane,
      (∀ y ∈ ball ((R:ℂ)^e • b) (δ * R^e), DifferentiableAt ℂ G y) ∧
      (∀ y ∈ ball ((R:ℂ)^e • b) (δ * R^e), mk y (cexp (G y)) ∈ reduced V) ∧
      ∀ y ∈ ball ((R:ℂ)^e • b) (δ * R^e), ∀ i, |(G y i).re| ≤ M * R^a) : InfExp V := by
  intro hfin
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp
    (hfin.image (fun z : Fin 3 → ℂ => fun i : Fin 2 => z i.succ)).isBounded
  let d := min (δ/2) (‖b‖/2)
  have hb0 := norm_pos_iff.mpr hb
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨R,⟨G,hG,hsec,hre⟩,hr,hR,hr'⟩ := (h.and ((growing_radius he hd hM).and
    ((eventually_ge_atTop (1:ℝ)).and (eventually_gt_atTop (2*B/‖b‖))))).exists
  have hR0 : 0 < R := by linarith
  let p := (R:ℂ)^e • b
  have hp (i) : (p i).re = 0 := by
    simp only [p,Pi.smul_apply,smul_eq_mul,← Complex.ofReal_pow,Complex.mul_re,hi,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  have hsub : ball p (2*(d * R^e)) ⊆ ball p (δ * R^e) := by
    apply ball_subset_ball
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [show d ≤ δ/2 from min_le_left _ _]) (by positivity)
  obtain ⟨y,hy,hfix⟩ := local_exp_fixed hp (by positivity) hr
    (fun z hz => hG z (hsub hz)) (fun z hz => hre z (hsub hz))
  have hrad : 0 < d * R^e := by positivity
  obtain ⟨t,ht⟩ := hsec y (hsub (closedBall_subset_ball (by linarith) hy))
  have hexp : cexp (Fin.cons t y) = Fin.cons (Complex.exp t) (cexp (G y)) := by
    rw [← hfix]
    funext i
    cases i using Fin.cases <;> simp [cexp]
  have hz : ExpPt V (Fin.cons t y) := by
    change mk (Fin.cons t y) (cexp (Fin.cons t y)) ∈ V
    rw [hexp]
    exact ht
  have hle : ‖y‖ ≤ B := hB y ⟨Fin.cons t y,hz,by funext i; simp⟩
  have hnorm : ‖p‖ = R^e * ‖b‖ := by
    simp [p,norm_smul,norm_pow,abs_of_pos hR0]
  rw [mem_closedBall,dist_eq_norm,norm_sub_rev] at hy
  rw [div_lt_iff₀ hb0] at hr'
  have hlow := mul_le_mul_of_nonneg_right (le_self_pow₀ hR (show e ≠ 0 by omega)) hb0.le
  have hu := mul_le_mul_of_nonneg_right (show d ≤ ‖b‖/2 from min_le_right _ _)
    (by positivity : 0 ≤ R^e)
  linarith [norm_sub_norm_le p y]

end Eac3.RationalFactor

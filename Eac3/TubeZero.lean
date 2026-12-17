/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertHarnack

/-!
# A zero forced by two values on a segment

For a zero-free function put F = log M + 1 − log |f|. On a disk of
radius δ about a real point of the segment the half-plane estimate
bounds F on the disk of half the radius by three times its central
value. A finite chain of these disks reaches zero from any point.
-/

open Set Metric
namespace Eac3

def tube (B δ : ℝ) := {z : ℂ | ∃ x : ℝ, x ∈ Icc 0 B ∧ dist z (x:ℂ) < δ}

lemma chain_to_zero {B δ : ℝ} (hδ : 0 < δ) (F : ℝ → ℝ)
    (hstep : ∀ x ∈ Icc 0 B, ∀ y, |y-x| ≤ δ/2 → F y ≤ 3 * F x)
    (n : ℕ) (x : ℝ) (hx : x ∈ Icc 0 B) (h : x ≤ n * (δ/2)) : F 0 ≤ 3^n * F x := by
  induction n generalizing x with
  | zero =>
    have he : x = 0 := le_antisymm (by simpa using h) hx.1
    simp [he]
  | succ n ih =>
    let y := max 0 (x-δ/2)
    have hy : y ∈ Icc 0 B := ⟨le_max_left _ _,max_le (le_trans hx.1 hx.2)
      (by linarith [hx.2])⟩
    have hy' : y ≤ n * (δ/2) := by
      push_cast at h
      exact max_le (by positivity) (by linarith)
    have hn : |y-x| ≤ δ/2 := by
      rw [abs_le]
      exact ⟨by linarith [show x - δ/2 ≤ y from le_max_right _ _],
        by linarith [show y ≤ x from max_le hx.1 (by linarith)]⟩
    refine (ih y hy hy').trans ?_
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hstep x hx y hn) (by positivity)

theorem tube_zero {B δ M : ℝ} (hB : 0 < B) (hδ : 0 < δ) (_hM : 1 ≤ M) :
    ∃ η : ℝ, 0 < η ∧ ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (tube B δ) →
      (∀ z ∈ tube B δ, ‖f z‖ ≤ M) → ‖f 0‖ < η →
      (∃ x ∈ Icc (0:ℝ) B, 1 ≤ ‖f (x:ℂ)‖) → ∃ z ∈ tube B δ, f z = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B / (δ/2))
  rw [div_lt_iff₀ (by positivity)] at hn
  let A := Real.log M + 1
  refine ⟨Real.exp (A - 3^n * A),Real.exp_pos _,?_⟩
  rintro f hf hb h0 ⟨x,hx,hx'⟩
  by_contra! h
  let F := fun x : ℝ => A - Real.log ‖f (x:ℂ)‖
  have hstep (x) (hx : x ∈ Icc 0 B) (y : ℝ) (hy : |y-x| ≤ δ/2) : F y ≤ 3 * F x := by
    have hsub : ball (x:ℂ) δ ⊆ tube B δ := fun _ hz => ⟨x,hx,hz⟩
    obtain ⟨L,hL,he⟩ := Inert.log_disk hδ (hf.mono hsub) (fun z hz => h z (hsub hz))
    have hle (z) (hz : z ∈ ball (x:ℂ) δ) : (L z).re ≤ Real.log M :=
      (he z hz).trans_le (Real.log_le_log (norm_pos_iff.mpr (h _ (hsub hz))) (hb _ (hsub hz)))
    have hd : dist (y:ℂ) (x:ℂ) ≤ 1/2*δ := by
      rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      linarith
    have hu := Inert.half_plane hδ hL.differentiableOn hle (by norm_num) le_rfl hd
    have hl := (neg_le_abs _).trans ((Complex.abs_re_le_norm (L y - L x)).trans hu)
    rw [Complex.sub_re,he _ (mem_ball.mpr (by linarith)),he _ (mem_ball_self hδ)] at hl
    unfold F A
    linarith
  have hx0 : F x ≤ A := sub_le_self _ (Real.log_nonneg hx')
  have hle := (chain_to_zero hδ F hstep n x hx (hx.2.trans hn.le)).trans
    (mul_le_mul_of_nonneg_left hx0 (by positivity))
  have hn0 : f 0 ≠ 0 := h 0 ⟨0,⟨le_rfl,hB.le⟩,by simpa using hδ⟩
  rw [← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hn0)] at h0
  simp only [F,Complex.ofReal_zero] at hle
  linarith

end Eac3

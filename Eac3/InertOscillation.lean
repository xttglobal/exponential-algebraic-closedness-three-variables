/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertHarnack

/-!
# Control of phase differences on a smaller disk

Suppose all real phases are bounded above by the same harmonic function
plus an error T. One phase at the centre is within T of this function.
Two applications of the half-plane bound control the full complex
differences in terms of T and the differences at the centre.
-/

open Metric
namespace Eac3.Inert

lemma oscillation {I : Type} {g : I → ℂ → ℂ} {L : ℂ → ℂ} {c : ℂ} {r T D : ℝ}
    (hr : 0 < r) (hT : 1 ≤ T) (hg : ∀ i, AnalyticOnNhd ℂ (g i) (ball c r))
    (hl : AnalyticOnNhd ℂ L (ball c r))
    (hu : ∀ z ∈ ball c r, ∀ i, (g i z).re ≤ (L z).re + T)
    {k : I} (hk : (L c).re ≤ (g k c).re + T)
    (hD : ∀ i j, ‖g i c - g j c‖ ≤ D)
    {z : ℂ} (hz : dist z c ≤ r/4) (i j : I) :
    ‖g i z - g j z‖ ≤ 6*D + 36*T := by
  have hk' (w : ℂ) (hw : w ∈ ball c (r/2)) : (L w).re ≤ (g k w).re + 7*T := by
    have h := half_plane (f := fun v => g k v - L v) (A := T) (t := 1/2)
      hr ((hg k).sub hl).differentiableOn
      (fun v hv => by rw [Complex.sub_re]; linarith [hu v hv k])
      (by norm_num) le_rfl (z := w) (by linarith [mem_ball.mp hw])
    have h' := (Complex.abs_re_le_norm _).trans h
    simp only [Complex.sub_re,abs_le] at h'
    linarith
  have hj (l : I) : ‖g l z - g k z‖ ≤ 3*D + 18*T := by
    have hs : ball c (r/2) ⊆ ball c r := ball_subset_ball (by linarith)
    have h := half_plane (f := fun v => g l v - g k v) (A := 8*T) (t := 1/2)
      (half_pos hr) (((hg l).sub (hg k)).differentiableOn.mono hs)
      (fun v hv => by rw [Complex.sub_re]; linarith [hu v (hs hv) l,hk' v hv])
      (by norm_num) le_rfl (z := z) (by linarith)
    have h' := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hD l k))).1
    exact (norm_le_norm_sub_add (g l z - g k z) (g l c - g k c)).trans (by
      linarith [hD l k])
  rw [← sub_sub_sub_cancel_right (g i z) (g j z) (g k z)]
  exact (norm_sub_le _ _).trans (by linarith [hj i,hj j])

end Eac3.Inert

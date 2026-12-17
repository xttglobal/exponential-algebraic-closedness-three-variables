/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertLogBound
import Eac3.InertOscillation

/-!
# Propagation on a disk in the absence of zeros

A bound D for the phase differences at the centre propagates to one
eighth of the disk with loss linear in D and the logarithm of M.
-/

open MvPolynomial Metric Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 700000

def Differences {I : Type} (e : I → Exponent) (b : BasePoint) (D : ℝ) : Prop :=
  ∀ i j, ‖eval b (phase (e i)) - eval b (phase (e j))‖ ≤ D

theorem disk_estimate {B : Set BasePoint} {I : Type} [Fintype I] [Nonempty I] {e : I → Exponent}
    {a : I → Test} (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c)
    (hinj : Function.Injective e) (hcoeff : ∀ i, a i ∉ vanishingIdeal ℂ B) :
    ∃ (T : Finset Test) (C : ℝ), 2 ≤ C ∧ ∀ {c : ℂ} {r M : ℝ} {x : ℂ → ℂ} {f : ℂ → BasePoint},
      Sheet B (ball c r) x f → 2 ≤ r → 2 ≤ M → (Fintype.card I : ℝ) ≤ M →
      (∀ z ∈ ball c r, Speed M x z) →
      (∀ z ∈ ball c r, ∀ p ∈ T, Controlled B M (f z) p) →
      (∀ z ∈ ball c r, total Finset.univ e a (f z) ≠ 0) →
      ∀ {D : ℝ}, Differences e (f c) D → ∀ z, dist z c ≤ r/8 →
        Differences e (f z) (6*D + 36*(C*(1+Real.log M))) := by
  obtain ⟨T,C,hC,hcomp⟩ := log_comparison hp hd he ha ht hinj hcoeff
  refine ⟨T,C,hC,fun {c r M x f} hf hr hm hcard hx hctl hn D hD z hz => ?_⟩
  obtain ⟨ha',hcomp'⟩ := hcomp hf hr hm hcard hx hctl hn
  have hr' : 0 < r := by linarith
  obtain ⟨L,hL,hlog⟩ := log_disk hr' (hf.analytic_total _ e a) hn
  let g := fun i w => eval (f w) (phase (e i))
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_max_image (fun i => (g i c).re) Finset.univ_nonempty
  have hu := log_total_upper hm hcard ha' (fun i => hk i (Finset.mem_univ i))
    (hn c (mem_ball_self hr'))
  have hs : ball c (r/2) ⊆ ball c r := ball_subset_ball (by linarith)
  have ht' : 2*Real.log M + 2 ≤ C*(1+Real.log M) := by
    nlinarith [mul_le_mul_of_nonneg_right hC (Real.log_nonneg (by linarith : 1 ≤ M))]
  have hT : 1 ≤ C*(1+Real.log M) := by linarith [Real.log_nonneg (by linarith : 1 ≤ M)]
  refine oscillation (g := g) (half_pos hr') hT
    (fun i => (hf.analytic (phase (e i))).mono hs) (hL.mono hs) ?_ (k := k) ?_ hD
    (by linarith : dist z c ≤ r/2/4)
  · intro w hw i
    rw [hlog w (hs hw)]
    exact hcomp' w hw i
  · rw [hlog c (mem_ball_self hr')]
    linarith

end Eac3.Inert

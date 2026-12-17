/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealMove
import Eac3.RealSolve

/-!
# An exponential point on a real chart

Choose the slope accuracy and the ratio of the radius to the size
bound once for both the real crossing and its complex correction.
-/

namespace Eac3.RealCase

open Eac3.Leg Metric

theorem solve_chart {V : Set (Pt 3)} {H : Finset AddPoly} {g : Fin 2 → ℝ} {m : Row}
    {T : Finset Pair} {C ξ K J : ℝ} (hg : ∃ i, Irrational (g i)) (hC : 1 ≤ C)
    (hl : Lines V H g m T C) (hξ : 0 < ξ) (hK : 1 ≤ K) (hJ : 0 < J) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧
    ∀ (a : YSpace) (L : YSpace → ℂ) (W : LogMap) (r M : ℝ),
      (∀ i, (a i).re = 0) → 1 ≤ M → D*M < r → |(L a).re| ≤ M →
      Good H (sheet L a) M → AnalyticOnNhd ℂ L (ball a r) →
      (∀ u ∈ ball a r, ∀ v ∈ ball a r,
        ‖L u - L v - ∑ i, (g i : ℂ)*(u i - v i)‖ ≤ η*‖u-v‖) →
      Lifted V m L a r ξ M K J W → ∃ y ∈ ball a r, ExpPt V (sheet L y) := by
  obtain ⟨A,B,η₁,D₁,hA,hB,hη₁,hD₁,hcross⟩ := get_crossing hC hl hξ hK hJ
  obtain ⟨η₂,D₂,hη₂,hD₂,hsolve⟩ := solve_crossing g hg A B ξ K J hA hB hξ hK hJ
  refine ⟨min η₁ η₂,max D₁ D₂,by positivity,by positivity,?_⟩
  intro a L W r M ha hM hr h0 hgood hL hgrad hW
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨x,hx,he,hbig⟩ := hcross a L W r M ha hM
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) hM0).trans_lt hr) h0 hgood hL
    (fun u hu v hv => (hgrad u hu v hv).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))) hW
  exact hsolve V m a L W r M ha hM
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hM0).trans_lt hr) hL
    (fun u hu v hv => (hgrad u hu v hv).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))) hW x hx he hbig

end Eac3.RealCase

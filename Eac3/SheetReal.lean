/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetSlope
import Eac3.SheetIncrement
import Eac3.SheetRate
import Eac3.SheetRescale

/-!
# Analytic sheets in a direction with imaginary first coordinate

The real part at the center is small even after a logarithmic loss.
On a smaller fixed relative ball the graph increments are approximated
by the linear equation of the limiting tangent plane.
-/

open MvPolynomial Filter Topology Metric

namespace Eac3

open Sheet

set_option maxHeartbeats 850000 in
theorem real_sheet {F q : MvPolynomial (Fin 3) ℂ}
    (hf : Irreducible F) (hq : Irreducible q) (hd : q ∣ topForm F) (hdeg : 0 < degreeOf 0 q)
    (H : Finset (MvPolynomial (Fin 3) ℂ)) (hh : ∀ G ∈ H, ¬F ∣ G) :
    ∃ B : MvPolynomial (Fin 3) ℂ, ¬q ∣ B ∧ B.IsHomogeneous B.totalDegree ∧
      ∀ (a : Fin 2 → ℂ) (w : ℂ), eval (Fin.cons w a) q = 0 → eval (Fin.cons w a) B ≠ 0 →
      eval (Fin.cons w a) (pderiv 0 q) ≠ 0 → w.re = 0 →
      ∃ (δ : ℝ) (N : ℕ) (L : ℝ → (Fin 2 → ℂ) → ℂ), 0 < δ ∧
        Tendsto (fun R => |(L R ((R:ℂ) • a)).re| * Real.log R / R) atTop (𝓝 0) ∧
        (∀ᶠ R : ℝ in atTop, AnalyticOnNhd ℂ (L R) (ball ((R:ℂ) • a) (δ*R)) ∧
          ∀ v ∈ ball ((R:ℂ) • a) (δ*R), let y := (Fin.cons (L R v) v : Fin 3 → ℂ)
          eval y F = 0 ∧ ∀ G ∈ H, (R^N)⁻¹ ≤ ‖eval y G‖ ∧ ‖eval y G‖ ≤ R^N) ∧
        (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ R : ℝ in atTop,
          ∀ u ∈ ball ((R:ℂ) • a) (η*R), ∀ v ∈ ball ((R:ℂ) • a) (η*R),
          ‖L R u - L R v - ∑ i : Fin 2,
            (-(eval (Fin.cons w a) (pderiv i.succ q)) / eval (Fin.cons w a) (pderiv 0 q)) *
            (u i - v i)‖ ≤ ε*‖u-v‖) := by
  obtain ⟨B,hB,hhB,hL⟩ := sheet_on_balls hf hq hd hdeg H hh
  obtain ⟨C,_,_,hC,hhC,_,hiso⟩ := full_test hf hq hd hdeg ∅ (by simp)
  have hBC := bad_product hq hB hC
  refine ⟨B*C,hBC,self_homogeneous (hhB.mul hhC) (fun h => hBC (by rw [h]; exact dvd_zero _)),
    fun a w hw hb hq' hw' => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hb
  obtain ⟨δ,N,l,L,hδ,hl,ha,he,hsol,hu⟩ := hL w a hw hb.1
  have he' : ∀ᶠ x in 𝓝 a, eval (Fin.cons (l x) x) q = 0 :=
    eventually_of_mem (ball_mem_nhds a hδ) he
  have hgrad := graph_gradient (ha a (mem_ball_self hδ)) he' (by rwa [hl])
  rw [hl] at hgrad
  refine ⟨δ,N,stretch L,hδ,?_,?_,?_⟩
  · obtain ⟨_,⟨g,hg,_,_,hi⟩,_⟩ := hiso w a hw hb.2
    have ht : Tendsto (fun x => (a,x)) (𝓝 w) (𝓝 (a,w)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hi' : ∀ᶠ x in 𝓝 w, eval (Fin.cons x a) (topForm F) = 0 → w = x := by
      filter_upwards [ht.eventually hi] with x hx he
      exact hg.symm.trans (hx he)
    apply stretch_center
    apply isolated_rate hi' _ _ hw'
    · exact hl ▸ hu.tendsto_at (mem_ball_self hδ)
    · filter_upwards [hsol] with R hR
      exact (hR.2 _ (mem_ball_self hδ)).1
  · filter_upwards [hsol,eventually_gt_atTop 0] with R hR hr
    refine ⟨analytic_stretch hr hR.1,fun v hv => ?_⟩
    have he := hR.2 _ (normalize_mem hr hv)
    have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp only at he ⊢
    rw [smul_cons,smul_inv_smul₀ hn] at he
    exact he
  · intro ε hε
    obtain ⟨η,hη,hη'⟩ := derivative_control hδ ha (hsol.mono fun _ h => h.1) hu hε
    refine ⟨η,hη,?_⟩
    filter_upwards [hη',eventually_gt_atTop 0] with R hR hr u hu v hv
    have hi := stretch_increment hr hR hu hv
    rw [hgrad] at hi
    exact hi

end Eac3

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealLines
import Eac3.RealLip

/-!
# A strip section in a ball times one complex variable
-/

namespace Eac3.RealCase
noncomputable section

open Metric Eac3.Leg

abbrev LogMap := ℂ → YSpace → ZSpace

def sheet (L : YSpace → ℂ) (y : YSpace) : ZSpace := Fin.cons (L y) y

def Lifted (V : Set (Pt 3)) (m : Row) (L : YSpace → ℂ) (a : YSpace)
    (r ξ M K J : ℝ) (W : LogMap) : Prop :=
  (∀ z ∈ band ξ, ∀ y ∈ ball a r,
    DifferentiableAt ℂ (fun p : ℂ × YSpace => W p.1 p.2) (z,y)) ∧
  (∀ z ∈ band ξ, ∀ y ∈ ball a r,
    mk (sheet L y) (cexp (W z y)) ∈ V ∧ (dot m (W z y)).re = z.re) ∧
  (∀ i, |(W 0 a i).re| ≤ K*M) ∧
  (∀ z ∈ band ξ, ∀ w ∈ band ξ, ‖W z a - W w a‖ ≤ J * ‖z-w‖) ∧
  ∀ z ∈ band ξ, ∀ y ∈ ball a (r/2), ∀ y' ∈ ball a (r/2),
    ‖W z y - W z y'‖ ≤ J/r * ‖y-y'‖

lemma ofReal_band {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) : (x:ℂ) ∈ band ξ := by
  change |(x:ℂ).im| < ξ
  simpa using hξ

lemma sheet_analytic {U : Set YSpace} {L : YSpace → ℂ} (h : AnalyticOnNhd ℂ L U) :
    ∀ i, AnalyticOnNhd ℂ (fun y => sheet L y i) U := by
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    simp only [sheet,Fin.cons_succ]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticOnNhd _

lemma analytic_cons (p : ℂ × YSpace) :
    AnalyticAt ℂ (fun x : ℂ × YSpace => (Fin.cons x.1 x.2 : ZSpace)) p := by
  apply analyticAt_pi_iff.mpr
  intro i
  cases i using Fin.cases with
  | zero => exact analyticAt_fst
  | succ i =>
    simp only [Fin.cons_succ]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _).comp
      (f := Prod.snd) analyticAt_snd

variable {F : AddPoly} {V : Set (Pt 3)} {m : Row}

theorem lifted_section (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hp : Primitive m) (hm : m ∉ Mv V hi) :
    ∃ (H : Finset AddPoly) (ξ ε K J : ℝ), (∀ G ∈ H, ¬ F ∣ G) ∧
      0 < ξ ∧ 0 < ε ∧ 1 ≤ K ∧ 0 < J ∧
      ∀ (L : YSpace → ℂ) (a : YSpace) (r M : ℝ), 0 < r → 1 ≤ M →
        Patch F H (sheet L) a (ball a r) M ε → AnalyticOnNhd ℂ L (ball a r) →
        ∃ W, Lifted V m L a r ξ M K J W := by
  obtain ⟨H,δ,ε,K,hH,hδ,hε,hK,h⟩ := character_section hc hi hd hF hp hm
  obtain ⟨ξ,J,hξ,hξ',hJ,hj⟩ := section_lip hδ hK
  refine ⟨H,ξ,ε,K,J,hH,hξ,hε,hK,hJ,?_⟩
  intro L a r M hr hM hpatch hL
  obtain ⟨W,hW,hsec,hbound⟩ := h _ _ _ _ isOpen_ball (convex_ball _ _) hM hpatch (sheet_analytic hL)
  obtain ⟨hu,hv⟩ := hj _ _ _ W hr hW hbound
  have hdom (z) (hz : z ∈ band ξ) (y) (hy : y ∈ ball a r) :
      Fin.cons z y ∈ domain (ball a r) δ := mem_domain hy (lt_of_lt_of_le hz hξ')
  refine ⟨fun z y => W (Fin.cons z y),?_,?_,?_,hu,hv⟩
  · intro z hz y hy
    exact (hW _ (hdom z hz y hy)).comp (z,y) (analytic_cons (z,y)).differentiableAt
  · intro z hz y hy
    simpa only [Fin.tail_cons,Fin.cons_zero] using hsec _ (hdom z hz y hy)
  intro i
  exact (hbound i).1 _ (mem_domain hpatch.1 (by simpa using hδ : |(0 : ℂ).im| < δ)) rfl

end
end Eac3.RealCase

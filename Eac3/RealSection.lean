/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealDomain
import Eac3.SurfaceGraph

/-!
# A logarithmic section over the whole strip

The first torus logarithm supplies the strip coordinate. The other two
logarithms have uniformly bounded changes in their real parts across
each unit interval, independent of the length of the strip.
-/

namespace Eac3.RealCase
noncomputable section

open Eac3.Leg MvPolynomial Surface

def Section (V : Set (Pt 3)) (m : Fin 3 → ℤ) (Y : YSpace → ZSpace)
    (U : Set YSpace) (δ M K : ℝ) (G : ZSpace → ZSpace) : Prop :=
  (∀ w ∈ domain U δ, DifferentiableAt ℂ G w) ∧
  (∀ w ∈ domain U δ, mk (Y (Fin.tail w)) (cexp (G w)) ∈ V ∧ (dot m (G w)).re = (w 0).re) ∧
  (∀ i, Bounds (domain U δ) (fun w => G w i) M K)

variable {F : AddPoly} {V : Set (Pt 3)}

lemma finite_upper {ι : Type} [Finite ι] (f g : ι → ℝ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ i, f i ≤ K ∧ g i ≤ K := by
  classical
  have hb := ((Set.finite_range f).union (Set.finite_range g)).bddAbove
  obtain ⟨k,hk⟩ := hb
  exact ⟨max k 1,le_max_right _ _,fun i =>
    ⟨(hk (Or.inl (Set.mem_range_self i))).trans (le_max_left _ _),
     (hk (Or.inr (Set.mem_range_self i))).trans (le_max_left _ _)⟩⟩

lemma section_of_graph {δ M K : ℝ} {β : ℂ} {Y : YSpace → ZSpace} {U : Set YSpace}
    {G : ZSpace → YSpace} (hβ : ‖β‖ = 1) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (hg : ∀ w ∈ domain U δ, DifferentiableAt ℂ G w)
    (hs : ∀ w ∈ domain U δ, complete (base (Y (Fin.tail w)) (param β (w 0))) (cexp (G w)) ∈ V)
    (hb : ∀ i, Bounds (domain U δ) (fun w => G w i) M K) :
    ∃ W, Section V (Pi.single 0 1) Y U δ M K W := by
  let W := fun w => (Fin.cons (firstLog β w) (G w) : ZSpace)
  refine ⟨W,?_,?_,?_⟩
  · intro w hw
    apply differentiableAt_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero =>
      change DifferentiableAt ℂ (fun x : ZSpace => Complex.log β + x 0) w
      fun_prop
    | succ j =>
      simp only [W,Fin.cons_succ]
      exact differentiableAt_pi.mp (hg w hw) j
  · intro w hw
    have he : cexp (W w) = Fin.cons (param β (w 0)) (cexp (G w)) := by
      funext i
      cases i using Fin.cases with
      | zero => exact firstLog_exp hβ w
      | succ j => simp [W,cexp]
    refine ⟨?_,?_⟩
    · rw [he]
      exact hs w hw
    · simpa [dot,Pi.single_apply,W] using firstLog_re hβ w
  · intro i
    cases i using Fin.cases with
    | zero => exact (firstLog_bound hβ _).mono hM hK
    | succ j => simpa only [W,Fin.cons_succ] using hb j

set_option maxHeartbeats 700000

theorem first_section (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi) :
    ∃ (H : Finset AddPoly) (δ ε K : ℝ), (∀ G ∈ H, ¬ F ∣ G) ∧ 0 < δ ∧ 0 < ε ∧ 1 ≤ K ∧
      ∀ (Y : YSpace → ZSpace) (a : YSpace) (U : Set YSpace) (M : ℝ),
        IsOpen U → Convex ℝ U → 1 ≤ M → Patch F H Y a U M ε →
        (∀ i, AnalyticOnNhd ℂ (fun y => Y y i) U) →
        ∃ W, Section V (Pi.single 0 1) Y U δ (K*M) K W := by
  classical
  obtain ⟨D,hD,himg⟩ := proj_surj hc hi
  choose P Δ d hΔ hrel hg using fun i : Fin 2 => sep_coord hc hi hd hF hm i.succ
  let T := Finset.univ.biUnion fun i => (P i).support.image (P i).coeff
  let S := insert D (Finset.univ.image Δ ∪ T)
  obtain ⟨δ,ε,C,hδ,hε,hC,ht⟩ := strip_tests F S
  obtain ⟨K,hK,hK'⟩ := finite_upper (fun i => 2 + 2*C + Real.log (terms F (P i)).card)
    (fun i => oscillation (terms F (P i)) C)
  refine ⟨collect F S,δ,ε,K,collect_ok F S,hδ,hε,hK,?_⟩
  intro Y a U M ho hcv hM hp hY
  have ho' := domain_open ho δ
  have hcv' := domain_convex hcv δ
  have hne := domain_nonempty (show U.Nonempty from ⟨a,hp.1⟩) hδ
  obtain ⟨β,hβ,hcond⟩ := ht Y a U M hp
  let b : ZSpace → SurfaceIndex → ℂ := fun w => base (Y (Fin.tail w)) (param β (w 0))
  have hz (w) (hw : w ∈ domain U δ) : b w ∈ zeroLocus ℂ (vanishingIdeal ℂ (surfaceProj '' V)) :=
    proj_locus hi hF hm (hp.2.1 _ hw.1)
  have hn (w) (hw : w ∈ domain U δ) (p : BasePoly) (h : p ∈ S)
      (h0 : p ∉ vanishingIdeal ℂ (surfaceProj '' V)) : eval (b w) p ≠ 0 :=
    ((hcond p h).1 w hw).mpr (active_nonempty hF h0)
  have hu (w) (hw : w ∈ domain U δ) := himg _ (hz w hw) (hn w hw D (Finset.mem_insert_self _ _) hD)
  have hr (w) (hw : w ∈ domain U δ) (i) := hg i _ (hz w hw)
    (hn w hw (Δ i) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem Δ (Finset.mem_univ _)))) (hΔ i))
  obtain ⟨G,hG,hsec⟩ := graph_log hc ho' hcv' hne b (analytic_base hY β δ) hu P d
    (fun x hx i => hrel i x hx) hr
  refine section_of_graph hβ (by nlinarith : 0 ≤ K * M) hK hG hsec (fun i => ?_)
  have hc' : ∀ j ∈ (P i).support, (P i).coeff j ∈ S := fun j hj =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ hj⟩))
  have hcont : ContinuousOn (fun w => G w i) (domain U δ) :=
    (continuous_apply i).comp_continuousOn (fun w hw => (hG w hw).continuousAt.continuousWithinAt)
  have hm' : 2*(M+C) + Real.log (terms F (P i)).card ≤ K*M := by
    have hk := (hK' i).1
    nlinarith [Real.log_natCast_nonneg (terms F (P i)).card]
  refine (test_bounds hcv' hcont hC.le hc' hcond ?_).mono hm' (hK' i).2
  intro w hw
  have hroot := hrel i _ (hsec w hw)
  rw [proj_complete] at hroot
  refine ⟨(hr w hw i).2.1,?_⟩
  simpa only [b,Function.comp_apply,complete,wc,mk,Sum.elim_inr,Fin.cons_succ,cexp] using hroot

end
end Eac3.RealCase

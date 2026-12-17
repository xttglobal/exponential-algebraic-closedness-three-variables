/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegJoint
import Eac3.SurfaceGraph

/-!
# Simultaneous analytic selection of the two branches

The gap in each list of root sizes prevents a branch from changing its
slope on a connected chart. A finite cover by equation loci then gives
a single pair of suitable branches on the entire chart.
-/

namespace Eac3.Leg
noncomputable section

open MvPolynomial Surface

abbrev Plane := Fin 2 → ℂ

variable {V : Set (Pt 3)} {U : Set Plane} {Z : Plane → Fin 3 → ℂ}
  {P Q : Equation} {b c : ℚ} {k l : ℕ} {L : ℝ}

lemma preserve_bound {f : Plane → ℝ} (hcv : Convex ℝ U) (hL : 0 < L)
    (hf : ContinuousOn f U) (hg : ∀ z ∈ U, f z ≤ L ∨ 2 * L < f z)
    {z : Plane} (hz : z ∈ U) (he : f z ≤ L) : ∀ w ∈ U, f w ≤ L := by
  intro w hw
  rcases hg w hw with h | h
  · exact h
  obtain ⟨u,hu,hu'⟩ := hcv.isPreconnected.intermediate_value hz hw hf
    (show 2 * L ∈ Set.Icc (f z) (f w) from ⟨by linarith,h.le⟩)
  rcases hg u hu with h' | h' <;> linarith

lemma analytic_expBase (hZ : ∀ i, AnalyticOnNhd ℂ (fun z => Z z i) U) :
    ∀ i, AnalyticOnNhd ℂ (fun z => expBase (Z z) i) U := by
  rintro (i | _)
  · exact hZ i
  · exact (hZ 0).cexp

lemma select_roots (ho : IsOpen U) (hcv : Convex ℝ U) (hne : U.Nonempty)
    (hZ : ∀ i, AnalyticOnNhd ℂ (fun z => Z z i) U) (hL : 0 < L)
    (h : ∀ z ∈ U, Controlled (P.map (eval (expBase (Z z)))) k b (Z z 0).re L) :
    ∃ r : Fin k → Plane → ℂ, (∀ i, AnalyticOnNhd ℂ (r i) U) ∧
      (∀ i, ∀ z ∈ U, r i z ≠ 0) ∧
      ∀ z ∈ U, ∀ v, (P.map (eval (expBase (Z z)))).IsRoot v →
        ErrorAt b (Z z 0).re v ≤ L →
        ∃ i, r i z = v ∧ ∀ w ∈ U, ErrorAt b (Z w 0).re (r i w) ≤ L := by
  have hsc : IsSimplyConnected U := by
    have := hcv.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace U)
  obtain ⟨r,hr,he⟩ := Family.roots (d := k) (p := fun z => P.map (eval (expBase (Z z))))
    ho hsc hne (fun _ hz => Family.analytic_value (analytic_expBase hZ) P hz)
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).2.1)
  have hs (i) (z) (hz : z ∈ U) := (h z hz).2.2 (r i z) ((he z hz _).mpr ⟨i,rfl⟩)
  refine ⟨r,hr,fun i z hz => (hs i z hz).1,?_⟩
  intro z hz v hv hbound
  obtain ⟨i,rfl⟩ := (he z hz v).mp hv
  refine ⟨i,rfl,preserve_bound (f := fun w => ErrorAt b (Z w 0).re (r i w))
    hcv hL ?_ (fun w hw => (hs i w hw).2) hz hbound⟩
  have hl := (hr i).continuousOn.norm.log (fun w hw => norm_ne_zero_iff.mpr (hs i w hw).1)
  exact (hl.sub (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
    (hZ 0).continuousOn))).abs

set_option maxHeartbeats 600000

theorem select_pair (hc : IsClosedG V) (ho : IsOpen U) (hcv : Convex ℝ U) (hne : U.Nonempty)
    (hZ : ∀ i, AnalyticOnNhd ℂ (fun z => Z z i) U) (hL : 0 < L)
    (h : ∀ z ∈ U, Joint V P Q k l b c (expBase (Z z)) (Z z 0).re L) :
    ∃ r s : Plane → ℂ, AnalyticOnNhd ℂ r U ∧ AnalyticOnNhd ℂ s U ∧
      ∀ z ∈ U, complete (expBase (Z z)) ![r z,s z] ∈ V ∧ r z ≠ 0 ∧ s z ≠ 0 ∧
        ErrorAt b (Z z 0).re (r z) ≤ L ∧ ErrorAt c (Z z 0).re (s z) ≤ L := by
  obtain ⟨r,hr,hr0,hr'⟩ := select_roots ho hcv hne hZ hL (fun z hz => (h z hz).1)
  obtain ⟨s,hs,hs0,hs'⟩ := select_roots ho hcv hne hZ hL (fun z hz => (h z hz).2.1)
  let I := {i : Fin k // ∀ z ∈ U, ErrorAt b (Z z 0).re (r i z) ≤ L}
  let J := {j : Fin l // ∀ z ∈ U, ErrorAt c (Z z 0).re (s j z) ≤ L}
  let x := fun (a : I × J) (z : Plane) => complete (expBase (Z z)) ![r a.1 z,s a.2 z]
  have hcov (z) (hz : z ∈ U) : ∃ a, x a z ∈ V := by
    obtain ⟨p,hp,hp',h1,h2,h3,h4⟩ := (h z hz).2.2
    obtain ⟨i,hi,hb⟩ := hr' z hz _ h1 h3
    obtain ⟨j,hj,hc'⟩ := hs' z hz _ h2 h4
    refine ⟨(⟨i,hb⟩,⟨j,hc'⟩),?_⟩
    change complete (expBase (Z z)) ![r i z,s j z] ∈ V
    have hw : ![r i z,s j z] = (fun t : Fin 2 => wc p t.succ) := by
      funext t
      fin_cases t
      · exact hi
      · exact hj
    rwa [hw,← hp',complete_proj]
  have hx (a : I × J) : ∀ j, AnalyticOnNhd ℂ (fun z => x a z j) U := by
    rintro (j | j)
    · exact hZ j
    fin_cases j
    · exact analytic_expBase hZ (.inr ())
    · exact hr a.1
    · exact hs a.2
  have ht (a : I × J) (z) (hz : z ∈ U) : x a z ∈ torus 3 := by
    intro j
    fin_cases j
    · exact Complex.exp_ne_zero _
    · exact hr0 a.1 z hz
    · exact hs0 a.2 z hz
  obtain ⟨a,ha⟩ := select_graph hc ho hcv hne x hx ht hcov
  exact ⟨r a.1,s a.2,hr _,hs _,fun z hz =>
    ⟨ha z hz,hr0 _ z hz,hs0 _ z hz,a.1.property z hz,a.2.property z hz⟩⟩

end
end Eac3.Leg

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeBranches

/-!
# Lifting a simple root along an analytic map

The parameter map need not be injective. In particular it can be the
exponential map in one coordinate, with unrestricted auxiliary parameters.
-/

open Set Filter Topology MvPolynomial

namespace Eac3.Sheet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : ℕ} {U : Set (Fin n → ℂ)} {W : Set E} {P : Branches.Family n}

/-- The polynomial is of fixed degree on the indicated open set
and all its roots are simple. -/
def Simple (P : Branches.Family n) (U : Set (Fin n → ℂ)) : Prop :=
  ∀ y ∈ U, (P.map (eval y)).natDegree = P.natDegree ∧ P.map (eval y) ≠ 0 ∧
    ∀ x, (P.map (eval y)).eval x = 0 → (P.map (eval y)).derivative.eval x ≠ 0

omit [NormedSpace ℂ E] in
lemma locally_unique (hP : Simple P U) {φ : E → Fin n → ℂ} {x : E} (hx : φ x ∈ U)
    (hφ : ContinuousAt φ x) {f g : E → ℂ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hr : ∀ᶠ y in 𝓝 x, (P.map (eval (φ y))).eval (f y) = 0)
    (hs : ∀ᶠ y in 𝓝 x, (P.map (eval (φ y))).eval (g y) = 0) (h : f x = g x) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨b,_,_,_,hu⟩ := Branches.local_root P (φ x) (f x) hr.self_of_nhds
    ((hP _ hx).2.2 _ hr.self_of_nhds)
  have hfg := (hφ.prodMk_nhds hf).eventually hu
  rw [h] at hu
  filter_upwards [hfg,(hφ.prodMk_nhds hg).eventually hu,hr,hs] with y hy hy' hyr hys
  exact (hy hyr).symm.trans (hy' hys)

lemma analytic_lift (hP : Simple P U) (ho : IsOpen W) {φ : E → Fin n → ℂ}
    (hm : MapsTo φ W U) (hφ : AnalyticOnNhd ℂ φ W) {f : E → ℂ}
    (hf : ContinuousOn f W) (hr : ∀ x ∈ W, (P.map (eval (φ x))).eval (f x) = 0) :
    AnalyticOnNhd ℂ f W := by
  intro x hx
  obtain ⟨b,_,hb,_,hu⟩ := Branches.local_root P (φ x) (f x) (hr x hx)
    ((hP _ (hm hx)).2.2 _ (hr x hx))
  apply (hb.comp (hφ x hx)).congr
  have hc : ContinuousAt (fun y => (φ y, f y)) x :=
    (hφ x hx).continuousAt.prodMk (hf.continuousAt (ho.mem_nhds hx))
  filter_upwards [ho.mem_nhds hx,hc.eventually hu] with y hy hy'
  exact hy' (hr y hy)

lemma lift_root (hU : IsOpen U) (hP : Simple P U) (ho : IsOpen W) (hc : Convex ℝ W)
    {φ : E → Fin n → ℂ} (hm : MapsTo φ W U) (hφ : AnalyticOnNhd ℂ φ W)
    {x : E} (hx : x ∈ W) {w : ℂ} (hw : (P.map (eval (φ x))).eval w = 0) :
    ∃ f : E → ℂ, AnalyticOnNhd ℂ f W ∧ f x = w ∧
      ∀ y ∈ W, (P.map (eval (φ y))).eval (f y) = 0 := by
  classical
  let F := fun y t => (P.map (eval y)).eval t = 0
  have hcov : IsCoveringMapOn (Branches.proj F) U := by
    intro z hz
    obtain ⟨A,hzA,hA,b,hb,hi,he⟩ := Branches.local_enum P hU
      (fun y hy => (hP y hy).1) (fun y hy => (hP y hy).2.1) (fun y hy => (hP y hy).2.2) hz
    exact (Branches.evenly_covered (F := F) z hzA hA b hb hi he).to_isEvenlyCovered_preimage
  have := hc.contractibleSpace ⟨x,hx⟩
  have := ho.locallyPathConnectedSpace
  let a : W := ⟨x,hx⟩
  let g : C(W,Fin n → ℂ) := ⟨fun y => φ y, hφ.continuousOn.domRestrict⟩
  let pt : Branches.Total F := ⟨(φ x,w),hw⟩
  obtain ⟨s,⟨hs,hs'⟩,_⟩ := hcov.existsUnique_continuousMap_lifts g (a₀ := a) (e₀ := pt) rfl
    (fun y => hm y.2)
  let f := fun y => if h : y ∈ W then (s ⟨y,h⟩).val.2 else (0 : ℂ)
  have he (y : W) : f y = (s y).val.2 := by simp [f]
  have hcont : ContinuousOn f W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_snd.comp (continuous_subtype_val.comp s.continuous)).congr
      fun y => (he y).symm
  have hr (y) (hy : y ∈ W) : (P.map (eval (φ y))).eval (f y) = 0 := by
    let z : W := ⟨y,hy⟩
    have hz : (s z).val.1 = φ z := congrFun hs' z
    change F (φ z) (f z)
    rw [he, ← hz]
    exact (s z).2
  exact ⟨f,analytic_lift hP ho hm hφ hcont hr, (he a).trans (by rw [hs]), hr⟩

end Eac3.Sheet

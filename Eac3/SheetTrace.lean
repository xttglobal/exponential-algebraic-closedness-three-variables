/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# Analytic dependence of restrictions to a compact set

The strict derivative of a two-variable analytic function controls its
increments in the second variable uniformly on a compact set of first
variables. This makes the restriction an analytic function into the Banach
space of continuous functions on that set.
-/

open Filter Set Topology

noncomputable section
namespace Eac3.Sheet

variable {f : ℂ × ℂ → ℂ} {x y : ℂ}

/-- Vary the base point in the first coordinate as well as the
increment in the second coordinate. -/
lemma uniform_increment (ha : AnalyticAt ℂ f (x,y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (y,x),
      ‖f (p.2,p.1) - f (p.2,y) - (p.1-y) • fderiv ℂ f (p.2,y) (0,1)‖ ≤ ε * ‖p.1-y‖ := by
  let D := fderiv ℂ f (x,y)
  have h := Asymptotics.isLittleO_iff.mp
    (hasStrictFDerivAt_iff_isLittleO.mp ha.hasStrictFDerivAt) (half_pos hε)
  have ht : Tendsto (fun p : ℂ × ℂ => ((p.2,p.1),(p.2,y)))
      (𝓝 (y,x)) (𝓝 ((x,y),(x,y))) :=
    (continuousAt_snd.prodMk_nhds continuousAt_fst).prodMk_nhds
      (continuousAt_snd.prodMk_nhds tendsto_const_nhds)
  have hD : Tendsto (fun p : ℂ × ℂ => ‖D - fderiv ℂ f (p.2,y)‖) (𝓝 (y,x)) (𝓝 0) := by
    have h' : Tendsto (fun p : ℂ × ℂ => (p.2,y)) (𝓝 (y,x)) (𝓝 (x,y)) :=
      continuousAt_snd.prodMk_nhds tendsto_const_nhds
    simpa [D] using ((tendsto_const_nhds (x := D)).sub
      (ha.fderiv.continuousAt.tendsto.comp h')).norm
  filter_upwards [ht.eventually h,hD.eventually_lt_const (half_pos hε)] with p hp hp'
  let v : ℂ × ℂ := (0,p.1-y)
  have hv : ‖v‖ = ‖p.1-y‖ := by simp [v,Prod.norm_def]
  have hv' : v = (p.1-y) • ((0,1) : ℂ × ℂ) := by simp [v]
  have h1 : ‖f (p.2,p.1) - f (p.2,y) - D v‖ ≤ ε/2 * ‖p.1-y‖ := by
    simpa only [D,Prod.mk_sub_mk,sub_self,← show v = (0,p.1-y) from rfl,hv] using hp
  have h2 := (D - fderiv ℂ f (p.2,y)).le_opNorm v
  rw [sub_apply,hv] at h2
  rw [← map_smul, ← hv', ← sub_add_sub_cancel (f (p.2,p.1) - f (p.2,y)) (D v)]
  apply le_trans (norm_add_le _ _)
  linarith [h2.trans (mul_le_mul_of_nonneg_right hp'.le (norm_nonneg (p.1-y)))]

variable {K : Set ℂ} [CompactSpace K]

lemma trace_derivative {T : ℂ → C(K,ℂ)} (ha : ∀ x ∈ K, AnalyticAt ℂ f (x,y))
    (he : ∀ᶠ v in 𝓝 y, ∀ x : K, T v x = f (x,v)) :
    DifferentiableAt ℂ T y := by
  let d : C(K,ℂ) := ⟨fun x => fderiv ℂ f (x,y) (0,1),by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ht : ContinuousAt (fun z : K => (z.val,y)) x :=
      continuous_subtype_val.continuousAt.prodMk continuousAt_const
    exact ((ha x x.2).fderiv.continuousAt.comp (f := fun z : K => (z.val,y)) ht).clm_apply continuousAt_const⟩
  refine (show HasDerivAt T d y from ?_).differentiableAt
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hK := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  have hu : ∀ᶠ v in 𝓝 y, ∀ x ∈ K,
      ‖f (x,v) - f (x,y) - (v-y) • fderiv ℂ f (x,y) (0,1)‖ ≤ ε * ‖v-y‖ :=
    hK.eventually_forall_of_forall_eventually fun x hx => uniform_increment (ha x hx) hε
  filter_upwards [hu,he] with v hv he'
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply,he' x,he.self_of_nhds x]
  exact hv x x.2

lemma trace_analytic (ha : ∀ᶠ v in 𝓝 y, ∀ x ∈ K, AnalyticAt ℂ f (x,v)) :
    ∃ T : ℂ → C(K,ℂ), AnalyticAt ℂ T y ∧ ∀ᶠ v in 𝓝 y, ∀ x : K, T v x = f (x,v) := by
  classical
  let T := fun v : ℂ => if h : ∀ x ∈ K, AnalyticAt ℂ f (x,v) then
    (⟨fun x => f (x,v),by
      apply continuous_iff_continuousAt.mpr
      intro x
      have ht : ContinuousAt (fun z : K => (z.val,v)) x :=
        continuous_subtype_val.continuousAt.prodMk continuousAt_const
      exact (h x x.2).continuousAt.comp (f := fun z : K => (z.val,v)) ht⟩ : C(K,ℂ)) else 0
  have he : ∀ᶠ v in 𝓝 y, ∀ x : K, T v x = f (x,v) := by
    filter_upwards [ha] with v hv x
    unfold T
    rw [dite_eq_left hv]
    rfl
  refine ⟨T,Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_,he⟩
  filter_upwards [ha,he.eventually_nhds] with v hv hv'
  exact trace_derivative hv hv'

end Eac3.Sheet

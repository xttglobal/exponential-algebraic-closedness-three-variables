/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetTrace
import Eac3.SheetMean

/-!
# A removable singularity with one auxiliary complex parameter

A bounded analytic function on a punctured bidisk extends jointly
analytically. On a fixed circle the boundary values and the Cauchy kernel
are analytic maps into the same Banach algebra. Their product and its
mean are therefore analytic in both variables at once. The one-variable
removable singularity theorem identifies the mean with the given function.
-/

open Metric Filter Set Topology

namespace Eac3.Sheet

variable {f : ℂ × ℂ → ℂ} {y : ℂ} {r δ C : ℝ}

lemma trace_kernel (hr : 0 < r) :
    ∃ T : ℂ → C(Boundary r,ℂ), AnalyticAt ℂ T 0 ∧
      ∀ᶠ v in 𝓝 (0 : ℂ), ∀ z : Boundary r, T v z = (z : ℂ) / (z - v) := by
  let k : ℂ × ℂ → ℂ := fun p => p.1 / (p.1 - p.2)
  apply trace_analytic (f := k)
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with v hv z hz
  apply analyticAt_fst.div (analyticAt_fst.sub analyticAt_snd)
  exact sub_ne_zero.mpr (fun e : z = v =>
    (mem_ball.mp hv).ne (e ▸ mem_sphere.mp hz))

lemma mean_slice (hr : 0 < r)
    (ha : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 → AnalyticAt ℂ f (z,y) ∧ ‖f (z,y)‖ ≤ C)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) r) (hu0 : u ≠ 0) (T K : C(Boundary r,ℂ))
    (hT : ∀ z : Boundary r, T z = f (z,y))
    (hK : ∀ z : Boundary r, K z = (z : ℂ) / (z - u)) :
    meanCLM hr (K * T) = f (u,y) := by
  let h := fun z : ℂ => f (z,y)
  let h' := Function.update h 0 (limUnder (𝓝[≠] (0:ℂ)) h)
  have hd : DifferentiableOn ℂ h (closedBall 0 r \ {(0 : ℂ)}) := by
    intro z hz
    have hp : AnalyticAt ℂ (fun t : ℂ => (t,y)) z := analyticAt_id.prod analyticAt_const
    exact ((ha z hz.1 hz.2).1.comp (f := fun t : ℂ => (t,y)) hp).differentiableAt.differentiableWithinAt
  have hdiff : DifferentiableOn ℂ h' (closedBall 0 r) := by
    apply Complex.differentiableOn_update_limUnder_of_bddAbove (closedBall_mem_nhds _ hr) hd
    refine ⟨C,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (ha z hz.1 hz.2).2
  have hm : DiffContOnCl ℂ h' (ball 0 |r|) :=
    (hdiff.mono (by rw [abs_of_pos hr]; exact closure_ball_subset_closedBall)).diffContOnCl
  have he := hm.circleAverage_smul_div (w := u) (by rwa [abs_of_pos hr])
  have hu' : h' u = f (u,y) := Function.update_of_ne hu0 _ _
  refine Eq.trans ?_ (he.trans hu')
  apply meanCLM_eq
  intro z
  have hn : (z : ℂ) ≠ 0 := ne_of_mem_sphere z.2 hr.ne'
  rw [ContinuousMap.mul_apply,hK,hT,sub_zero,smul_eq_mul,
    show h' z = f (z,y) from Function.update_of_ne hn _ _]

theorem removable_parameter
    (hb : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,y), p.1 ≠ 0 → AnalyticAt ℂ f p ∧ ‖f p‖ ≤ C) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (0,y) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0,y), p.1 ≠ 0 → g p = f p := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hb
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have ha (v : ℂ) (hv : v ∈ ball y r) (z : ℂ) (hz : z ∈ closedBall 0 r) (h0 : z ≠ 0) :
      AnalyticAt ℂ f (z,v) ∧ ‖f (z,v)‖ ≤ C := by
    apply h _ h0
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨(mem_closedBall.mp hz).trans_lt (half_lt_self hδ),
      (mem_ball.mp hv).trans (half_lt_self hδ)⟩
  have ha' : ∀ᶠ v in 𝓝 y, ∀ z ∈ sphere (0 : ℂ) r, AnalyticAt ℂ f (z,v) := by
    filter_upwards [ball_mem_nhds y hr] with v hv z hz
    exact (ha v hv z (sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr.ne')).1
  obtain ⟨T,hT,hTe⟩ := trace_analytic ha'
  obtain ⟨K,hK,hKe⟩ := trace_kernel hr
  let M := fun p : ℂ × ℂ => K p.1 * T p.2
  have hM : AnalyticAt ℂ M (0,y) :=
    (hK.comp (f := Prod.fst) analyticAt_fst).mul (hT.comp (f := Prod.snd) analyticAt_snd)
  refine ⟨(meanCLM hr) ∘ M,((meanCLM hr).analyticAt _).comp hM,?_⟩
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 r := ball_mem_nhds _ hr
  have hv : ∀ᶠ v in 𝓝 y, v ∈ ball y r := ball_mem_nhds _ hr
  filter_upwards [(ht.and hKe).prodMk_nhds (hv.and hTe)] with p hp hp'
  exact mean_slice hr (ha _ hp.2.1) hp.1.1 hp' _ _ hp.2.2 hp.1.2

end Eac3.Sheet

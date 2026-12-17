/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# The mean on a circle as a continuous linear functional

We work with a continuous function defined on the circle itself.
Any extension to the plane gives the same circle average.
-/

open Metric Set
open scoped Real

noncomputable section

namespace Eac3.Sheet

variable {r : ℝ}

abbrev Boundary (r : ℝ) := ↥(sphere (0 : ℂ) r)

open Classical in
def outsideZero (f : C(Boundary r,ℂ)) (z : ℂ) :=
  if h : z ∈ sphere (0 : ℂ) r then f ⟨z,h⟩ else 0

lemma outsideZero_apply (f : C(Boundary r,ℂ)) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) r) : outsideZero f z = f ⟨z,hz⟩ := by
  simp only [outsideZero,dite_eq_left hz]

lemma outsideZero_cont (f : C(Boundary r,ℂ)) : ContinuousOn (outsideZero f) (sphere 0 r) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact f.continuous.congr fun x => (outsideZero_apply f x.2).symm

def meanCLM (hr : 0 < r) : C(Boundary r,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (show C(Boundary r,ℂ) →ₗ[ℂ] ℂ from
      { toFun := fun f => Real.circleAverage (outsideZero f) 0 r
        map_add' := by
          intro f g
          rw [← Real.circleAverage_fun_add ((outsideZero_cont f).circleIntegrable hr.le)
            ((outsideZero_cont g).circleIntegrable hr.le)]
          apply Real.circleAverage_congr_sphere
          intro x hx
          rw [abs_of_pos hr] at hx
          simp only [outsideZero_apply _ hx,ContinuousMap.add_apply]
        map_smul' := by
          intro c f
          rw [RingHom.id_apply,← Real.circleAverage_fun_smul]
          apply Real.circleAverage_congr_sphere
          intro x hx
          rw [abs_of_pos hr] at hx
          simp only [outsideZero_apply _ hx,ContinuousMap.smul_apply] })
    1 (by
      intro f
      rw [one_mul]
      apply Real.norm_circleAverage_le_circleAverage_norm.trans
      apply Real.circleAverage_mono_on_of_le_circle ((outsideZero_cont f).norm.circleIntegrable hr.le)
      intro z hz
      rw [abs_of_pos hr] at hz
      rw [outsideZero_apply _ hz]
      exact f.norm_coe_le_norm _)

lemma meanCLM_eq (hr : 0 < r) (g : C(Boundary r,ℂ)) (f : ℂ → ℂ)
    (h : ∀ x : Boundary r, g x = f x) : meanCLM hr g = Real.circleAverage f 0 r := by
  apply Real.circleAverage_congr_sphere (f₁ := outsideZero g)
  intro z hz
  rw [abs_of_pos hr] at hz
  rw [outsideZero_apply _ hz,h]

end Eac3.Sheet

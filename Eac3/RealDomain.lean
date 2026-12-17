/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealRoots

/-!
# A ball times an infinite horizontal strip
-/

namespace Eac3.RealCase

open Set Eac3.Leg

variable {U : Set YSpace} {δ : ℝ}

lemma tail_analytic : AnalyticOnNhd ℂ (Fin.tail : ZSpace → YSpace) Set.univ := by
  intro w _
  apply analyticAt_pi_iff.mpr
  intro i
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i.succ).analyticAt _

lemma domain_open (ho : IsOpen U) (δ : ℝ) : IsOpen (domain U δ) := by
  have ht : Continuous (Fin.tail : ZSpace → YSpace) :=
    continuous_iff_continuousAt.mpr fun w => (tail_analytic w trivial).continuousAt
  have hb : IsOpen (band δ) := isOpen_lt Complex.continuous_im.abs continuous_const
  exact (ho.preimage ht).inter (hb.preimage (continuous_apply 0))

lemma domain_convex (hc : Convex ℝ U) (δ : ℝ) : Convex ℝ (domain U δ) := by
  let T : ZSpace →ₗ[ℝ] YSpace := LinearMap.pi fun i => LinearMap.proj i.succ
  let L : ZSpace →ₗ[ℝ] ℝ := Complex.imCLM.toLinearMap.comp (LinearMap.proj 0)
  have he : domain U δ = (T ⁻¹' U) ∩ (L ⁻¹' Ioo (-δ) δ) := by
    ext w
    change (_ ∧ |(w 0).im| < δ) ↔ (_ ∧ _)
    rw [abs_lt]
    rfl
  rw [he]
  exact (hc.linear_preimage T).inter ((convex_Ioo _ _).linear_preimage L)

lemma mem_domain {a : YSpace} (ha : a ∈ U) {u : ℂ} (hu : |u.im| < δ) :
    Fin.cons u a ∈ domain U δ := by
  simp only [domain,Set.mem_ofPred_eq,Fin.tail_cons,Fin.cons_zero]
  exact ⟨ha,hu⟩

lemma domain_nonempty (hne : U.Nonempty) (hδ : 0 < δ) : (domain U δ).Nonempty := by
  obtain ⟨a,ha⟩ := hne
  exact ⟨Fin.cons 0 a,mem_domain ha (by simpa using hδ)⟩

lemma analytic_base {Y : YSpace → ZSpace} (hY : ∀ i, AnalyticOnNhd ℂ (fun y => Y y i) U)
    (β : ℂ) (δ : ℝ) : ∀ i, AnalyticOnNhd ℂ
      (fun w => base (Y (Fin.tail w)) (param β (w 0)) i) (domain U δ) := by
  rintro (i|i) w hw
  · exact (hY i _ hw.1).comp (f := Fin.tail) (tail_analytic w trivial)
  · have hp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) 0).analyticAt w
    exact analyticAt_const.mul hp.cexp

noncomputable def firstLog (β : ℂ) (w : ZSpace) : ℂ := Complex.log β + w 0

lemma firstLog_exp {β : ℂ} (hβ : ‖β‖ = 1) (w : ZSpace) :
    Complex.exp (firstLog β w) = param β (w 0) := by
  have hb : β ≠ 0 := norm_ne_zero_iff.mp (by simp [hβ])
  rw [firstLog,Complex.exp_add,Complex.exp_log hb,param]

lemma firstLog_re {β : ℂ} (hβ : ‖β‖ = 1) (w : ZSpace) : (firstLog β w).re = (w 0).re := by
  rw [firstLog,Complex.add_re,Complex.log_re,hβ,Real.log_one,zero_add]

lemma firstLog_bound {β : ℂ} (hβ : ‖β‖ = 1) (D : Set ZSpace) :
    Bounds D (firstLog β) 0 1 := by
  constructor
  · intro u _ hu
    simp [firstLog_re hβ,hu]
  · intro u _ v _ hd
    rwa [firstLog_re hβ,firstLog_re hβ]

end Eac3.RealCase

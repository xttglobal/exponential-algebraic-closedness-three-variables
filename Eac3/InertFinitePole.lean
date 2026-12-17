/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertPolePoint

/-!
# A finite pole gives exponential growth in the logarithmic parameter

If the denominator vanishes at a point of the exponential graph and
the numerator does not, subtraction of the central value gives one
factor of the displacement. The derivative controls the remaining
factor even at a multiple zero.
-/

open Filter Topology
noncomputable section
namespace Eac3.Inert

def Fast (P Q : TPoly) : Prop :=
  ∃ (x : ℂ → ℂ) (c : ℝ), (x = id ∨ x = (fun z => -z) ∨
    ∃ x₀, x = fun z => x₀ + Complex.exp (-z)) ∧ 0 < c ∧
      ∀ᶠ u : ℝ in atTop, Real.exp (c*u) * ‖evalT (x u) Q‖ ≤ ‖evalT (x u) P‖

lemma Fast.mul {P Q : TPoly} (h : Fast P Q) (R : TPoly) : Fast (R*P) (R*Q) := by
  obtain ⟨x,c,hx,hc,hh⟩ := h
  refine ⟨x,c,hx,hc,?_⟩
  filter_upwards [hh] with u hu
  rw [map_mul,map_mul,norm_mul,norm_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu (norm_nonneg _)

lemma analytic_evalT (P : TPoly) (x : ℂ) : AnalyticAt ℂ (fun z => evalT z P) x := by
  obtain ⟨P,rfl⟩ := expandT.surjective P
  simp only [evalT_expandT]
  exact analytic_pair_eval P x (Set.mem_univ _)

lemma finite_pole {P Q : TPoly} {x₀ : ℂ} (hq : evalT x₀ Q = 0) (hp : evalT x₀ P ≠ 0) :
    Fast P Q := by
  let x := fun z : ℂ => x₀ + Complex.exp (-z)
  refine ⟨x,1/2,Or.inr (Or.inr ⟨x₀,rfl⟩),by norm_num,?_⟩
  have h0 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have ht : Tendsto (fun u : ℝ => x u) atTop (𝓝 x₀) := by
    simpa [x,Function.comp_def] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).const_add x₀
  let f := fun x : ℂ => evalT x Q
  let g := dslope f x₀
  have hg : ContinuousAt g x₀ := continuousAt_dslope_same.mpr (analytic_evalT Q x₀).differentiableAt
  have hhalf : Tendsto (fun u : ℝ => Real.exp (-(u/2))) atTop (𝓝 0) :=
    h0.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have hl := hhalf.mul (hg.tendsto.comp ht).norm
  have hr := ((analytic_evalT P x₀).continuousAt.tendsto.comp ht).norm
  have hh := hl.eventually_lt hr (by rw [zero_mul]; exact norm_pos_iff.mpr hp)
  filter_upwards [hh] with u hu
  have he : Complex.exp (-(u:ℂ)) * g (x u) = evalT (x u) Q := by
    have h := sub_smul_dslope_of_zero (f := f) hq (x u)
    rw [smul_eq_mul,show x (u:ℂ) - x₀ = Complex.exp (-(u:ℂ)) by simp [x]] at h
    exact h
  rw [← he,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,← mul_assoc,
    ← Real.exp_add,show (1:ℝ)/2*u + -u = -(u/2) by ring]
  exact hu.le

end Eac3.Inert

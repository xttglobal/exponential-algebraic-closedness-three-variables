/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetScale
import Eac3.SheetAlgebra

/-!
# Persistence of a root at infinity

The maximum modulus principle applied to the reciprocal gives a root inside the disc.
-/

open MvPolynomial Set Metric Filter Topology

noncomputable section

namespace Eac3.Sheet

variable {n : ℕ}

lemma root_in_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ sphere (0 : ℂ) r, ‖f 0‖ < ‖f x‖) :
    ∃ x : ℂ, ‖x‖ < r ∧ f x = 0 := by
  by_contra! h
  have hn (x : ℂ) (hx : x ∈ closure (ball (0 : ℂ) r)) : f x ≠ 0 := by
    rw [closure_eq_self_union_frontier,frontier_ball _ hr.ne',mem_union] at hx
    rcases hx with hx|hx
    · exact h x (by simpa using hx)
    · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (hs x hx))
  have h0 := subset_closure (mem_ball_self (x := (0 : ℂ)) hr)
  obtain ⟨x,hx,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨0,mem_ball_self hr⟩ (hf.diffContOnCl.inv hn)
  have hx' := hn x (frontier_subset_closure hx)
  rw [frontier_ball _ hr.ne'] at hx
  have hl : ‖(f 0)⁻¹‖ ≤ ‖(f x)⁻¹‖ := hm h0
  rw [norm_inv,norm_inv] at hl
  exact not_lt_of_ge hl ((inv_lt_inv₀ (norm_pos_iff.mpr hx')
    (norm_pos_iff.mpr (hn 0 h0))).mpr (hs x hx))

def slice (F : MvPolynomial (Fin (n + 1)) ℂ) (p : ℂ × (Fin n → ℂ)) (x : ℂ) : ℂ :=
  scaled F p.1 (Fin.cons x p.2)

lemma continuous_slice (F : MvPolynomial (Fin (n + 1)) ℂ) :
    Continuous (fun z : (ℂ × (Fin n → ℂ)) × ℂ => slice F z.1 z.2) :=
  by
    let g := fun z : (ℂ × (Fin n → ℂ)) × ℂ =>
      (z.1.1, (Fin.cons z.2 z.1.2 : Fin (n+1) → ℂ))
    have hcons : Continuous (fun z : (ℂ × (Fin n → ℂ)) × ℂ =>
        (Fin.cons z.2 z.1.2 : Fin (n+1) → ℂ)) := by
      apply continuous_pi
      intro i
      cases i using Fin.cases with
      | zero => exact continuous_snd
      | succ i =>
        simp only [Fin.cons_succ]
        exact (continuous_apply i).comp continuous_fst.snd
    have hg : Continuous g := continuous_fst.fst.prodMk hcons
    simpa only [Function.comp_def, g, slice] using (continuous_scaled F).comp hg

lemma differentiable_slice (F : MvPolynomial (Fin (n + 1)) ℂ) (p : ℂ × (Fin n → ℂ)) :
    Differentiable ℂ (slice F p) := by
  intro x
  apply AnalyticAt.differentiableAt
  let g := fun t : ℂ => (p.1, (Fin.cons t p.2 : Fin (n+1) → ℂ))
  have hg : AnalyticAt ℂ g x := by
    apply analyticAt_const.prod
    apply analyticAt_pi_iff.mpr
    intro i
    cases i using Fin.cases
    · exact analyticAt_id
    · exact analyticAt_const
  exact (analytic_scaled F (g x)).comp hg

end Eac3.Sheet

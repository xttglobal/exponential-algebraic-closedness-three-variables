/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetBalls
import EAC21.Jacobian

/-!
# Differential of the limiting sheet

Express the derivative of an implicitly defined branch of a polynomial
in the original coordinates, including its sign.
-/

open MvPolynomial Filter Topology Metric

namespace Eac3.Sheet

variable {n : ℕ}

lemma eval_gradient (q : MvPolynomial (Fin n) ℂ) (a v : Fin n → ℂ) :
    fderiv ℂ (fun y => eval y q) a v =
      ∑ i, eval a (pderiv i q) * v i := by
  have he : v = ∑ i, v i • (Pi.single i 1 : Fin n → ℂ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [he]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,EAC21.eval_direction,smul_eq_mul,mul_comm]

set_option maxHeartbeats 650000 in
lemma graph_gradient {a : Fin n → ℂ} {l : (Fin n → ℂ) → ℂ} (hl : AnalyticAt ℂ l a)
    {q : MvPolynomial (Fin (n+1)) ℂ}
    (he : ∀ᶠ x in 𝓝 a, eval (Fin.cons (l x) x) q = 0)
    (hn : eval (Fin.cons (l a) a) (pderiv 0 q) ≠ 0) (v : Fin n → ℂ) :
    fderiv ℂ l a v =
      ∑ i : Fin n, (-(eval (Fin.cons (l a) a) (pderiv i.succ q)) /
        eval (Fin.cons (l a) a) (pderiv 0 q)) * v i := by
  let G := fun x : Fin n → ℂ => (Fin.cons (l x) x : Fin (n+1) → ℂ)
  let D : (Fin n → ℂ) →L[ℂ] (Fin (n+1) → ℂ) :=
    ContinuousLinearMap.pi (Fin.cons (fderiv ℂ l a)
      (fun i : Fin n => (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ)))
  have hG : HasFDerivAt G D a := by
    rw [hasFDerivAt_pi']
    intro i
    cases i using Fin.cases with
    | zero => exact hl.differentiableAt.hasFDerivAt
    | succ j =>
      have hD : (ContinuousLinearMap.proj j.succ).comp D = ContinuousLinearMap.proj j := by
        ext x
        simp [D]
      rw [hD]
      simpa [G] using! (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt (x := a)
  have hq := (EAC21.analyticAt_eval_base q (G a)).differentiableAt.hasFDerivAt
  have h0 : fderiv ℂ (fun y => eval y q) (G a) (D v) = 0 := by
    have hg := (hq.comp a hG).unique ((hasFDerivAt_const (𝕜 := ℂ) (0:ℂ) a).congr_of_eventuallyEq he)
    exact DFunLike.congr_fun hg v
  rw [eval_gradient,Fin.sum_univ_succ] at h0
  simp only [D,ContinuousLinearMap.pi_apply,Fin.cons_zero,Fin.cons_succ,
    ContinuousLinearMap.proj_apply] at h0
  let c := eval (G a) (pderiv 0 q)
  have hc : c ≠ 0 := hn
  apply mul_left_cancel₀ hc
  rw [Finset.mul_sum]
  have hs := eq_neg_of_add_eq_zero_left h0
  rw [show c = _ from rfl,hs,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,mul_div_cancel₀ _ hc,neg_mul]

end Eac3.Sheet

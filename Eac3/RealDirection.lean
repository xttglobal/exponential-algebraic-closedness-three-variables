/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealGradient

/-!
# A purely imaginary direction with real irrational gradient

Avoid every prescribed equation and each possible integral normal
on the real cone. Multiplication by i preserves all homogeneous tests
and the ratios of the partial derivatives.
-/

open MvPolynomial
noncomputable section
namespace Eac3.RealCase
open Leg

set_option maxHeartbeats 700000 in
theorem real_direction {q : AddPoly} (hq : Irreducible q)
    (hh : q.IsHomogeneous q.totalDegree) (hd : 0 < q.degreeOf 0) (hs : ¬ SparseReal q)
    (hn : ∀ m, m ≠ 0 → ¬ Associated q (linForm m))
    (B : ℕ → AddPoly) (hb : ∀ n, ¬q ∣ B n)
    (hhb : ∀ n, (B n).IsHomogeneous (B n).totalDegree) :
    ∃ (a : Fin 2 → ℂ) (w : ℂ) (g : Fin 2 → ℝ), a ≠ 0 ∧ (∀ i, (a i).re = 0) ∧
      w.re = 0 ∧ eval (Fin.cons w a) q = 0 ∧ (∀ n, eval (Fin.cons w a) (B n) ≠ 0) ∧
      eval (Fin.cons w a) (pderiv 0 q) ≠ 0 ∧
      (∀ i, (g i : ℂ) = -(eval (Fin.cons w a) (pderiv i.succ q)) /
        eval (Fin.cons w a) (pderiv 0 q)) ∧ ∃ i, Irrational (g i) := by
  let J := {m : Fin 3 → ℤ // m ≠ 0}
  choose D hD hnormal using fun m : J => normal_test hq hh m.2 (hn m m.2)
  let X₁ : AddPoly := rename Fin.succ (X (0 : Fin 2))
  have hx₁ : ¬ q ∣ X₁ := Sheet.not_dvd_tail hd (X_ne_zero _)
  let T : ℕ ⊕ J → AddPoly := Sum.elim (fun n => B n * (pderiv 0 q * X₁)) D
  have ht : ∀ i, ¬ q ∣ T i := by
    rintro (n|m)
    · exact Sheet.bad_product hq (hb n)
        (Sheet.bad_product hq (Sheet.not_dvd_pderiv hd) hx₁)
    · exact hD m
  obtain ⟨x,hx,hxq,hxt⟩ := real_avoid_countable hq hd hs T ht
  have hu (n) : eval x (B n) ≠ 0 ∧ eval x (pderiv 0 q) ≠ 0 ∧ x 1 ≠ 0 := by
    have h := hxt (.inl n)
    simp only [T,Sum.elim_inl,X₁,map_mul,rename_X,eval_X,mul_ne_zero_iff] at h
    exact h
  have h0 := (hu 0).2.1
  obtain ⟨g,hg⟩ := gradient_real hs hx hxq h0
  have hirr := irrational_gradient hg h0 (fun m hm => hnormal ⟨m,hm⟩ x (hxt (.inr ⟨m,hm⟩)))
  let y := Complex.I • x
  have hi (i) : (y i).re = 0 := by simp [y,hx]
  have hny : Fin.tail y ≠ (0 : Fin 2 → ℂ) := fun h =>
    (mul_ne_zero Complex.I_ne_zero (hu 0).2.2) (congrFun h 0)
  refine ⟨Fin.tail y,y 0,g,hny,fun i => hi i.succ,hi 0,?_⟩
  rw [Fin.cons_self_tail]
  unfold y
  rw [hh.eval_smul,hxq,mul_zero]
  refine ⟨rfl,fun n => ?_,?_,fun i => ?_,hirr⟩
  · rw [(hhb n).eval_smul]
    exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (hu n).1
  · rw [(hh.pderiv (i := 0)).eval_smul]
    exact mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) h0
  · rw [(hh.pderiv (i := i.succ)).eval_smul,(hh.pderiv (i := 0)).eval_smul,
      ← mul_neg,mul_div_mul_left _ _ (pow_ne_zero _ Complex.I_ne_zero)]
    exact hg i

end Eac3.RealCase

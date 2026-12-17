/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealAvoid
import Eac3.LegNormal

/-!
# A real gradient with an irrational entry

At a real simple point, conjugating the polynomial multiplies all
partial derivatives there by the same scalar. Hence their ratios are
real. Each fixed integral normal is excluded by one lower-degree
polynomial, using Euler's homogeneous identity.
-/

open MvPolynomial
open scoped ComplexConjugate
noncomputable section
namespace Eac3.RealCase
open Leg

variable {q : AddPoly} {x : Fin 3 → ℂ}

lemma normal_test (hq : Irreducible q) (hh : q.IsHomogeneous q.totalDegree)
    {m : Fin 3 → ℤ} (hm : m ≠ 0) (hn : ¬ Associated q (linForm m)) :
    ∃ D : AddPoly, ¬q ∣ D ∧ ∀ x : Fin 3 → ℂ, eval x D ≠ 0 →
      ∀ c : ℂ, ¬∀ i, eval x (pderiv i q) = c * m i := by
  obtain ⟨i,j,hij⟩ := cross_nonzero hq hh hm hn
  let D := m j • pderiv i q - m i • pderiv j q
  let S := homogeneousSubmodule (Fin 3) ℂ (q.totalDegree-1)
  have hd : D.IsHomogeneous (q.totalDegree-1) := S.sub_mem
    (S.toAddSubgroup.zsmul_mem (show pderiv i q ∈ S from hh.pderiv) _)
    (S.toAddSubgroup.zsmul_mem (show pderiv j q ∈ S from hh.pderiv) _)
  refine ⟨D,?_,fun x hx c h => ?_⟩
  · rintro ⟨A,ha⟩
    have hn' : q * A ≠ 0 := ha ▸ (show D ≠ 0 from hij)
    have he := hd.totalDegree hij
    rw [ha,totalDegree_mul_of_isDomain hq.ne_zero (right_ne_zero_of_mul hn')] at he
    have := Surface.degree_pos hq
    omega
  · apply hx
    rw [show D = _ from rfl,map_sub,map_zsmul,map_zsmul,h,h,zsmul_eq_mul,zsmul_eq_mul]
    ring

lemma gradient_real (hs : ¬ SparseReal q) (hx : ∀ i, (x i).im = 0)
    (h : eval x q = 0) (h0 : eval x (pderiv 0 q) ≠ 0) :
    ∃ g : Fin 2 → ℝ, ∀ i, (g i : ℂ) = -eval x (pderiv i.succ q) / eval x (pderiv 0 q) := by
  obtain ⟨r,hr⟩ := conjugate_dvd hs
  have he : (starRingEnd ℂ) ∘ x = x := funext fun i => Complex.conj_eq_iff_im.mpr (hx i)
  have hgrad (i) : conj (eval x (pderiv i q)) = eval x (pderiv i q) * eval x r := by
    rw [MvPolynomial.map_eval,he,← pderiv_map,hr,pderiv_mul,map_add,map_mul,map_mul,h,
      zero_mul,add_zero]
  refine ⟨fun i => (-eval x (pderiv i.succ q) / eval x (pderiv 0 q)).re,fun i => ?_⟩
  apply Complex.conj_eq_iff_re.mp
  rw [map_div₀,map_neg]
  apply (div_eq_div_iff (by simpa using h0) h0).mpr
  rw [hgrad,hgrad]
  ring

lemma irrational_gradient {g : Fin 2 → ℝ}
    (hg : ∀ i, (g i : ℂ) = -eval x (pderiv i.succ q) / eval x (pderiv 0 q))
    (h0 : eval x (pderiv 0 q) ≠ 0)
    (hn : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬∀ i, eval x (pderiv i q) = c * m i) :
    ∃ i, Irrational (g i) := by
  by_contra! h
  choose r hr using fun i => exists_rat_of_not_irrational (h i)
  let v : Fin 3 → ℚ := Fin.cons 1 (-r)
  have hv : v ≠ 0 := fun he => one_ne_zero (show (1:ℚ) = 0 from congrFun he 0)
  obtain ⟨m,c,hm,_,hc⟩ := primitive_rat hv
  have he (i) : eval x (pderiv i q) = eval x (pderiv 0 q) * (v i : ℂ) := by
    cases i using Fin.cases with
    | zero => simp [v]
    | succ i =>
      have hv' := hg i
      rw [hr,Complex.ofReal_ratCast,eq_div_iff h0] at hv'
      simp only [v,Fin.cons_succ,Pi.neg_apply,Rat.cast_neg]
      linear_combination hv'
  apply hn m (primitive_ne_zero hm) (eval x (pderiv 0 q) * c)
  intro i
  rw [he i,hc,Rat.cast_mul,Rat.cast_intCast,mul_assoc]

end Eac3.RealCase

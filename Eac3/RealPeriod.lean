/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealShift

/-!
# Bounded period corrections for an irrational slope

Use density of two real periods and a finite cover of the principal
argument interval. Only a bounded correction in the two free coordinates
is needed. The first coordinate can be adjusted by an arbitrary period.
-/

open Set Metric

noncomputable section
namespace Eac3.RealCase

def period (n : ℤ) : ℂ := n * (2 * Real.pi * Complex.I)

lemma period_re (n : ℤ) : (period n).re = 0 := by simp [period]
lemma period_im (n : ℤ) : (period n).im = n * (2*Real.pi) := by simp [period]
lemma period_exp (n : ℤ) : Complex.exp (period n) = 1 :=
  Complex.exp_int_mul_two_pi_mul_I _

lemma uniform_period {g η : ℝ} (hg : Irrational g) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, |x| ≤ Real.pi →
      ∃ n m : ℤ, ‖period n‖ ≤ K ∧ |x - (g * (period n).im + (period m).im)| < η := by
  let a := 2 * Real.pi
  have ha : a ≠ 0 := by unfold a; positivity
  have hd : Dense (AddSubgroup.closure {g*a,a} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by rwa [mul_div_cancel_right₀ _ ha])
  let U := fun p : ℤ × ℤ => ball (g * (period p.1).im + (period p.2).im) η
  have hcov : Icc (-Real.pi) Real.pi ⊆ ⋃ p, U p := by
    intro x _
    obtain ⟨y,hy,hy'⟩ := Metric.dense_iff.mp hd x η hη
    have hsub : y ∈ AddSubgroup.zmultiples (g*a) ⊔ AddSubgroup.zmultiples a := by
      rw [AddSubgroup.zmultiples_eq_closure, AddSubgroup.zmultiples_eq_closure,
        ← AddSubgroup.closure_union,Set.singleton_union]
      exact hy'
    obtain ⟨_,hn,_,hm,rfl⟩ := AddSubgroup.mem_sup.mp hsub
    obtain ⟨n,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hn
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
    apply mem_iUnion.mpr
    refine ⟨(n,m),?_⟩
    unfold U
    rw [mem_ball,dist_comm]
    simpa only [period_im,zsmul_eq_mul,a,mul_left_comm (n:ℝ) g] using mem_ball.mp hy
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_ball) hcov
  obtain ⟨K,hK⟩ := (s.finite_toSet.image (fun p => ‖period p.1‖)).bddAbove
  refine ⟨max K 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun x hx => ?_⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (abs_le.mp hx))
  obtain ⟨hp',hx'⟩ := mem_iUnion.mp hp
  exact ⟨p.1,p.2,(hK (Set.mem_image_of_mem _ hp')).trans (le_max_left _ _),
    by simpa only [U,mem_ball,Real.dist_eq] using hx'⟩

lemma cancel_imaginary {g η : ℝ} (hg : Irrational g) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℂ, x.re = 0 →
      ∃ (n : ℤ) (p : ℂ), ‖period n‖ ≤ K ∧ Complex.exp p = 1 ∧ p.re = 0 ∧
        ‖x - g * period n - p‖ < η := by
  obtain ⟨K,hK,h⟩ := uniform_period hg hη
  refine ⟨K,hK,fun x hx => ?_⟩
  let t := Complex.log (Complex.exp x)
  have ht : t.re = 0 := by simp [t,Complex.log_re,Complex.norm_exp,hx]
  obtain ⟨n,m,hn,hm⟩ := h t.im (by
    rw [show t = _ from rfl,Complex.log_im]
    exact Complex.abs_arg_le_pi _)
  refine ⟨n,x - t + period m,hn,?_,?_,?_⟩
  · rw [Complex.exp_add,period_exp,mul_one,Complex.exp_sub,
      show Complex.exp t = Complex.exp x from Complex.exp_log (Complex.exp_ne_zero _),
      div_self (Complex.exp_ne_zero _)]
  · simp [hx,ht,period_re]
  · apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) _
    simp only [Complex.sub_re,Complex.add_re,Complex.re_ofReal_mul,hx,ht,period_re,
      mul_zero,sub_zero,add_zero,abs_zero,zero_add,Complex.sub_im,Complex.add_im,Complex.im_ofReal_mul]
    convert hm using 2
    ring

end Eac3.RealCase

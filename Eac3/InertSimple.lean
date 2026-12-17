/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegSpecialization

/-!
# Simple specializations of a least-degree relation

Work over a domain of characteristic zero. The derivative does not
vanish at the generic root, by minimality. Preserve this fact together
with a prescribed nonvanishing condition at every specialized root.
-/

open Polynomial
namespace Eac3.Inert

lemma simple_all_roots {A K : Type} [CommRing A] [IsDomain A] [CharZero A] [Field K]
    {f : A →+* K} {x : K} (hf : Function.Injective f)
    (ha : ∀ y : K, ∃ p : A[X], p ≠ 0 ∧ p.eval₂ f y = 0)
    (D : A[X]) (hD : D.eval₂ f x ≠ 0) :
    ∃ (p : A[X]) (d : A), d ≠ 0 ∧ 0 < p.natDegree ∧ p.eval₂ f x = 0 ∧
      ∀ g : A →+* ℂ, g d ≠ 0 → (p.map g).natDegree = p.natDegree ∧ (p.map g).Separable ∧
      ∀ u : ℂ, p.eval₂ g u = 0 → D.eval₂ g u ≠ 0 ∧
      ∀ q : A[X], q.eval₂ f x = 0 → q.eval₂ g u = 0 := by
  obtain ⟨p,hp,hpd,he,hmin⟩ := Leg.least_relation hf (ha x)
  have hder : p.derivative.eval₂ f x ≠ 0 := fun h =>
    (natDegree_derivative_lt hpd.ne').not_ge (hmin _ (derivative_ne_zero.mpr hpd.ne') h)
  let R := D * p.derivative
  have hR : R.eval₂ f x ≠ 0 := by rw [show R = _ from rfl,eval₂_mul]; exact mul_ne_zero hD hder
  let _ : Algebra A K := f.toAlgebra
  have hy : IsAlgebraic A (R.eval₂ f x) := ha _
  obtain ⟨Q,hQ,hQ'⟩ := hy.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_iff_ne_zero.mpr hR)
  have hrel : (Q.comp R).eval₂ f x = 0 := by rw [eval₂_comp]; exact hQ'
  refine ⟨p,p.leadingCoeff * Q.coeff 0,mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hQ,hpd,he,?_⟩
  intro g hg
  rw [map_mul,mul_ne_zero_iff] at hg
  have hgood (u : ℂ) (hu : p.eval₂ g u = 0) :
      D.eval₂ g u ≠ 0 ∧ p.derivative.eval₂ g u ≠ 0 := by
    rw [← mul_ne_zero_iff,← eval₂_mul]
    intro hz
    have h := Leg.specialize_all hp he hmin g hg.1 hu _ hrel
    rw [eval₂_comp,show R.eval₂ g u = 0 from hz,eval₂_at_zero] at h
    exact hg.2 h
  refine ⟨natDegree_map_of_leadingCoeff_ne_zero g hg.1,?_,
    fun u hu => ⟨(hgood u hu).1,Leg.specialize_all hp he hmin g hg.1 hu⟩⟩
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed (K := ℂ) (k := ℂ)]
  intro u
  rw [coe_aeval_eq_eval,derivative_map,eval_map,eval_map]
  exact or_iff_not_imp_left.mpr fun hu => (hgood u (not_not.mp hu)).2

end Eac3.Inert

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# Polynomial relations that stay separable after specialization

For a nonzero element algebraic over a domain, take its minimal polynomial
over the fraction field and clear denominators. The resultant with the
derivative, the leading coefficient and the constant coefficient give a
single nonvanishing condition on specialization.
-/

open Polynomial
open scoped nonZeroDivisors

namespace Eac3.Separate

variable {A : Type} [CommRing A] [IsDomain A]
variable {K L : Type} [Field K] [Field L]

omit [IsDomain A] in
lemma map_deriv_resultant [CharZero K] (p : A[X]) (f : A →+* K)
    (h : (p.map f).natDegree = p.natDegree) :
    f (p.resultant p.derivative p.natDegree (p.natDegree - 1)) =
      (p.map f).resultant (p.map f).derivative := by
  rw [natDegree_derivative, h, derivative_map, resultant_map_map]

lemma good_specialization [Algebra A K] [IsFractionRing A K] [CharZero K]
    (p : A[X]) (hc : p.coeff 0 ≠ 0) (hs : (p.map (algebraMap A K)).Separable) :
    ∃ d : A, d ≠ 0 ∧ ∀ f : A →+* ℂ, f d ≠ 0 →
      (p.map f).natDegree = p.natDegree ∧ p.map f ≠ 0 ∧
      (p.map f).Separable ∧ (p.map f).coeff 0 ≠ 0 := by
  let D := p.resultant p.derivative p.natDegree (p.natDegree - 1)
  have hD : D ≠ 0 := by
    have e := map_deriv_resultant p (algebraMap A K)
      (natDegree_map_eq_of_injective (IsFractionRing.injective A K) p)
    intro h
    have h' : algebraMap A K D = 0 := by rw [h, map_zero]
    exact resultant_ne_zero _ _ hs (e.symm.trans h')
  have hp : p ≠ 0 := fun he => hc (by simp [he])
  refine ⟨p.leadingCoeff * p.coeff 0 * D,
    mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hc) hD, ?_⟩
  intro f hf
  rw [_root_.map_mul, _root_.map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hf
  have he := natDegree_map_of_leadingCoeff_ne_zero f hf.1.1
  have h0 : (p.map f).coeff 0 ≠ 0 := by rw [coeff_map]; exact hf.1.2
  have hn : p.map f ≠ 0 := fun e => h0 (by rw [e, coeff_zero])
  refine ⟨he, hn, ?_, h0⟩
  rw [separable_def]
  by_contra h
  exact hf.2 ((map_deriv_resultant p f he).trans (resultant_eq_zero_iff.mpr ⟨Or.inl hn, h⟩))

lemma separable_relation [CharZero A] [Algebra A L]
    (hf : Function.Injective (algebraMap A L)) {x : L} (hx : x ≠ 0) (ha : IsAlgebraic A x) :
    ∃ (p : A[X]) (d : A), d ≠ 0 ∧ 0 < p.natDegree ∧ aeval x p = 0 ∧
      ∀ f : A →+* ℂ, f d ≠ 0 → (p.map f).natDegree = p.natDegree ∧ p.map f ≠ 0 ∧
        (p.map f).Separable ∧ (p.map f).coeff 0 ≠ 0 := by
  let K := FractionRing A
  let _ : Algebra K L := (IsFractionRing.lift hf : K →+* L).toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap (K := K) hf a).symm
  have hi : IsIntegral K x := (ha.extendScalars (IsFractionRing.injective A K)).isIntegral
  let p := IsLocalization.integerNormalization A⁰ (minpoly K x)
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec A⁰ (minpoly K x)
  rw [← IsScalarTower.algebraMap_smul K b, smul_eq_C_mul] at h
  have hb' : algebraMap A K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hs : (p.map (algebraMap A K)).Separable := by
    rw [show p.map (algebraMap A K) = _ from h]
    exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb'))
      (minpoly.irreducible hi).separable
  have hc : p.coeff 0 ≠ 0 := mt (IsFractionRing.coeff_integerNormalization_eq_zero_iff _ _).mp
    (minpoly.coeff_zero_ne_zero hi hx)
  obtain ⟨d,hd,hgood⟩ := good_specialization p hc hs
  refine ⟨p,d,hd,?_,IsLocalization.integerNormalization_aeval_eq_zero A⁰ _ (minpoly.aeval K x),hgood⟩
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective A K) p,
    show p.map (algebraMap A K) = _ from h, natDegree_C_mul hb']
  exact minpoly.natDegree_pos hi

end Eac3.Separate

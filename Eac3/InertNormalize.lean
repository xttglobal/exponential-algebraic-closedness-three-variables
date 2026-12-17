/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertCancel

/-!
# Descending a relation to the x-line

When no coefficient ratio grows exponentially, each is the ratio
of the leading t-coefficients of its numerator and denominator.
Taking these leading coefficients separately gives a nonzero equation
with polynomial coefficients in x alone.
-/

open Polynomial
noncomputable section
namespace Eac3.Inert

variable {P : Polynomial XTPoly}

def topCoeffs (P : Polynomial XTPoly) : TPoly :=
  ∑ j ∈ P.support, monomial j (expandT (P.coeff j)).leadingCoeff

lemma coeff_topCoeffs (P : Polynomial XTPoly) (j : ℕ) :
    (topCoeffs P).coeff j = (expandT (P.coeff j)).leadingCoeff := by
  classical
  unfold topCoeffs
  rw [finsetSum_coeff]
  by_cases h : j ∈ P.support
  · rw [Finset.sum_eq_single_of_mem j h]
    · rw [coeff_monomial,Finsupp.single_eq_same]
    · intro i _ hi
      rw [coeff_monomial,Finsupp.single_eq_of_ne hi.symm]
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [coeff_monomial,Finsupp.single_eq_of_ne (show j ≠ i from fun e => h (e.symm ▸ hi))])]
  rw [notMem_support_iff.mp h,map_zero,leadingCoeff_zero]

lemma topCoeffs_ne (hp : P ≠ 0) : topCoeffs P ≠ 0 := by
  intro h
  have hu := coeff_topCoeffs P P.natDegree
  rw [h,coeff_zero,coeff_natDegree] at hu
  exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff expandT expandT.injective).mpr
    (leadingCoeff_ne_zero.mpr hp)) hu.symm

lemma descend_identity (hp : P ≠ 0) (h : ∀ j < P.natDegree,
    ¬Fast (expandT (P.coeff j)) (expandT P.leadingCoeff)) :
    C (xEmbed (expandT P.leadingCoeff).leadingCoeff) * P =
      C P.leadingCoeff * ((topCoeffs P).map xEmbed.toRingHom) := by
  ext j : 2
  rw [coeff_C_mul,coeff_C_mul,coeff_map,coeff_topCoeffs]
  change _ = P.leadingCoeff * xEmbed _
  apply expandT.injective
  rw [map_mul,map_mul,expandT_xEmbed,expandT_xEmbed,mul_comm (expandT P.leadingCoeff)]
  rcases lt_trichotomy j P.natDegree with hlt|he|hgt
  · exact ratio_independent ((map_ne_zero_iff expandT expandT.injective).mpr
      (leadingCoeff_ne_zero.mpr hp)) (h j hlt)
  · rw [he,coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt hgt,map_zero,leadingCoeff_zero,C_0,mul_zero,zero_mul]

lemma descend_relation {K : Type} [Field K] {f : XTPoly →+* K} (hf : Function.Injective f)
    {x : K} (hp : P ≠ 0) (hrel : P.eval₂ f x = 0) (h : ∀ j < P.natDegree,
    ¬Fast (expandT (P.coeff j)) (expandT P.leadingCoeff)) :
    (topCoeffs P).eval₂ (f.comp xEmbed.toRingHom) x = 0 := by
  have hh := congrArg (fun Q : Polynomial XTPoly => Q.eval₂ f x) (descend_identity hp h)
  simp only [eval₂_mul,hrel,mul_zero,eval₂_C,eval₂_map] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left
    ((map_ne_zero_iff f hf).mpr (leadingCoeff_ne_zero.mpr hp))

end Eac3.Inert

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# Monomials supported on an integral line

Choose a primitive direction by Bézout and an endpoint of a finite set.
After removing the endpoint monomial, the remaining monomials are distinct
nonnegative powers of the character along the primitive direction.
-/

open MvPolynomial

namespace Eac3.Inert

lemma primitive_direction (a b : ℤ) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ x y : ℤ, x*b = y*a →
      x = u * (a.gcdA b * x + a.gcdB b * y) ∧ y = v * (a.gcdA b * x + a.gcdB b * y) := by
  have hg : (a.gcd b : ℤ) ≠ 0 := by
    rw [ne_eq, Nat.cast_eq_zero, Int.gcd_eq_zero_iff]
    tauto
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left a b
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right a b
  refine ⟨u,v,?_,?_⟩
  · by_contra! hz
    rw [hz.1,mul_zero] at hu
    rw [hz.2,mul_zero] at hv
    tauto
  intro x y h
  have he := Int.gcd_eq_gcd_ab a b
  constructor
  · apply mul_left_cancel₀ hg
    rw [← mul_assoc,← hu]
    linear_combination x * he + a.gcdB b * h
  · apply mul_left_cancel₀ hg
    rw [← mul_assoc,← hv]
    linear_combination y * he - a.gcdA b * h

abbrev Exponent := Fin 2 →₀ ℕ

lemma parametrize_line (s : Finset Exponent) (hs : s.Nonempty) (a b : ℤ) (hne : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ i j : s, ((i.val 0 : ℤ) - j.val 0) * b = ((i.val 1 : ℤ) - j.val 1) * a) :
    ∃ (u v : ℤ) (j : s) (k : s → ℕ), (u ≠ 0 ∨ v ≠ 0) ∧ Function.Injective k ∧
      ∀ i : s, (i.val 0 : ℤ) = j.val 0 + u * k i ∧ (i.val 1 : ℤ) = j.val 1 + v * k i := by
  obtain ⟨u,v,hv,hd⟩ := primitive_direction a b hne
  let l : Exponent → ℤ := fun i => a.gcdA b * i 0 + a.gcdB b * i 1
  obtain ⟨j,hj,hmin⟩ := s.exists_min_image l hs
  let k : s → ℕ := fun i => (l i - l j).toNat
  have he (i : s) : (i.val 0 : ℤ) = j 0 + u * k i ∧ (i.val 1 : ℤ) = j 1 + v * k i := by
    obtain ⟨h0,h1⟩ := hd _ _ (h i ⟨j,hj⟩)
    have hk : (k i : ℤ) = l i - l j := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin i i.property))
    rw [hk]
    unfold l
    constructor
    · linear_combination h0
    · linear_combination h1
  refine ⟨u,v,⟨j,hj⟩,k,hv,?_,he⟩
  intro i i' hki
  apply Subtype.ext
  ext r
  obtain ⟨h0,h1⟩ := he i
  rw [hki] at h0 h1
  fin_cases r
  · exact_mod_cast h0.trans (he i').1.symm
  · exact_mod_cast h1.trans (he i').2.symm

lemma powers_nonzero {K L ι : Type} [Field K] [Field L] [Algebra K L] [Fintype ι] [Nonempty ι]
    {x : L} (ht : Transcendental K x) (k : ι → ℕ) (hi : Function.Injective k)
    (a : ι → K) (ha : ∀ i, a i ≠ 0) :
    (∑ i, algebraMap K L (a i) * x ^ k i) ≠ 0 := by
  classical
  intro he
  let p := ∑ i, Polynomial.monomial (k i) (a i)
  have hp : Polynomial.aeval x p = 0 := by
    simp only [p,map_sum,Polynomial.aeval_monomial]
    exact he
  have hz := transcendental_iff.mp ht p hp
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply ha i
  have hh := congrArg (fun q : Polynomial K => q.coeff (k i)) hz
  simp only [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply,hi.eq_iff,Polynomial.coeff_zero] at hh
  simpa using hh

lemma monomial_line {K L : Type} [Field K] [Field L] [Algebra K L]
    (s : Finset Exponent) (hs : s.Nonempty) (c : s → K) (hc : ∀ m, c m ≠ 0)
    {v w : L} (hv : v ≠ 0) (hw : w ≠ 0)
    (ht : ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → Transcendental K (v^a * w^b))
    (he : (∑ i : s, algebraMap K L (c i) * (v ^ i.val 0 * w ^ i.val 1)) = 0)
    (a b : ℤ) (hne : a ≠ 0 ∨ b ≠ 0) :
    ∃ i j : s, ((i.val 0 : ℤ) - j.val 0) * b ≠ ((i.val 1 : ℤ) - j.val 1) * a := by
  by_contra! h
  obtain ⟨u,r,j,k,hne',hi,hk⟩ := parametrize_line s hs a b hne h
  have : Nonempty s := ⟨j⟩
  apply powers_nonzero (ht u r hne') k hi c hc
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (j.val 0) hv) (pow_ne_zero (j.val 1) hw))
  rw [mul_zero, ← he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h0 : v ^ i.val 0 = v ^ j.val 0 * (v ^ u) ^ k i := by
    rw [← zpow_natCast, (hk i).1,zpow_add₀ hv,zpow_natCast,zpow_mul,zpow_natCast]
  have h1 : w ^ i.val 1 = w ^ j.val 1 * (w ^ r) ^ k i := by
    rw [← zpow_natCast, (hk i).2,zpow_add₀ hw,zpow_natCast,zpow_mul,zpow_natCast]
  rw [h0,h1,mul_pow]
  ring

end Eac3.Inert

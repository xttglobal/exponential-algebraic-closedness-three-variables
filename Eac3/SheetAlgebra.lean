/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeScale
import Eac3.ConeBranches

/-!
# Projection of a hypersurface onto all but one coordinate

A single nonzero polynomial in the remaining coordinates excludes the
degree drop, multiple roots and the image of any prescribed proper closed
subset. This works even if the top form has a repeated factor.
-/

open Polynomial

namespace Eac3.Sheet

variable {n : ℕ}

lemma eval_first (F : MvPolynomial (Fin (n + 1)) ℂ) (x : ℂ) (y : Fin n → ℂ) :
    ((MvPolynomial.finSuccEquiv ℂ n F).map (MvPolynomial.eval y)).eval x =
    MvPolynomial.eval (Fin.cons x y) F := by
  rw [Polynomial.eval_map]
  have h := MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := y) F (MvPolynomial.C x)
  rw [← Polynomial.eval₂_hom, MvPolynomial.eval_C] at h
  rw [h]
  congr 1

lemma avoid_resultant {A : Type} [CommRing A] [IsDomain A] [IsGCDMonoid A] [CharZero A]
    (P Q : A[X]) (hp : Irreducible P) (hd : P.natDegree ≠ 0) (hq : ¬P ∣ Q) :
    ∃ D : A, D ≠ 0 ∧ ∀ f : A →+* ℂ, f D ≠ 0 →
      (P.map f).natDegree = P.natDegree ∧ P.map f ≠ 0 ∧ ∀ x, (P.map f).eval x = 0 →
        (P.map f).derivative.eval x ≠ 0 ∧ (Q.map f).eval x ≠ 0 := by
  let K := FractionRing A
  let g := algebraMap A K
  have hgi : Function.Injective g := IsFractionRing.injective A K
  have hpr := hp.isPrimitive hd
  have hpf : Irreducible (P.map g) :=
    hpr.irreducible_iff_irreducible_map_fraction_map.mp hp
  have hqf : IsCoprime (P.map g) (Q.map g) :=
    hpf.coprime_iff_not_dvd.mpr fun h => hq (hpr.dvd_of_fraction_map_dvd_fraction_map h)
  let R := P.derivative * Q
  have hR : IsCoprime (P.map g) (R.map g) := by
    rw [show R = _ from rfl, Polynomial.map_mul, ← derivative_map]
    exact IsCoprime.mul_right hpf.separable hqf
  have hres : P.resultant R ≠ 0 := by
    have hn := resultant_ne_zero _ _ hR
    rw [natDegree_map_eq_of_injective hgi, natDegree_map_eq_of_injective hgi,
      resultant_map_map] at hn
    exact fun h => hn (by rw [h, map_zero])
  obtain ⟨p,q,_,_,hbez⟩ := exists_mul_add_mul_eq_C_resultant P R le_rfl le_rfl (Or.inl hd)
  refine ⟨P.leadingCoeff * P.resultant R, mul_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero) hres,
    fun f hf => ?_⟩
  rw [_root_.map_mul, mul_ne_zero_iff] at hf
  have he := natDegree_map_of_leadingCoeff_ne_zero f hf.1
  refine ⟨he, fun h => hd (by rw [← he,h,natDegree_zero]),fun x hx => ?_⟩
  have hb := congrArg (fun r : A[X] => (r.map f).eval x) hbez
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_C, eval_add, eval_mul, hx, zero_mul, zero_add, eval_mul, eval_C] at hb
  have hr : (R.map f).eval x ≠ 0 := fun h => hf.2 (by rw [← hb,h,zero_mul])
  rw [show R = _ from rfl, Polynomial.map_mul, ← derivative_map, eval_mul, mul_ne_zero_iff] at hr
  exact hr

open MvPolynomial in
lemma first_degree_pos {F : MvPolynomial (Fin (n + 1)) ℂ} (hF : F ≠ 0)
    (ht : MvPolynomial.X 0 ∣ topForm F) :
    0 < (MvPolynomial.finSuccEquiv ℂ n F).natDegree := by
  rw [natDegree_finSuccEquiv]
  have h : degreeOf 0 (topForm F) ≤ degreeOf 0 F := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup, topForm, support_homogeneousComponent]
    exact Finset.sup_mono (Finset.filter_subset _ _)
  apply lt_of_lt_of_le _ h
  obtain ⟨Q,hQ⟩ := ht
  have hn : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ topForm_ne_zero hF)
  rw [hQ, mul_comm, (degreeOf_mul_X_eq_degreeOf_add_one_iff _ _).mpr hn]
  exact Nat.succ_pos _

end Eac3.Sheet

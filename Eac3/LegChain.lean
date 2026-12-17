/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegNormal

/-!
# Directional derivatives under rational linear changes
-/

namespace Eac3.Leg

open MvPolynomial

variable {φ : AddPoly →ₐ[ℂ] AddPoly} {r : Fin 3 → ℚ}

lemma alg_C (φ : AddPoly →ₐ[ℂ] AddPoly) (a : ℂ) : φ (C a) = C a := φ.commutes a

lemma linear_derivative (h : ∀ i, pderiv 0 (φ (X i)) = C (r i : ℂ)) (m : Fin 3 → ℤ) :
    pderiv 0 (φ (linForm m)) = C ((∑ i, (m i : ℚ) * r i : ℚ) : ℂ) := by
  simp only [linForm,map_sum,map_mul,alg_C,pderiv_mul,pderiv_C,zero_mul,zero_add,h]
  push_cast
  simp only [map_sum,map_mul]

lemma derivative_chain (h : ∀ i, pderiv 0 (φ (X i)) = C (r i : ℂ)) (q : AddPoly) :
    pderiv 0 (φ q) = φ (∑ i, C (r i : ℂ) * pderiv i q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [alg_C,pderiv_C,mul_zero,Finset.sum_const_zero,map_zero]
  | add f g hf hg =>
    simp only [map_add,hf,hg,mul_add,Finset.sum_add_distrib]
  | mul_X f j hf =>
    rw [map_mul,pderiv_mul,h,hf]
    have he (i) : C (r i : ℂ) * pderiv i (f * X j) =
        C (r i : ℂ) * pderiv i f * X j + f * (C (r i : ℂ) * pderiv i (X j)) := by
      rw [pderiv_mul]
      ring
    simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum]
    have hx : ∑ i, C (r i : ℂ) * pderiv i (X j : AddPoly) = C (r j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self,mul_one]
      · intro i _ hij
        rw [pderiv_X_of_ne hij.symm,mul_zero]
      · simp
    rw [hx,map_add,map_mul,map_mul,alg_C]

theorem degree_of_transverse (h : ∀ i, pderiv 0 (φ (X i)) = C (r i : ℂ))
    (hinj : Function.Injective φ) {p : Fin 3 → ℤ} (hp : φ (linForm p) = X 0)
    {q : AddPoly} {d : ℚ} (hd : d ≠ 0) {f : AddPoly →ₗ[ℚ] ℚ}
    (hf : ∀ i, f (pderiv i q) = d * p i) : 0 < (φ q).degreeOf 0 := by
  have hr : ∑ i, (p i : ℚ) * r i = 1 := by
    have hh := linear_derivative h p
    rw [hp,pderiv_X_self,← map_one (C : ℂ →+* AddPoly)] at hh
    have he := C_injective _ _ hh.symm
    exact_mod_cast he
  rw [Nat.pos_iff_ne_zero,← mem_vars_iff_degreeOf_ne_zero]
  by_contra hzero
  have he := pderiv_eq_zero_of_notMem_vars hzero
  rw [derivative_chain h,← map_zero φ] at he
  have he' := congrArg f (hinj he)
  simp only [map_zero,map_sum,C_mul',Rat.cast_smul_eq_qsmul,map_smul,hf,smul_eq_mul] at he'
  apply hd
  calc
    d = d * (∑ i, (p i : ℚ) * r i) := by rw [hr,mul_one]
    _ = ∑ i, r i * (d * p i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := he'

end Eac3.Leg

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepProjection

/-!
# An exponential first pair avoiding every partial cancellation

The coefficient of any chosen term witnesses that its partial polynomial
is nonzero on the projected cylinder. Multiplication combines all tests.
-/

open MvPolynomial

noncomputable section

namespace Eac3.Inert

def phasePoly (i : Exponent) : Test :=
  C (i 0 : ℂ) * X (.inl 1) + C (i 1 : ℂ) * X (.inl 2)

lemma exp_phasePoly (b : BasePoint) (i : Exponent) :
    Complex.exp (eval b (phasePoly i)) =
      Complex.exp (addCoords b 1) ^ i 0 * Complex.exp (addCoords b 2) ^ i 1 := by
  simp [phasePoly,addCoords,Complex.exp_add,Complex.exp_nat_mul]

variable {s : Finset Exponent} {B : Set BasePoint}

def partialPoly (a : s → Test) (u : Finset s) : MvPolynomial (Fin 2) Test :=
  ∑ i ∈ u, monomial i.val (a i)

lemma partial_coeff (a : s → Test) (u : Finset s) {i : s} (hi : i ∈ u) :
    (partialPoly a u).coeff i.val = a i := by
  simp [partialPoly,coeff_monomial,hi]

lemma partial_eval (a : s → Test) (u : Finset s) (b : BasePoint) :
    eval₂Hom (eval b) (fun i : Fin 2 => Complex.exp (addCoords b i.succ)) (partialPoly a u) =
      ∑ i ∈ u, eval b (a i) * Complex.exp (eval b (phasePoly i.val)) := by
  rw [partialPoly,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂Hom_monomial,exp_phasePoly,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  rfl

set_option maxHeartbeats 650000 in
theorem avoid_subsums (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c)
    {a : s → Test} (hn : ∀ i, a i ∉ vanishingIdeal ℂ B) {D : Test} (hD : D ∉ vanishingIdeal ℂ B) :
    ∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), firstChar b = Complex.exp (addCoords b 0) ∧
      eval b D ≠ 0 ∧ ∀ u : Finset s, u.Nonempty →
        ∑ i ∈ u, eval b (a i) * Complex.exp (eval b (phasePoly i.val)) ≠ 0 := by
  classical
  let T := Finset.univ.filter (fun u : Finset s => u.Nonempty)
  let Q : MvPolynomial (Fin 2) Test := C D * ∏ u ∈ T, partialPoly a u
  let g := Ideal.Quotient.mk (vanishingIdeal ℂ B)
  have hQ : MvPolynomial.map g Q ≠ 0 := by
    unfold Q
    rw [map_mul,map_C,map_prod]
    refine mul_ne_zero (C_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hD))
      (Finset.prod_ne_zero_iff.mpr fun u hu => ?_)
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp hu).2
    intro h
    apply hn i
    rw [← Ideal.Quotient.eq_zero_iff_mem,← partial_coeff a u hi]
    change g _ = 0
    rw [← coeff_map,h]
    simp
  have hQ' : ∃ i, Q.coeff i ∉ vanishingIdeal ℂ B := by
    by_contra! h
    exact hQ (MvPolynomial.ext _ _ fun i => by simp [coeff_map,g,Ideal.Quotient.eq_zero_iff_mem,h])
  obtain ⟨b,hb,hb',he⟩ := projection_exp_test hp hd ha ht Q hQ'
  unfold Q at he
  rw [map_mul,eval₂Hom_C,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at he
  exact ⟨b,hb,hb',he.1,fun u hu => (partial_eval a u b) ▸ he.2 u (by simp [T,hu])⟩

end Eac3.Inert

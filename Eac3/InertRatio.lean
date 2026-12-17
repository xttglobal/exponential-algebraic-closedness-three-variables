/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertConnected
import Eac3.DepProjection

/-!
# Ratios of distinct exponential terms have infinite image

Apply exponential density with two unrestricted torus coordinates.
Each forbidden ratio contributes a binomial to the polynomial test.
The two monomials are distinct, so this test is nonzero modulo the
ideal of the base, even when several ratios are excluded at once.
-/

open MvPolynomial Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 700000

def phase (i : Exponent) : Test :=
  C (i 0 : ℂ) * X (.inl 1) + C (i 1 : ℂ) * X (.inl 2)

def term (i : Exponent) (a : Test) (b : BasePoint) : ℂ :=
  eval b a * Complex.exp (eval b (phase i))

lemma eval_phase (i : Exponent) (b : BasePoint) :
    eval b (phase i) = (i 0 : ℂ) * addCoords b 1 + (i 1 : ℂ) * addCoords b 2 := by
  simp [phase,addCoords]

lemma exp_phase (i : Exponent) (b : BasePoint) :
    Complex.exp (eval b (phase i)) =
      Complex.exp (addCoords b 1) ^ i 0 * Complex.exp (addCoords b 2) ^ i 1 := by
  rw [eval_phase,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_nat_mul]

lemma eval_term (i : Exponent) (a : Test) (b : BasePoint) :
    eval₂Hom (eval b) (fun j : Fin 2 => Complex.exp (addCoords b j.succ))
        (monomial i a) = term i a b := by
  rw [eval₂Hom_monomial,term,exp_phase,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
  rfl

lemma xt_of_exp {b : BasePoint} (hb : firstChar b = Complex.exp (addCoords b 0)) :
    xt b = expPair (addCoords b 0) := by rw [xt,expPair,hb]

variable {B : Set BasePoint}

lemma rename_xt_nonzero (he : vanishingIdeal ℂ (xt '' B) = ⊥)
    {D : XTPoly} (hD : D ≠ 0) : rename xtIndex D ∉ vanishingIdeal ℂ B := by
  intro h
  apply hD
  rw [← Ideal.mem_bot,← he,mem_vanishingIdeal_iff,Set.forall_mem_image]
  intro b hb
  have h' := mem_vanishingIdeal_iff.mp h b hb
  rwa [aeval_eq_eval,eval_rename,xt_eq,← aeval_eq_eval] at h'

lemma ratio_avoid (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥)
    {D : XTPoly} (hD : D ≠ 0) {i j : Exponent} (hij : i ≠ j)
    {a c : Test} (ha' : a ∉ vanishingIdeal ℂ B) (hc : c ∉ vanishingIdeal ℂ B)
    {T : Set ℂ} (hT : T.Finite) :
    ∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), addCoords b 0 ∈ good D ∧
      xt b = expPair (addCoords b 0) ∧ term i a b / term j c b ∉ T := by
  classical
  let W := fun u : ℂ => monomial i a - monomial j (C u * c)
  let Q : MvPolynomial (Fin 2) Test :=
    C (rename xtIndex D * c) * ∏ u ∈ hT.toFinset, W u
  let f := Ideal.Quotient.mk (vanishingIdeal ℂ B)
  have hQ : ∃ k, Q.coeff k ∉ vanishingIdeal ℂ B := by
    have hW (u : ℂ) : MvPolynomial.map f (W u) ≠ 0 := by
      intro hz
      have hh := congrArg (fun p => p.coeff i) hz
      apply ha'
      simpa [W,map_monomial,coeff_monomial,hij.symm,f,Ideal.Quotient.eq_zero_iff_mem] using hh
    have hne : MvPolynomial.map f Q ≠ 0 := by
      unfold Q
      rw [map_mul,map_prod,map_C]
      apply mul_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun u _ => hW u)
      rw [map_mul]
      exact (map_ne_zero_iff _ (C_injective _ _)).mpr (mul_ne_zero
        (mt Ideal.Quotient.eq_zero_iff_mem.mp (rename_xt_nonzero he hD))
        (mt Ideal.Quotient.eq_zero_iff_mem.mp hc))
    by_contra! h
    apply hne
    ext k
    simpa [coeff_map,f,Ideal.Quotient.eq_zero_iff_mem] using h k
  obtain ⟨b,hb,hx,hbQ⟩ := projection_exp_test hp hd ha ht Q hQ
  have hbxt := xt_of_exp hx
  simp only [Q,map_mul,map_prod,eval₂Hom_C,eval_rename,xt_eq,hbxt,
    ne_eq,mul_eq_zero,not_or] at hbQ
  refine ⟨b,hb,hbQ.1.1,hbxt,fun hu => ?_⟩
  have hc' : term j c b ≠ 0 := mul_ne_zero hbQ.1.2 (Complex.exp_ne_zero _)
  have hW := Finset.prod_ne_zero_iff.mp hbQ.2 _ (hT.mem_toFinset.mpr hu)
  simp only [W,map_sub,eval_term,term,map_mul,eval_C] at hW
  apply hW
  rw [sub_eq_zero,mul_assoc]
  exact (div_mul_cancel₀ _ hc').symm

end Eac3.Inert

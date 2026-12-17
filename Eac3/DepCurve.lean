/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepPoint

/-!
# A finite exponential sum on an integral affine curve

A point at which all partial sums are nonzero and a single nonconstant
phase difference suffice to find zeros off any prescribed proper closed
subset. There is no rational independence condition on all the phases.
-/

open MvPolynomial

namespace Eac3.Inert

variable {σ J : Type} [Fintype J]

omit [Fintype J] in
lemma shift_phase (v : σ → ℂ) (a q : J → MvPolynomial σ ℂ) (j : J) (s : Finset J) :
    ∑ i ∈ s, eval v (a i) * Complex.exp (eval v (q i - q j)) =
      (∑ i ∈ s, eval v (a i) * Complex.exp (eval v (q i))) / Complex.exp (eval v (q j)) := by
  simp only [map_sub,Complex.exp_sub,Finset.sum_div,mul_div_assoc]

set_option maxHeartbeats 850000 in
lemma curve_zero_aux [Finite σ] {I : Ideal (MvPolynomial σ ℂ)} {b : σ → ℂ}
    {R K : Type} [CommRing R] [Algebra ℂ R] [Field K] [Algebra ℂ K] [Algebra.EssFiniteType ℂ K]
    (ht : Algebra.trdeg ℂ K ≤ 1) (π : MvPolynomial σ ℂ →ₐ[ℂ] R)
    (hπ : ∀ Q, π Q = 0 ↔ Q ∈ I)
    (ι : R →ₐ[ℂ] K) (hi : Function.Injective ι) (u : R →ₐ[ℂ] ℂ)
    (he : ∀ Q, u (π Q) = eval b Q)
    {D : MvPolynomial σ ℂ} (hD : D ∉ I) (a q : J → MvPolynomial σ ℂ)
    (i j : J) (hij : ∀ c : ℂ, q i - q j - C c ∉ I)
    (hn : ∀ s : Finset J, s.Nonempty →
      ∑ l ∈ s, eval b (a l) * Complex.exp (eval b (q l)) ≠ 0) :
    ∃ v ∈ zeroLocus ℂ I, eval v D ≠ 0 ∧
      ∑ l, eval v (a l) * Complex.exp (eval v (q l)) = 0 := by
  let r := fun i => q i - q j
  have hnon (c : ℂ) : ι (π (r i)) ≠ algebraMap ℂ K c := by
    intro h
    apply hij c
    apply (hπ _).mp
    change π (r i - C c) = 0
    apply hi
    rw [map_sub,map_sub,map_zero,h,show π (C c) = algebraMap ℂ R c from π.commutes c,
      ι.commutes,sub_self]
  have hun (s : Finset J) (hs : s.Nonempty) :
      ∑ l ∈ s, u (π (a l)) * Complex.exp (u (π (r l))) ≠ 0 := by
    simp only [he,r,shift_phase]
    exact div_ne_zero (hn s hs) (Complex.exp_ne_zero _)
  obtain ⟨P,hP⟩ := curve_germ_zeros ht ι hi u (π ∘ a) (π ∘ r)
    i j hnon (by simp [r]) hun
  let g := ι.comp π
  have hg (Q : MvPolynomial σ ℂ) : g Q = 0 ↔ Q ∈ I := by
    rw [show g Q = ι (π Q) from rfl,map_eq_zero_iff _ hi]
    exact hπ Q
  obtain ⟨v,hv,hvD,hv'⟩ := realize_zero P g (fun Q hQ => (hg Q).mpr hQ)
    (mt (hg D).mp hD) a r hP
  refine ⟨v,hv,hvD,?_⟩
  unfold r at hv'
  rw [shift_phase,div_eq_zero_iff] at hv'
  exact hv'.resolve_right (Complex.exp_ne_zero _)

lemma exists_curve_field (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (hd : ringKrullDim R ≤ 1) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : Algebra.EssFiniteType ℂ K)
      (ι : R →ₐ[ℂ] K), Function.Injective ι ∧ Algebra.trdeg ℂ K ≤ 1 := by
  let K := FractionRing R
  have hess : Algebra.EssFiniteType ℂ K := Algebra.EssFiniteType.comp ℂ R K
  exact ⟨K,inferInstance,inferInstance,hess,IsScalarTower.toAlgHom ℂ R K,
    IsFractionRing.injective R K,trdeg_curve_ring hd⟩

lemma curve_zero_ring [Finite σ] {I : Ideal (MvPolynomial σ ℂ)} {b : σ → ℂ}
    {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (hd : ringKrullDim R ≤ 1) (π : MvPolynomial σ ℂ →ₐ[ℂ] R)
    (hπ : ∀ Q, π Q = 0 ↔ Q ∈ I)
    (u : R →ₐ[ℂ] ℂ)
    (he : ∀ Q, u (π Q) = eval b Q)
    {D : MvPolynomial σ ℂ} (hD : D ∉ I) (a q : J → MvPolynomial σ ℂ)
    (i j : J) (hij : ∀ c : ℂ, q i - q j - C c ∉ I)
    (hn : ∀ s : Finset J, s.Nonempty →
      ∑ l ∈ s, eval b (a l) * Complex.exp (eval b (q l)) ≠ 0) :
    ∃ v ∈ zeroLocus ℂ I, eval v D ≠ 0 ∧
      ∑ l, eval v (a l) * Complex.exp (eval v (q l)) = 0 := by
  obtain ⟨K,_,_,_,ι,hi,ht⟩ := exists_curve_field R hd
  exact curve_zero_aux ht π hπ ι hi u he hD a q i j hij hn

set_option maxHeartbeats 850000 in
theorem curve_zero [Finite σ] {I : Ideal (MvPolynomial σ ℂ)} (hp : I.IsPrime)
    (hd : ringKrullDim (MvPolynomial σ ℂ ⧸ I) ≤ 1) {b : σ → ℂ} (hb : I ≤ RingHom.ker (eval b))
    {D : MvPolynomial σ ℂ} (hD : D ∉ I) (a q : J → MvPolynomial σ ℂ)
    (i j : J) (hij : ∀ c : ℂ, q i - q j - C c ∉ I)
    (hn : ∀ s : Finset J, s.Nonempty →
      ∑ l ∈ s, eval b (a l) * Complex.exp (eval b (q l)) ≠ 0) :
    ∃ v ∈ zeroLocus ℂ I, eval v D ≠ 0 ∧
      ∑ l, eval v (a l) * Complex.exp (eval v (q l)) = 0 := by
  let π := Ideal.Quotient.mkₐ ℂ I
  let u := Ideal.Quotient.liftₐ I (aeval b) (by
    intro Q hQ
    rw [aeval_eq_eval]
    exact hb hQ)
  have he (Q : MvPolynomial σ ℂ) : u (π Q) = eval b Q := by
    change aeval b Q = _
    rw [aeval_eq_eval]
  exact curve_zero_ring hd π (fun _ => Ideal.Quotient.eq_zero_iff_mem)
    u he hD a q i j hij hn

end Eac3.Inert

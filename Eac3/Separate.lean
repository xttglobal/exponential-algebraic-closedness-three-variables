/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.FunctionDimension
import Eac3.SeparatePoly

/-!
# Separating the coordinates above a general point

When the projection onto the additive coordinates is dominant and the
variety has the same dimension as the base, all multiplicative coordinates
are algebraic over the polynomial ring in the additive coordinates. Their
relations in the function field specialize to relations at every point.
-/

open Polynomial Cardinal

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

namespace Eac3

variable {n : ℕ} {V : Set (Pt n)}

namespace Separate

variable [(Iv V).IsPrime]

lemma trdeg_FF (hd : dim V = (n : WithBot ℕ∞)) : Algebra.trdeg ℂ (FF V) = n := by
  change ringKrullDim (Rg V) = _ at hd
  rw [dim_eq_trdeg ℂ (Rg V)] at hd
  have he : (Algebra.trdeg ℂ (Rg V)).toNat = n := by exact_mod_cast hd
  rw [trdeg_fraction ℂ (Rg V)]
  exact (Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType).symm.trans
    (congrArg (Nat.cast : ℕ → Cardinal) he)

lemma injective_zF (hdom : MvPolynomial.vanishingIdeal ℂ (zc '' V) = ⊥) :
    Function.Injective (MvPolynomial.aeval (R := ℂ) (zF V)).toRingHom := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  rw [← hdom]
  ext q
  exact (projected_relations V q).symm

lemma specialize_relation (i : Fin n) (p : Polynomial (MvPolynomial (Fin n) ℂ))
    (h : p.eval₂ (MvPolynomial.aeval (R := ℂ) (zF V)).toRingHom (wF V i) = 0) :
    ∀ x ∈ V, (p.map (MvPolynomial.eval (zc x))).IsRoot (wc x i) := by
  let u : MvPolynomial (Fin n) ℂ →+* Poly n := (MvPolynomial.rename Sum.inl).toRingHom
  let q := p.eval₂ u (MvPolynomial.X (.inr i))
  have hq : q ∈ Iv V := by
    apply (generic_eval V q).mpr
    let g := (MvPolynomial.aeval (R := ℂ) (Cut.genericTuple V)).toRingHom
    have hg : g.comp u = (MvPolynomial.aeval (R := ℂ) (zF V)).toRingHom := by
      apply RingHom.ext
      intro r
      exact MvPolynomial.aeval_rename Sum.inl (Cut.genericTuple V) r
    change g (p.eval₂ u _) = 0
    rw [Polynomial.hom_eval₂, hg]
    have he : g (MvPolynomial.X (.inr i)) = wF V i := MvPolynomial.aeval_X _ _
    rwa [he]
  intro x hx
  have h' := Cut.mem_Iv.mp hq x hx
  have hg : (MvPolynomial.eval x).comp u = MvPolynomial.eval (zc x) := by
    apply RingHom.ext
    intro r
    exact MvPolynomial.eval_rename Sum.inl x r
  unfold q at h'
  rw [Polynomial.hom_eval₂, hg, MvPolynomial.eval_X] at h'
  rw [IsRoot.def, eval_map]
  exact h'

lemma relation_of_trdeg {A L : Type} [CommRing A] [IsDomain A] [CharZero A]
    [Field L] [Algebra ℂ A] [Algebra ℂ L] (f : A →ₐ[ℂ] L)
    (hf : Function.Injective f.toRingHom)
    (he : Algebra.trdeg ℂ A = n) (hl : Algebra.trdeg ℂ L = n) {x : L} (hx : x ≠ 0) :
    ∃ (p : A[X]) (d : A), d ≠ 0 ∧ 0 < p.natDegree ∧ p.eval₂ f.toRingHom x = 0 ∧
      ∀ g : A →+* ℂ, g d ≠ 0 → (p.map g).natDegree = p.natDegree ∧ p.map g ≠ 0 ∧
        (p.map g).Separable ∧ (p.map g).coeff 0 ≠ 0 := by
  let _ : Algebra A L := f.toAlgebra
  have : FaithfulSMul ℂ A := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (algebraMap ℂ A).injective
  have : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : IsScalarTower ℂ A L := .of_algebraMap_eq fun c => (f.commutes c).symm
  have ht := trdeg_add_eq ℂ A (A := L)
  rw [he, hl] at ht
  have : Algebra.IsAlgebraic A L := trdeg_eq_zero_iff.mp <|
    (Cardinal.add_eq_left_iff.mp ht).resolve_left fun h =>
      Cardinal.natCast_lt_aleph0.not_ge (le_trans (le_max_left _ _) h)
  exact separable_relation (A := A) hf hx (Algebra.IsAlgebraic.isAlgebraic _)

lemma coordinate (hd : dim V = (n : WithBot ℕ∞))
    (hdom : MvPolynomial.vanishingIdeal ℂ (zc '' V) = ⊥)
    (i : Fin n) (hi : wF V i ≠ 0) :
    ∃ (p : Polynomial (MvPolynomial (Fin n) ℂ)) (d : MvPolynomial (Fin n) ℂ),
      d ≠ 0 ∧ 0 < p.natDegree ∧
      (∀ x ∈ V, (p.map (MvPolynomial.eval (zc x))).IsRoot (wc x i)) ∧
      ∀ z, MvPolynomial.eval z d ≠ 0 →
        let q := p.map (MvPolynomial.eval z)
        q.natDegree = p.natDegree ∧ q ≠ 0 ∧ q.Separable ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨p,d,hd,hp,hrel,hgood⟩ :=
    relation_of_trdeg (MvPolynomial.aeval (zF V)) (injective_zF hdom) (by simp) (trdeg_FF hd) hi
  exact ⟨p,d,hd,hp,specialize_relation i p hrel,fun z => hgood (MvPolynomial.eval z)⟩

end Separate

theorem separatingPolynomials (hc : IsClosedG V) (hi : IsIrred V)
    (hd : dim V = (n : WithBot ℕ∞)) (hdom : MvPolynomial.vanishingIdeal ℂ (zc '' V) = ⊥) :
    ∃ (P : Fin n → Polynomial (MvPolynomial (Fin n) ℂ)) (Δ : MvPolynomial (Fin n) ℂ),
      Δ ≠ 0 ∧ (∀ i, 0 < (P i).natDegree) ∧
      (∀ x ∈ V, ∀ i, ((P i).map (MvPolynomial.eval (zc x))).IsRoot (wc x i)) ∧
      ∀ z, MvPolynomial.eval z Δ ≠ 0 → ∀ i,
        let q := (P i).map (MvPolynomial.eval z)
        q.natDegree = (P i).natDegree ∧ q ≠ 0 ∧ q.Separable ∧ q.coeff 0 ≠ 0 := by
  have := hi.2
  choose P d hd' hp hrel hgood using
    fun i => Separate.coordinate hd hdom i (wF_ne_zero V hi.1 hc.1 i)
  refine ⟨P, ∏ i, d i, Finset.prod_ne_zero_iff.mpr fun i _ => hd' i, hp,
    fun x hx i => hrel i x hx, ?_⟩
  intro z hz i
  rw [map_prod] at hz
  exact hgood i z (Finset.prod_ne_zero_iff.mp hz _ (Finset.mem_univ i))

end Eac3

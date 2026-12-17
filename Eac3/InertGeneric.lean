/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertXT
import Eac3.LegSpecialization

/-!
# The generic point over the x,t-plane

A dominant projection from the irreducible surface has algebraic
function field over the plane. Work directly with the polynomial ring
of the plane, so specialization is just evaluation at a pair of numbers.
-/

open MvPolynomial Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {B : Set BasePoint}

abbrev XTRing (B : Set BasePoint) := Test ⧸ vanishingIdeal ℂ B
abbrev XTField (B : Set BasePoint) [(vanishingIdeal ℂ B).IsPrime] := FractionRing (XTRing B)

def xtValue (B : Set BasePoint) [(vanishingIdeal ℂ B).IsPrime] : Test →ₐ[ℂ] XTField B :=
  (IsScalarTower.toAlgHom ℂ (XTRing B) (XTField B)).comp
    (Ideal.Quotient.mkₐ ℂ (vanishingIdeal ℂ B))

def xtHom (B : Set BasePoint) [(vanishingIdeal ℂ B).IsPrime] : XTPoly →ₐ[ℂ] XTField B :=
  (xtValue B).comp (rename xtIndex)

variable [(vanishingIdeal ℂ B).IsPrime]

lemma xtValue_eq (G : Test) : xtValue B G = 0 ↔ G ∈ vanishingIdeal ℂ B := by
  change algebraMap (XTRing B) (XTField B) (Ideal.Quotient.mk (vanishingIdeal ℂ B) G) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _),Ideal.Quotient.eq_zero_iff_mem]

lemma xtHom_injective (he : vanishingIdeal ℂ (xt '' B) = ⊥) :
    Function.Injective (xtHom B).toRingHom := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  rw [← he]
  ext G
  change xtValue B (rename xtIndex G) = 0 ↔ _
  rw [xtValue_eq,mem_vanishingIdeal_iff,mem_vanishingIdeal_iff,Set.forall_mem_image]
  simp only [aeval_eq_eval,eval_rename,xt_eq]

lemma xtField_trdeg (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2) :
    Algebra.trdeg ℂ (XTField B) = (2:ℕ) := by
  change ringKrullDim (XTRing B) = _ at hd
  rw [dim_eq_trdeg ℂ (XTRing B)] at hd
  have he : (Algebra.trdeg ℂ (XTRing B)).toNat = 2 := by exact_mod_cast hd
  rw [trdeg_fraction ℂ (XTRing B)]
  exact (Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType).symm.trans
    (congrArg (Nat.cast : ℕ → Cardinal) he)

lemma xtField_alg (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) (y : XTField B) :
    ∃ p : Polynomial XTPoly, p ≠ 0 ∧ p.eval₂ (xtHom B).toRingHom y = 0 := by
  by_cases hy : y = 0
  · exact ⟨Polynomial.X,Polynomial.X_ne_zero,by rw [Polynomial.eval₂_X,hy]⟩
  obtain ⟨p,_,_,hp,hrel,_⟩ := Separate.relation_of_trdeg (n := 2) (xtHom B)
    (xtHom_injective he) (by simp [XTPoly]) (xtField_trdeg hd) hy
  exact ⟨p,fun h => by simp [h] at hp,hrel⟩

lemma xt_eval_rel (G : Test) (P : Polynomial XTPoly) :
    P.eval₂ (xtHom B).toRingHom (xtValue B G) = 0 ↔
      ∀ b ∈ B, (P.map (eval (xt b))).IsRoot (eval b G) := by
  let u : XTPoly →+* Test := (rename xtIndex).toRingHom
  have h : xtValue B (P.eval₂ u G) =
      P.eval₂ (xtHom B).toRingHom (xtValue B G) := by
    change (xtValue B).toRingHom _ = _
    rw [Polynomial.hom_eval₂]
    rfl
  rw [← h,xtValue_eq,mem_vanishingIdeal_iff]
  refine forall₂_congr fun b _ => ?_
  have hu : (eval b).comp u = eval (xt b) := by
    rw [← xt_eq]
    exact RingHom.ext fun q => eval_rename xtIndex b q
  rw [aeval_eq_eval,Polynomial.hom_eval₂,hu,Polynomial.IsRoot.def,Polynomial.eval_map]

omit [(vanishingIdeal ℂ B).IsPrime] in
lemma xt_rel_closure {G : Test} {P : Polynomial XTPoly}
    (h : ∀ b ∈ B, (P.map (eval (xt b))).IsRoot (eval b G)) :
    ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), (P.map (eval (xt b))).IsRoot (eval b G) := by
  let u : XTPoly →+* Test := (rename xtIndex).toRingHom
  have hev (b : BasePoint) : eval b (P.eval₂ u G) = 0 ↔ (P.map (eval (xt b))).IsRoot (eval b G) := by
    have hu : (eval b).comp u = eval (xt b) := by
      rw [← xt_eq]
      exact RingHom.ext fun q => eval_rename xtIndex b q
    rw [Polynomial.hom_eval₂,hu,Polynomial.IsRoot.def,Polynomial.eval_map]
  have hmem : P.eval₂ u G ∈ vanishingIdeal ℂ B :=
    mem_vanishingIdeal_iff.mpr fun b hb => by rw [aeval_eq_eval]; exact (hev b).mpr (h b hb)
  intro b hb
  apply (hev b).mp
  simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hb _ hmem

end Eac3.Inert

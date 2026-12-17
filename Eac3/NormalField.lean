/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CutGeneric
import Eac3.Transport
import Eac3.Field
import Eac3.ProjectionStatements

/-!
# Torus coordinate changes and function fields

A generic tuple in another field gives an embedding of the function field
into that field.  Applying this to the transformed generic tuple gives the
pullback of rational functions.  An inverse integer matrix gives embeddings
in both directions, hence equality of dimension.
-/

namespace Eac3.Normal

noncomputable section
open MvPolynomial Cut

variable {n : ℕ} {V W : Set (Pt n)} {A B : Matrix (Fin n) (Fin n) ℤ}

lemma act_image_inv (hBA : B * A = 1) (hT : V ⊆ torus n) :
    act B '' (act A '' V) = V := by
  rw [Set.image_image]
  calc
    _ = id '' V := Set.image_congr fun x hx => by rw [act_act B A x (hT hx), hBA, act_one]; rfl
    _ = V := Set.image_id _

lemma closed_act (hBA : B * A = 1) (hV : IsClosedG V) : IsClosedG (act A '' V) := by
  refine ⟨act_torus A hV.1, fun x hx hy => ?_⟩
  refine ⟨act B x, hV.2 _ ?_ ?_, ?_⟩
  · exact act_torus B (V := torus n) (Set.Subset.refl _) ⟨x, hx, rfl⟩
  · intro q hq
    have hf : FractionAt (RingHom.id ℂ) x (fun y => eval (act B y) q)
        (eval₂Hom (RingHom.id ℂ) (matrixAct B x) q) := by
      apply FractionAt.poly
      rintro (i|i)
      · exact FractionAt.addChar _ _ _
      · exact FractionAt.mulChar _ (p := x) hx _
    obtain ⟨p, d, hd, _, _⟩ := hf
    have hp : p ∈ Iv (act A '' V) := by
      apply mem_Iv.mpr
      rintro _ ⟨z, hz, rfl⟩
      simp only [(hd _ (act_torus A hV.1 ⟨z, hz, rfl⟩)).2, act_act B A z (hV.1 hz),
        hBA, act_one, eval_mem_of_mem_Iv hq hz, zero_mul]
    exact (mul_eq_zero_iff_right (hd x hx).1).mp ((hd x hx).2.symm.trans (hy p hp))
  · rw [act_act A B x hx, mul_eq_one_comm.mp hBA, act_one]

lemma generic_act (A : Matrix (Fin n) (Fin n) ℤ) [(Iv V).IsPrime]
    (hne : V.Nonempty) (hT : V ⊆ torus n) :
    Generic (algebraMap ℂ (FF V)) (act A '' V) (matrixAct A (genericTuple V)) :=
  (generic_quotient V).act hT ((generic_quotient V).inTorus hT hne) A

lemma irred_act (A : Matrix (Fin n) (Fin n) ℤ) (hI : IsIrred V) (hT : V ⊆ torus n) :
    IsIrred (act A '' V) := by
  let _ := hI.2
  exact (generic_act A hI.1 hT).irred

lemma fieldEmbedding {Ω : Type} [Field Ω] [Algebra ℂ Ω] {p : Tuple n Ω}
    [(Iv W).IsPrime] (hp : Generic (algebraMap ℂ Ω) W p) :
    ∃ f : FF W →ₐ[ℂ] Ω, ∀ i, f (genericTuple W i) = p i := by
  have hq (q : Poly n) : q ∈ Iv W ↔ aeval p q = 0 := by
    rw [aeval_eq_eval₂Hom]
    exact hp q
  let g : Rg W →ₐ[ℂ] Ω := Ideal.Quotient.liftₐ (Iv W) (aeval p) fun q => (hq q).mp
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hq q).mpr ha)
  refine ⟨IsFractionRing.liftAlgHom hg, fun i => ?_⟩
  rw [genericTuple, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact aeval_X p i

private lemma trdeg_le_of_act (A : Matrix (Fin n) (Fin n) ℤ)
    [(Iv V).IsPrime] [(Iv W).IsPrime] (hne : V.Nonempty) (hT : V ⊆ torus n)
    (he : act A '' V = W) :
    Algebra.trdeg ℂ (FF W) ≤ Algebra.trdeg ℂ (FF V) := by
  have hp := generic_act A hne hT
  rw [he] at hp
  obtain ⟨f, _⟩ := fieldEmbedding hp
  exact trdeg_le_of_injective f f.injective

lemma dim_act (hBA : B * A = 1) (hI : IsIrred V) (hT : V ⊆ torus n) :
    dim (act A '' V) = dim V := by
  let _ := hI.2
  have hI' := irred_act A hI hT
  let _ := hI'.2
  have ht : Algebra.trdeg ℂ (FF (act A '' V)) = Algebra.trdeg ℂ (FF V) :=
    le_antisymm (trdeg_le_of_act A hI.1 hT rfl)
      (trdeg_le_of_act B hI'.1 (act_torus A hT) (act_image_inv hBA hT))
  unfold dim
  rw [dim_eq_trdeg_fraction ℂ (Rg (act A '' V)), dim_eq_trdeg_fraction ℂ (Rg V), ht]

end
end Eac3.Normal

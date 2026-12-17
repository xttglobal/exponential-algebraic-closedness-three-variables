/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceProjection
import Eac3.CutDegree
import Eac3.FreeCoordinate
import Eac3.Separate
import Eac3.GraphSelection

/-!
# A surface together with one transcendental coordinate

Omit one variable occurring in the irreducible equation. The two remaining
coordinates are independent. Adjoining a transcendental character therefore
gives a ring of transcendence degree three, with no extra equations on its
image beyond the original surface equation.
-/

open MvPolynomial

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

namespace Eac3.Surface

variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}

lemma independent_pair [(Iv V).IsPrime] (hd : DenseIn V F) :
    ∃ i : Fin 3, AlgebraicIndependent ℂ (zF V ∘ i.succAbove) := by
  have hs : F.vars.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    have he := vars_eq_empty_iff_eq_C.mp h
    have hn : F.coeff 0 ≠ 0 := fun hz => hd.1.ne_zero (by rw [he,hz,map_zero])
    exact hd.1.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_,isUnit_iff_ne_zero.mpr hn,he⟩)
  obtain ⟨i,hi⟩ := hs
  refine ⟨i,algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  rw [← aeval_rename, ← projected_relations V, hd.2, Ideal.mem_span_singleton] at hp
  obtain ⟨Q,hQ⟩ := hp
  by_cases hz : Q = 0
  · apply rename_injective i.succAbove Fin.succAbove_right_injective
    rw [hQ,hz,mul_zero,map_zero]
  have hv : i ∈ (rename i.succAbove p).vars := by
    rw [hQ,mem_vars_iff_degreeOf_ne_zero,degreeOf_mul_eq hd.1.ne_zero hz]
    have := mem_vars_iff_degreeOf_ne_zero.mp hi
    omega
  obtain ⟨j,-,hj⟩ := mem_vars_rename _ _ hv
  exact (i.succAbove_ne j hj).elim

lemma trdeg_z_ge [(Iv V).IsPrime] (hd : DenseIn V F) :
    2 ≤ Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range (zF V))) := by
  let A := Algebra.adjoin ℂ (Set.range (zF V))
  obtain ⟨i,hi⟩ := independent_pair hd
  let u : Fin 2 → A := fun j => ⟨zF V (i.succAbove j), Algebra.subset_adjoin ⟨_,rfl⟩⟩
  have hu : AlgebraicIndependent ℂ u := AlgebraicIndependent.of_comp A.val hi
  simpa only [Cardinal.mk_fin, Nat.cast_ofNat] using hu.cardinalMk_le_trdeg

def idx : SurfaceIndex → Fin 3 ⊕ Fin 3 := Sum.elim Sum.inl (fun _ => Sum.inr 0)

noncomputable def tuple (V : Set (Pt 3)) [(Iv V).IsPrime] : SurfaceIndex → FF V :=
  Cut.genericTuple V ∘ idx

lemma proj_rel [(Iv V).IsPrime] (p : MvPolynomial SurfaceIndex ℂ) :
    p ∈ vanishingIdeal ℂ (surfaceProj '' V) ↔ aeval (tuple V) p = 0 := by
  have he : p ∈ vanishingIdeal ℂ (surfaceProj '' V) ↔ rename idx p ∈ Iv V := by
    rw [Iv,mem_vanishingIdeal_iff, mem_vanishingIdeal_iff, Set.forall_mem_image]
    have he (x : Pt 3) : x ∘ idx = surfaceProj x := by funext i; cases i <;> rfl
    simp only [aeval_rename, he]
  rw [he, generic_eval, aeval_rename]
  rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma trdeg_tuple (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∉ Mv V hi) :
    letI := hi.2
    Algebra.trdeg ℂ (aeval (R := ℂ) (tuple V)).range = 3 := by
  let := hi.2
  let A := Algebra.adjoin ℂ (Set.range (zF V))
  let B := Algebra.adjoin ℂ (Set.range (tuple V))
  change wpowF V (Pi.single 0 1) ∉ Lf V at hm
  rw [wpowF_single] at hm
  have ht : Transcendental (Kf V) (wF V 0) := fun h => hm (mem_algebraicClosure_iff.mpr h)
  unfold Kf at ht
  have hA : Transcendental A (wF V 0) :=
    ht.restrictScalars (IsFractionRing.injective (Algebra.adjoin ℂ (Set.range (zF V)))
      (IntermediateField.adjoin ℂ (Set.range (zF V))))
  have hAB : A ≤ B := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact Algebra.subset_adjoin ⟨.inl i,rfl⟩
  have hb : wF V 0 ∈ B := Algebra.subset_adjoin ⟨.inr (),rfl⟩
  have hL := (add_le_add_left (trdeg_z_ge hF) 1).trans (Cut.trdeg_grows hAB hb hA)
  have hU := trdeg_le_of_injective B.val (fun _ _ h => Subtype.ext h)
  rw [Separate.trdeg_FF (V := V) (by simpa using hd)] at hU
  rw [← Algebra.adjoin_range_eq_range_aeval]
  exact le_antisymm (by simpa using hU) (by norm_num at hL; exact hL)

lemma proj_locus (hi : IsIrred V) (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi)
    {b : SurfaceIndex → ℂ} (hb : eval (fun i => b (.inl i)) F = 0) :
    b ∈ zeroLocus ℂ (vanishingIdeal ℂ (surfaceProj '' V)) := by
  have := hi.2
  let j : SurfaceIndex := .inr ()
  let B := Kf V
  change wpowF V (Pi.single 0 1) ∉ Lf V at hm
  rw [wpowF_single] at hm
  have ht : Transcendental B (tuple V j) := fun h => hm (mem_algebraicClosure_iff.mpr h)
  have hz : ∀ i, i ≠ j → tuple V i ∈ B := by
    rintro (i | ⟨⟩) h
    · exact zF_mem_Kf V i
    · exact (h rfl).elim
  rw [mem_zeroLocus_iff]
  intro p hp
  let f : SurfaceIndex → MvPolynomial (Fin 3) ℂ := Sum.elim X (fun _ => C (b j))
  have hmem : bind₁ f p ∈ vanishingIdeal ℂ (zc '' V) := by
    rw [projected_relations, aeval_bind₁]
    apply vary_transcendental B (tuple V) j ht hz p ((proj_rel p).mp hp)
    rintro (i | ⟨⟩) h
    · exact aeval_X _ _
    · exact (h rfl).elim
  rw [hF.2,Ideal.mem_span_singleton] at hmem
  obtain ⟨q,hq⟩ := hmem
  have he := congrArg (aeval (R := ℂ) (fun i => b (.inl i))) hq
  have hb' : aeval (fun i => b (.inl i)) F = 0 := by rw [aeval_eq_eval,hb]
  rw [aeval_bind₁, map_mul, hb', zero_mul] at he
  have he' : (fun i => aeval (R := ℂ) (fun i => b (.inl i)) (f i)) = b := by
    funext i
    cases i with
    | inl i => exact aeval_X _ _
    | inr u => cases u; simp [j,f]
  rwa [he'] at he

end Eac3.Surface

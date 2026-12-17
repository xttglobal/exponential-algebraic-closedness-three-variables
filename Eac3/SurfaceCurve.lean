/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.PrimeDimension
import Eac3.Quotient

/-!
# The additive image of the quotient surface

For a free additive projection to two coordinates, a nonzero prime
vanishing ideal cuts out an irreducible plane curve.  A maximal ideal
would make both coordinates constant.
-/

namespace Eac3.Surface

open MvPolynomial

lemma addFree_proj {V : Set (Pt 3)} (ht : V ⊆ torus 3) (hf : AddFree V) :
    AddFree (closG (proj '' V)) := by
  intro m hm c hc
  let a : Fin 3 → ℤ := Fin.snoc m 0
  have ha : a ≠ 0 := by
    intro he
    apply hm
    funext i
    simpa [a] using congrFun he i.castSucc
  apply hf a ha c
  intro x hx
  have hx' : proj x ∈ closG (proj '' V) := by
    have h : proj x ∈ proj '' V := ⟨x,hx,rfl⟩
    exact ⟨proj_torus ht h, fun _ hp => eval_mem_of_mem_Iv hp h⟩
  rw [← hc (proj x) hx']
  unfold dot
  rw [Fin.sum_univ_castSucc]
  have h2 : a (Fin.last 2) = 0 := by simp [a, Fin.snoc]
  rw [h2]
  simp [a, proj]

lemma plane_curve_or_dense {W : Set (Pt 2)} (hi : IsIrred W) (hf : AddFree W) :
    vanishingIdeal ℂ (zc '' W) = ⊥ ∨
    ∃ G : MvPolynomial (Fin 2) ℂ, CurveOK G ∧ DenseIn W G := by
  let I := vanishingIdeal ℂ (zc '' W)
  by_cases h : I = ⊥
  · exact .inl h
  right
  have hp : I.IsPrime := vI_zc_prime hi
  rcases prime_principal_or_dim_le (b := 0) rfl I hp h with ⟨G,hG,hI⟩ | hd
  · have hD : DenseIn W G := ⟨hG,hI⟩
    exact ⟨G,⟨hG,h2_of_free hD hf⟩,hD⟩
  have hzero : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ I) = 0 := by
    apply le_antisymm
    · simpa using hd
    · exact ringKrullDim_nonneg_of_nontrivial
  have : Ring.KrullDimLE 0 (MvPolynomial (Fin 2) ℂ ⧸ I) :=
    (ringKrullDimZero_iff_ringKrullDim_eq_zero).mpr hzero
  have hmax : I.IsMaximal := Ideal.Quotient.maximal_of_isField _ Ring.KrullDimLE.isField_of_isDomain
  obtain ⟨z,hz⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mp hmax
  have hm : (X 0 - C (z 0) : MvPolynomial (Fin 2) ℂ) ∈ I := by
    rw [hz, mem_vanishingIdeal_singleton_iff]
    simp
  exfalso
  refine hf (Pi.single 0 1) (fun h => by have := congrFun h 0; simp at this) (z 0) ?_
  intro x hx
  have he := (mem_vanishingIdeal_iff.mp hm) (zc x) ⟨x,hx,rfl⟩
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at he
  simp [dot, Pi.single_apply, he]

end Eac3.Surface

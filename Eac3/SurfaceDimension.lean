/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.FunctionDimension
import Eac3.NormalField

/-!
# Dimension of the quotient surface

The projected generic tuple belongs to an algebraic extension of the
additive field, giving the upper bound. For the lower bound, apply
rotundity to the diagonal matrix with entries 1, 1, 0. Its action appends
a constant additive and a constant multiplicative coordinate to the
projection, leaving the generated algebra unchanged.
-/

namespace Eac3.Surface

noncomputable section
open MvPolynomial Cut

variable {V : Set (Pt 3)}

lemma generic_proj [(Iv V).IsPrime] (ht : V ⊆ torus 3) :
    Generic (algebraMap ℂ (FF V)) (closG (proj '' V)) (genericTuple V ∘ pg) := by
  intro q
  rw [Iv_closG _ (proj_torus ht), Iv_proj, Ideal.mem_comap, generic_eval,
    aeval_rename, aeval_eq_eval₂Hom]

private def D : Matrix (Fin 3) (Fin 3) ℤ := Matrix.diagonal ![1,1,0]

private lemma rk_D : rk D = 2 := by
  unfold rk D
  rw [Matrix.diagonal_map (by simp), Matrix.rank_diagonal]
  decide

private lemma D_coords {Ω : Type} [Field Ω] (p : Tuple 3 Ω) :
    (∀ i : Fin 2 ⊕ Fin 2, matrixAct D p (pg i) = p (pg i)) ∧
    matrixAct D p (.inl 2) = 0 ∧ matrixAct D p (.inr 2) = 1 := by
  refine ⟨?_,?_,?_⟩
  · rintro (i | i) <;> fin_cases i <;>
      simp [pg, matrixAct, addChar, mulChar, D,
        Matrix.diagonal_apply]
  · simp [matrixAct, addChar, D, Matrix.diagonal_apply]
  · simp [matrixAct, mulChar, D, Matrix.diagonal_apply]

private lemma D_adjoin {Ω : Type} [Field Ω] [Algebra ℂ Ω] (p : Tuple 3 Ω) :
    Algebra.adjoin ℂ (Set.range (matrixAct D p)) =
    Algebra.adjoin ℂ (Set.range (p ∘ pg)) := by
  obtain ⟨h,h0,h1⟩ := D_coords p
  apply le_antisymm
  · apply Algebra.adjoin_le
    have hm (i : Fin 2 ⊕ Fin 2) :
        matrixAct D p (pg i) ∈ Algebra.adjoin ℂ (Set.range (p ∘ pg)) := by
      rw [h]
      exact Algebra.subset_adjoin ⟨i,rfl⟩
    rintro _ ⟨i|i,rfl⟩
    · fin_cases i
      · exact hm (.inl 0)
      · exact hm (.inl 1)
      · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h0]
        exact zero_mem _
    · fin_cases i
      · exact hm (.inr 0)
      · exact hm (.inr 1)
      · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, h1]
        exact one_mem _
  · apply Algebra.adjoin_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨pg i,h i⟩

lemma dim_proj_lower (hi : IsIrred V) (ht : V ⊆ torus 3) (hr : Rotund V) :
    2 ≤ dim (closG (proj '' V)) := by
  let _ := hi.2
  have hu := hr D
  rw [rk_D, (Normal.generic_act D hi.1 ht).dim_base, D_adjoin] at hu
  rw [(generic_proj ht).dim_base]
  exact hu

lemma dim_proj_le_dimA (hi : IsIrred V) (ht : V ⊆ torus 3)
    (h0 : Pi.single 0 1 ∈ Mv V hi) (h1 : Pi.single 1 1 ∈ Mv V hi) :
    dim (closG (proj '' V)) ≤ dimA (zc '' V) := by
  let _ := hi.2
  change wpowF V (Pi.single 0 1) ∈ Lf V at h0
  change wpowF V (Pi.single 1 1) ∈ Lf V at h1
  rw [wpowF_single] at h0 h1
  let S := Algebra.adjoin ℂ (Set.range (genericTuple V ∘ pg))
  have hs : S ≤ ((Lf V).restrictScalars ℂ).toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i|i,rfl⟩
    · exact zF_mem_Lf V i.castSucc
    · fin_cases i
      · exact h0
      · exact h1
  have hle : Algebra.trdeg ℂ S ≤ Algebra.trdeg ℂ (Lf V) :=
    trdeg_le_of_injective (Subalgebra.inclusion hs) (Subalgebra.inclusion_injective hs)
  have halg : Algebra.IsAlgebraic (Kf V) (Lf V) := algebraicClosure.isAlgebraic _ _
  rw [trdeg_of_algebraic_tower (K := ℂ) halg] at hle
  have hfin : Algebra.trdeg ℂ (Kf V) < Cardinal.aleph0 := by
    unfold Kf
    rw [trdeg_adjoin]
    have : Algebra.FiniteType ℂ (Algebra.adjoin ℂ (Set.range (zF V))) :=
      Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
    exact trdeg_lt_aleph0_of_finiteType
  rw [(generic_proj ht).dim_base, dimA_eq_trdeg_Kf V]
  exact_mod_cast Cardinal.toNat_le_toNat hle hfin

lemma dim_proj {F : MvPolynomial (Fin 3) ℂ} (hV : HypV V) (hd : DenseIn V F)
    (hi : IsIrred V) (h0 : Pi.single 0 1 ∈ Mv V hi) (h1 : Pi.single 1 1 ∈ Mv V hi) :
    dim (closG (proj '' V)) = 2 := by
  refine le_antisymm ((dim_proj_le_dimA hi hV.closed.1 h0 h1).trans ?_)
    (dim_proj_lower hi hV.closed.1 hV.rotund)
  have hp := vI_zc_prime hi
  have hne : vanishingIdeal ℂ (zc '' V) ≠ ⊥ := by
    rw [hd.2, ne_eq, Ideal.span_singleton_eq_bot]
    exact hd.1.ne_zero
  exact dim_quotient_le (a := 1) (b := 2) _ (Order.one_le_iff_ne_zero.mpr
    (mt Ideal.height_eq_zero_iff_eq_bot.mp hne)) rfl

end
end Eac3.Surface

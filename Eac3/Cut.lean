/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CutConstants
import Eac3.CutDegree

/-!
# A cut preserving freeness and rotundity

Work in the algebraic closure Ω of the function field of W. Its generic point
p gives the dimensions of all the integer matrix images by transcendence
degree. Choose a parameter outside the elements algebraic over each smaller
image, also accounting for the additive and multiplicative characters.
Enlarge the field of constants by that parameter and take its algebraic
closure in Ω. Identify this new field with ℂ by an isomorphism fixing the
coefficients of defining equations of W. The locus of p in the torus for the
new constants lies in W, has dimension one less and preserves the desired
lower bounds on all images.
-/

open Cardinal

noncomputable section

namespace Eac3.Cut

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]
variable {W : Set (Pt 3)} {p : Tuple 3 Ω}

lemma trdeg_ambient (W : Set (Pt 3)) [(Iv W).IsPrime] {d : ℕ}
    (hd : dim W = ((d : ℕ∞) : WithBot ℕ∞)) :
    Algebra.trdeg ℂ (AlgebraicClosure (FF W)) = d := by
  have : FaithfulSMul ℂ (FF W) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ (FF W)).injective
  have : FaithfulSMul (FF W) (AlgebraicClosure (FF W)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap (FF W) (AlgebraicClosure (FF W))).injective
  rw [← trdeg_add_eq ℂ (FF W) (A := AlgebraicClosure (FF W)),
    trdeg_eq_zero (R := FF W), add_zero, trdeg_fraction ℂ (Rg W)]
  change ringKrullDim (Rg W) = _ at hd
  rw [dim_eq_trdeg ℂ (Rg W)] at hd
  have he : (Algebra.trdeg ℂ (Rg W)).toNat = d := by exact_mod_cast hd
  rw [← he, Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType]

lemma trdeg_p (h : Generic (algebraMap ℂ Ω) W p) {d : ℕ}
    (hd : dim W = ((d : ℕ∞) : WithBot ℕ∞)) :
    (Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range p))).toNat = d := by
  rw [h.dim_base] at hd
  exact_mod_cast hd

lemma scalar_rank [IsAlgClosed Ω] {a : Ω}
    (ha : ∀ c : ℂ, a ≠ algebraMap ℂ Ω c) :
    1 ≤ (Algebra.trdeg ℂ (Algebra.adjoin ℂ ({a} : Set Ω))).toNat := by
  have ht : Transcendental ℂ a := by
    intro h
    have hmem := mem_algebraicClosure_iff.mpr h
    rw [(IsAlgClosed.algebraicClosure_eq_bot_iff ℂ Ω).mpr inferInstance,
      IntermediateField.mem_bot] at hmem
    obtain ⟨c,hc⟩ := hmem
    exact ha c hc.symm
  rw [trdeg_singleton ht]
  simp

lemma nonconstant {K : IntermediateField ℂ Ω} {a : Ω}
    (ha : 1 ≤ (Algebra.trdeg K (Algebra.adjoin K ({a} : Set Ω))).toNat)
    (c : K) : a ≠ algebraMap K Ω c := by
  intro h
  have h0 : Algebra.trdeg K (Algebra.adjoin K ({a} : Set Ω)) = 0 := by
    rw [trdeg_eq_zero_iff, ← Subalgebra.isAlgebraic_iff,
      Algebra.isAlgebraic_adjoin_singleton_iff, h]
    exact isAlgebraic_algebraMap c
  simp [h0] at ha

/-- One finite tuple for each of the matrix images and each of the two
kinds of characters. -/
abbrev Index :=
  Matrix (Fin 3) (Fin 3) ℤ ⊕ ((Fin 3 → ℤ) ⊕ (Fin 3 → ℤ))

def coordinates (p : Tuple 3 Ω) : Index → Set Ω
  | .inl M => Set.range (matrixAct M p)
  | .inr (.inl m) => {addChar m p}
  | .inr (.inr m) => {mulChar m p}

omit [Algebra ℂ Ω] in
lemma coordinates_finite (p : Tuple 3 Ω) (i : Index) : (coordinates p i).Finite := by
  rcases i with M | m | m
  · exact Set.finite_range _
  · exact Set.finite_singleton _
  · exact Set.finite_singleton _

lemma char_nonconstant (h : Generic (algebraMap ℂ Ω) W p)
    (hw : W ⊆ torus 3) (hp : InTorus p) (hf : Free W) (m : Fin 3 → ℤ) (hm : m ≠ 0) :
    (∀ c : ℂ, addChar m p ≠ algebraMap ℂ Ω c) ∧
    (∀ c : ℂ, mulChar m p ≠ algebraMap ℂ Ω c) := by
  constructor
  · intro c hc
    exact hf.1 m hm c (((FractionAt.addChar _ p m).eq_const_iff hw h c).mpr hc)
  · intro c hc
    have hne : c ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc
      exact (Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero (m i) (hp i))) hc
    exact hf.2 m hm c hne (((FractionAt.mulChar _ hp m).eq_const_iff hw h c).mpr hc)

lemma cut_with_generic [IsAlgClosed Ω] (h : Generic (algebraMap ℂ Ω) W p)
    (hw : IsClosedG W) (hp : InTorus p) (hf : Free W) (hr : Rotund W)
    {d : ℕ} (h4 : 4 ≤ d) (hd : dim W = ((d : ℕ∞) : WithBot ℕ∞))
    (hΩ : Algebra.trdeg ℂ Ω = d) :
    ∃ W' ⊆ W, IsClosedG W' ∧ IsIrred W' ∧ Free W' ∧ Rotund W' ∧
      dim W' = (((d - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
    (Matrix.of (m := Fin 3) (n := Fin 3) (α := ℤ)).symm.injective.countable
  have hd' := trdeg_p h hd
  obtain ⟨K,hK,hk,hkeep⟩ := choose_field p (coordinates p) (coordinates_finite p) (by omega) hd'
  obtain ⟨e,hsub⟩ := exists_locus_subset h hw K (by rw [hk]; simp)
  let σ := (algebraMap K Ω).comp e.toRingHom
  let W' := locus σ p
  have hw' : IsClosedG W' := locus_closed σ p
  have hg' : Generic σ W' p := generic_locus σ hp
  refine ⟨W',hsub,hw',hg'.irred,⟨?_,?_⟩,?_,?_⟩
  · intro m hm c hc
    have hn := (char_nonconstant h hw.1 hp hf m hm).1
    have hpos := hkeep (.inr (.inl m)) 1 (by omega) (scalar_rank hn)
    exact nonconstant (K := K) (a := addChar m p) hpos (e c)
      (((FractionAt.addChar σ p m).eq_const_iff hw'.1 hg' c).mp hc)
  · intro m hm c _ hc
    have hn := (char_nonconstant h hw.1 hp hf m hm).2
    have hpos := hkeep (.inr (.inr m)) 1 (by omega) (scalar_rank hn)
    exact nonconstant (K := K) (a := mulChar m p) hpos (e c)
      (((FractionAt.mulChar σ hp m).eq_const_iff hw'.1 hg' c).mp hc)
  · intro M
    have hm : rk M < d := by
      have hm' : rk M ≤ 3 := by
        simpa [rk] using (M.map (Int.cast : ℤ → ℚ)).rank_le_card_width
      omega
    have hr' := hr M
    rw [(h.act hw.1 hp M).dim_base] at hr'
    have hbound := hkeep (.inl M) (rk M) hm (nat_le_of_dim hr')
    rw [(hg'.act hw'.1 hp M).dim e rfl]
    change rk M ≤ (Algebra.trdeg K (Algebra.adjoin K (Set.range (matrixAct M p)))).toNat at hbound
    exact_mod_cast hbound
  · rw [hg'.dim e rfl, dimension_after_cut K _ hk (Set.finite_range p) hΩ hd']
    rfl

end Eac3.Cut

namespace Eac3

/-- A cut that preserves freeness and rotundity and lowers dimension by one. -/
theorem lemmaR2 : LemmaR2 := by
  intro W hw hi hf hr d h4 hd
  have := hi.2
  let Ω := AlgebraicClosure (FF W)
  have h := (Cut.generic_quotient W).map (algebraMap (FF W) Ω)
  rw [← IsScalarTower.algebraMap_eq] at h
  exact Cut.cut_with_generic h hw (h.inTorus hw.1 hi.1) hf hr h4 hd (Cut.trdeg_ambient W hd)

end Eac3

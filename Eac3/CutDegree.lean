/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CutAvoid

/-!
# Dimension under the change of field

Adjoining a transcendental parameter to the constants loses at most one
dimension. If the parameter is already transcendental over a smaller image,
there is no loss for that image.
-/

open Cardinal

noncomputable section

namespace Eac3.Cut

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]

private lemma faithful (k B : Type) [Field k] [CommRing B] [Nontrivial B] [Algebra k B] :
    FaithfulSMul k B :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k B).injective

lemma trdeg_singleton {t : Ω} (ht : Transcendental ℂ t) :
    Algebra.trdeg ℂ (Algebra.adjoin ℂ ({t} : Set Ω)) = 1 := by
  let g := Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval ℂ t)
  let e := AlgEquiv.ofInjective (Polynomial.aeval t) (transcendental_iff_injective.mp ht)
  exact g.trdeg_eq.trans (e.trdeg_eq.symm.trans (by simp))

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma trdeg_simple_field {t : Ω} (ht : Transcendental ℂ t) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ ({t} : Set Ω)) = 1 := by
  have := faithful ℂ (Algebra.adjoin ℂ ({t} : Set Ω))
  rw [← trdeg_add_eq ℂ (Algebra.adjoin ℂ ({t} : Set Ω))
    (A := ↥(IntermediateField.adjoin ℂ ({t} : Set Ω))),
    trdeg_eq_zero (R := ↥(Algebra.adjoin ℂ ({t} : Set Ω))), add_zero]
  exact trdeg_singleton ht

lemma parameter_field [IsAlgClosed Ω] {t : Ω} (ht : Transcendental ℂ t) :
    ∃ K : IntermediateField ℂ Ω, IsAlgClosed K ∧ Algebra.trdeg ℂ K = 1 ∧ t ∈ K := by
  let L := IntermediateField.adjoin ℂ ({t} : Set Ω)
  let K := algebraicClosure L Ω
  refine ⟨K.restrictScalars ℂ, IsAlgClosure.isAlgClosed L (K := K), ?_, ?_⟩
  · change Algebra.trdeg ℂ K = 1
    have := faithful ℂ L
    have := faithful L K
    rw [← trdeg_add_eq ℂ L (A := K), trdeg_eq_zero (R := L), add_zero]
    exact trdeg_simple_field ht
  · exact K.algebraMap_mem ⟨t, IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton t)⟩

/-- Strict increase of transcendence degree when the larger algebra contains
an element transcendental over the smaller one. -/
lemma trdeg_grows {A B : Subalgebra ℂ Ω} (h : A ≤ B) {t : Ω}
    (ht : t ∈ B) (ht' : Transcendental A t) :
    Algebra.trdeg ℂ A + 1 ≤ Algebra.trdeg ℂ B := by
  let _ : Algebra A B := (Subalgebra.inclusion h).toAlgebra
  have : FaithfulSMul ℂ A := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ A).injective
  have : FaithfulSMul A B := Subalgebra.inclusion.faithfulSMul h
  have : IsScalarTower ℂ A B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B Ω := .of_algebraMap_eq fun _ => rfl
  rw [← trdeg_add_eq ℂ A (A := B)]
  apply add_le_add le_rfl
  apply Cardinal.one_le_iff_ne_zero.mpr
  intro hz
  have := trdeg_eq_zero_iff.mp hz
  exact ht' (IsAlgebraic.algebraMap (A := Ω) (Algebra.IsAlgebraic.isAlgebraic (R := A) (⟨t,ht⟩ : B)))

omit [Algebra ℂ Ω] in
lemma trdeg_finite {K : Type} [Field K] [Algebra K Ω] {s : Set Ω} (hs : s.Finite) :
    Algebra.trdeg K (Algebra.adjoin K s) < ℵ₀ := by
  have := Algebra.FiniteType.adjoin_of_finite (R := K) hs
  exact trdeg_lt_aleph0_of_finiteType

omit [Algebra ℂ Ω] in
lemma trdeg_cast {K : Type} [Field K] [Algebra K Ω] {s : Set Ω} (hs : s.Finite) :
    ((Algebra.trdeg K (Algebra.adjoin K s)).toNat : Cardinal) =
      Algebra.trdeg K (Algebra.adjoin K s) :=
  Cardinal.cast_toNat_of_lt_aleph0 (trdeg_finite hs)

variable (K : IntermediateField ℂ Ω) (s : Set Ω)

lemma adj_le : Algebra.adjoin ℂ s ≤ (Algebra.adjoin K s).restrictScalars ℂ := by
  apply Algebra.adjoin_le
  intro a ha
  exact Algebra.subset_adjoin (R := K) ha

lemma trdeg_join (hk : Algebra.trdeg ℂ K = 1) :
    Algebra.trdeg ℂ ((Algebra.adjoin K s).restrictScalars ℂ) =
      1 + Algebra.trdeg K (Algebra.adjoin K s) := by
  change Algebra.trdeg ℂ (Algebra.adjoin K s) = _
  have := faithful ℂ K
  have := faithful K (Algebra.adjoin K s)
  rw [← trdeg_add_eq ℂ K (A := Algebra.adjoin K s), hk]

lemma loss_le_one (hk : Algebra.trdeg ℂ K = 1) (hs : s.Finite) :
    (Algebra.trdeg ℂ (Algebra.adjoin ℂ s)).toNat ≤
      1 + (Algebra.trdeg K (Algebra.adjoin K s)).toNat := by
  have h := trdeg_mono (adj_le K s)
  rw [trdeg_join K s hk] at h
  have hn := Cardinal.toNat_le_toNat h
    (Cardinal.add_lt_aleph0_iff.mpr ⟨by simp, trdeg_finite hs⟩)
  simpa [Cardinal.toNat_add (by simp : (1 : Cardinal) < ℵ₀) (trdeg_finite (K := K) hs)] using hn

lemma no_loss (hk : Algebra.trdeg ℂ K = 1) (hs : s.Finite)
    {t : Ω} (ht : t ∈ K) (ht' : Transcendental (Algebra.adjoin ℂ s) t) :
    (Algebra.trdeg ℂ (Algebra.adjoin ℂ s)).toNat ≤
      (Algebra.trdeg K (Algebra.adjoin K s)).toNat := by
  have h := trdeg_grows (adj_le K s)
    (show t ∈ (Algebra.adjoin K s).restrictScalars ℂ from
      (Algebra.adjoin K s).algebraMap_mem ⟨t,ht⟩) ht'
  rw [trdeg_join K s hk] at h
  have hn := Cardinal.toNat_le_toNat h
    (Cardinal.add_lt_aleph0_iff.mpr ⟨by simp, trdeg_finite hs⟩)
  rw [Cardinal.toNat_add (trdeg_finite hs) (by simp),
    Cardinal.toNat_add (by simp) (trdeg_finite hs), show (1 : Cardinal).toNat = 1 by simp] at hn
  omega

lemma dimension_after_cut (hk : Algebra.trdeg ℂ K = 1) (hs : s.Finite)
    {d : ℕ} (hd : Algebra.trdeg ℂ Ω = d) (hx : (Algebra.trdeg ℂ (Algebra.adjoin ℂ s)).toNat = d) :
    (Algebra.trdeg K (Algebra.adjoin K s)).toNat = d - 1 := by
  have hl := loss_le_one K s hk hs
  have hu := trdeg_le_of_injective ((Algebra.adjoin K s).restrictScalars ℂ).val
    (fun _ _ h => Subtype.ext h)
  rw [trdeg_join K s hk, hd] at hu
  have hn := Cardinal.toNat_le_toNat hu Cardinal.natCast_lt_aleph0
  rw [Cardinal.toNat_add (by simp) (trdeg_finite hs), show (1 : Cardinal).toNat = 1 by simp, Cardinal.toNat_natCast] at hn
  omega

lemma trdeg_empty : Algebra.trdeg ℂ (Algebra.adjoin ℂ (∅ : Set Ω)) = 0 := by
  rw [trdeg_eq_zero_iff, ← Subalgebra.isAlgebraic_iff, Algebra.isAlgebraic_adjoin_iff]
  simp

/-- One field of constants preserves any countable list of lower bounds below d. -/
theorem choose_field [IsAlgClosed Ω] {α ι : Type} [Finite α] [Countable ι]
    (p : α → Ω) (S : ι → Set Ω) (hs : ∀ i, (S i).Finite)
    {d : ℕ} (hd : 0 < d) (hp : (Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range p))).toNat = d) :
    ∃ K : IntermediateField ℂ Ω, IsAlgClosed K ∧ Algebra.trdeg ℂ K = 1 ∧
      ∀ i r, r < d → r ≤ (Algebra.trdeg ℂ (Algebra.adjoin ℂ (S i))).toNat →
        r ≤ (Algebra.trdeg K (Algebra.adjoin K (S i))).toNat := by
  let S' : Option ι → Set Ω := fun i => Option.elim i ∅ S
  obtain ⟨v,hv⟩ := exists_parameter p (fun i => Algebra.adjoin ℂ (S' i))
  have hp' : Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range p)) = d := by
    rw [← hp, trdeg_cast (Set.finite_range p)]
  have htv : Transcendental ℂ v := by
    have h0 := hv none (by
      change Algebra.trdeg ℂ (Algebra.adjoin ℂ (∅ : Set Ω)) < _
      rw [trdeg_empty, hp']
      exact_mod_cast hd)
    exact h0.restrictScalars (algebraMap ℂ (Algebra.adjoin ℂ (S' none))).injective
  obtain ⟨L,hL,h1,hvL⟩ := parameter_field htv
  refine ⟨L,hL,h1,fun i r hr hi => ?_⟩
  by_cases hl : Algebra.trdeg ℂ (Algebra.adjoin ℂ (S i)) <
      Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range p))
  · exact hi.trans (no_loss L (S i) h1 (hs i) hvL (hv (some i) hl))
  · have hge := Cardinal.toNat_le_toNat (le_of_not_gt hl) (trdeg_finite (hs i))
    have hbound := loss_le_one L (S i) h1 (hs i)
    omega

end Eac3.Cut

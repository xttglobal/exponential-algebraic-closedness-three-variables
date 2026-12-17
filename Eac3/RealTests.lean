/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealBand
import Eac3.LegUniform

/-!
# One strip for all coefficient tests of a projection

The additive tests are specified before choosing a branch of the
surface. After the branch is chosen, the strip direction may depend
on its centre. The strip width and all error bounds are uniform.
-/

namespace Eac3.RealCase
noncomputable section

open MvPolynomial Eac3.Leg

abbrev YSpace := Fin 2 → ℂ
abbrev ZSpace := Fin 3 → ℂ

def Patch (F : AddPoly) (H : Finset AddPoly) (Y : YSpace → ZSpace) (a : YSpace)
    (U : Set YSpace) (M ε : ℝ) : Prop :=
  a ∈ U ∧ (∀ y ∈ U, eval (Y y) F = 0) ∧ ∀ G ∈ H,
    eval (Y a) G ≠ 0 ∧ |logSize (eval (Y a) G)| ≤ M ∧
      ∀ y ∈ U, ‖eval (Y y) G - eval (Y a) G‖ ≤ ε * ‖eval (Y a) G‖

def Conditions (F : AddPoly) (S : Finset BasePoly) (Z : ZSpace → ZSpace)
    (β : ℂ) (U : Set ZSpace) (M C : ℝ) : Prop :=
  ∀ D ∈ S,
    (∀ w ∈ U, eval (base (Z w) (param β (w 0))) D ≠ 0 ↔ (active F D).Nonempty) ∧
    ((active F D).Nonempty →
    (∀ w ∈ U, w 0 = 0 → |logSize (eval (base (Z w) (param β (w 0))) D)| ≤ M + C) ∧
    ∀ u ∈ U, ∀ v ∈ U, |(u 0).re - (v 0).re| ≤ 1 →
      |logSize (eval (base (Z u) (param β (u 0))) D) -
        logSize (eval (base (Z v) (param β (v 0))) D)| ≤ C)

def domain (U : Set YSpace) (δ : ℝ) : Set ZSpace :=
  {w | Fin.tail w ∈ U ∧ w 0 ∈ band δ}

variable {F : AddPoly} {H : Finset AddPoly} {S : Finset BasePoly}
  {Y : YSpace → ZSpace} {a : YSpace} {U : Set YSpace} {M ε : ℝ}

lemma Patch.mono (h : Patch F H Y a U M ε) {H' : Finset AddPoly} (hs : H' ⊆ H)
    {ε' : ℝ} (he : ε ≤ ε') : Patch F H' Y a U M ε' := by
  refine ⟨h.1,h.2.1,fun G hG => ?_⟩
  obtain ⟨h1,h2,h3⟩ := h.2.2 G (hs hG)
  exact ⟨h1,h2,fun y hy => (h3 y hy).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))⟩

open Classical in
def collect (F : AddPoly) (S : Finset BasePoly) : Finset AddPoly :=
  S.biUnion fun D => (active F D).image (Leg.expand D).coeff

lemma collect_ok (F : AddPoly) (S : Finset BasePoly) : ∀ G ∈ collect F S, ¬ F ∣ G := by
  classical
  intro G hG
  obtain ⟨D,_,h⟩ := Finset.mem_biUnion.mp hG
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  exact mem_active.mp hi

def onBase (y : ZSpace) (D : BasePoly) := (Leg.expand D).map (eval y)

lemma onBase_eval (y : ZSpace) (D : BasePoly) (t : ℂ) :
    eval (base y t) D = (onBase y D).eval t := Leg.eval_expand y t D

lemma patch_bounds (h : Patch F (collect F S) Y a U M ε) {D : BasePoly} (hD : D ∈ S) :
    (onBase (Y a) D).support = active F D ∧
    (∀ i ∈ (onBase (Y a) D).support, |logSize ((onBase (Y a) D).coeff i)| ≤ M) ∧
    (∀ y ∈ U, Relative (onBase (Y a) D) (onBase (Y y) D) ε) := by
  classical
  have h1 (i) (hi : i ∈ active F D) := h.2.2 ((Leg.expand D).coeff i)
    (Finset.mem_biUnion.mpr ⟨D,hD,Finset.mem_image_of_mem _ hi⟩)
  have hs : (onBase (Y a) D).support = active F D := by
    ext i
    rw [Polynomial.mem_support_iff,onBase,Polynomial.coeff_map]
    exact ⟨fun hn => by_contra fun hi => hn (eval_inactive (h.2.1 a h.1) hi),
      fun hi => (h1 i hi).1⟩
  refine ⟨hs,?_,?_⟩
  · rw [hs]
    intro i hi
    rw [onBase,Polynomial.coeff_map]
    exact (h1 i hi).2.1
  intro y hy i
  rw [onBase,onBase,Polynomial.coeff_map,Polynomial.coeff_map]
  by_cases hi : i ∈ active F D
  · exact (h1 i hi).2.2 y hy
  rw [eval_inactive (h.2.1 y hy) hi,eval_inactive (h.2.1 a h.1) hi]
  simp

lemma inactive_zero {D : BasePoly} {y : ZSpace} (h : ¬ (active F D).Nonempty)
    (hy : eval y F = 0) : onBase y D = 0 := by
  ext i
  rw [onBase,Polynomial.coeff_map,Polynomial.coeff_zero]
  exact eval_inactive hy fun hi => h ⟨i,hi⟩

theorem strip_tests (F : AddPoly) (S : Finset BasePoly) :
    ∃ δ ε C : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < C ∧
      ∀ (Y : YSpace → ZSpace) (a : YSpace) (U : Set YSpace) (M : ℝ),
        Patch F (collect F S) Y a U M ε → ∃ β : ℂ, ‖β‖ = 1 ∧
        Conditions F S (Y ∘ Fin.tail) β (domain U δ) M C := by
  classical
  let N := ∑ D ∈ S, (Leg.expand D).natDegree
  obtain ⟨δ,ε,C,hδ,hε,hC,h⟩ := band_estimates N
  refine ⟨δ,ε,C,hδ,hε,hC,fun Y a U M hp => ?_⟩
  let roots := fun D => (onBase (Y a) D).roots.toFinset
  have hn (D) : (onBase (Y a) D).natDegree ≤ (Leg.expand D).natDegree :=
    Polynomial.natDegree_map_le
  have hcard : (S.biUnion roots).card ≤ N := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun D _ => ?_)
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hn D))
  obtain ⟨β,hβ,hs⟩ := h _ hcard
  refine ⟨β,hβ,fun D hD => ?_⟩
  by_cases hne : (active F D).Nonempty
  · obtain ⟨hsup,hm,hr⟩ := patch_bounds hp hD
    have hnz : onBase (Y a) D ≠ 0 := Polynomial.support_nonempty.mp (hsup.symm ▸ hne)
    have hn' := (hn D).trans (Finset.single_le_sum (f := fun D => (Leg.expand D).natDegree)
      (fun _ _ => Nat.zero_le _) hD)
    obtain ⟨h1,h2,h3⟩ := hs _ hnz hn' (fun z hz =>
      Finset.mem_biUnion.mpr ⟨D,hD,Multiset.mem_toFinset.mpr hz⟩)
    refine ⟨fun w hw => ?_,fun _ => ⟨?_,?_⟩⟩
    · rw [onBase_eval]
      exact iff_of_true (h1 _ hw.2 _ (hr _ hw.1)) hne
    · intro w hw hw0
      rw [hw0,onBase_eval]
      exact h2 M hm _ (hr _ hw.1)
    · intro u hu v hv huv
      rw [onBase_eval,onBase_eval]
      exact h3 _ hu.2 _ hv.2 huv _ (hr _ hu.1) _ (hr _ hv.1)
  · refine ⟨fun w hw => ?_,fun h => (hne h).elim⟩
    rw [onBase_eval,Function.comp_apply,inactive_zero hne (hp.2.1 _ hw.1),Polynomial.eval_zero]
    simp [hne]

end
end Eac3.RealCase

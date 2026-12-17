/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertSupport

/-!
# The aligned case reduces to one scalar exponential sum

The four base coordinates are x, y, z and t. Require t = exp x and
one equation in exp y and exp z. No torus fibre, lifting hypothesis
or normal crossings data enter the remaining assertion.
-/

open MvPolynomial

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

namespace Eac3.Inert
open Surface

abbrev BasePoint := SurfaceIndex → ℂ
abbrev Test := MvPolynomial SurfaceIndex ℂ

def addCoords (b : BasePoint) : Fin 3 → ℂ := fun i => b (.inl i)
def firstChar (b : BasePoint) : ℂ := b (.inr ())

noncomputable def sumAt (s : Finset Exponent) (a : s → Test) (b : BasePoint) : ℂ :=
  ∑ i : s, eval b (a i) *
    (Complex.exp (addCoords b 1) ^ i.val 0 * Complex.exp (addCoords b 2) ^ i.val 1)

/-- The two-dimensional base is restricted by one exponential equation.
The sum has a zero away from the bad set. Proved in InertIndependent. -/
def SumZero : Prop :=
  ∀ B : Set BasePoint, dimA (addCoords '' B) = 2 → (vanishingIdeal ℂ B).IsPrime →
    ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2 →
    (∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c) →
    (∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) →
    ∀ s : Finset Exponent, fullSupport s → ∀ a : s → Test,
      (∀ i, a i ∉ vanishingIdeal ℂ B) → ∀ D ∉ vanishingIdeal ℂ B,
      ∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B),
        eval b D ≠ 0 ∧ firstChar b = Complex.exp (addCoords b 0) ∧ sumAt s a b = 0

variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}

lemma proj_prime (hi : IsIrred V) : (vanishingIdeal ℂ (surfaceProj '' V)).IsPrime := by
  have := hi.2
  have he : vanishingIdeal ℂ (surfaceProj '' V) =
      RingHom.ker (aeval (R := ℂ) (tuple V)).toRingHom := by
    ext p
    exact proj_rel p
  rw [he]
  exact RingHom.ker_isPrime _

lemma proj_dim (hi : IsIrred V) (hF : DenseIn V F) (hm : Pi.single 0 1 ∈ Mv V hi) :
    ringKrullDim (Test ⧸ vanishingIdeal ℂ (surfaceProj '' V)) = 2 := by
  have := hi.2
  rw [dim_of_coordinate_relations _ (tuple V) (fun p => proj_rel p),trdeg_adjoin,
    Algebra.adjoin_range_eq_range_aeval]
  have hb := base_trdeg hi hF hm
  unfold base at hb
  rw [hb,Cardinal.toNat_ofNat]
  norm_num

lemma first_nonconstant (hc : IsClosedG V) (hi : IsIrred V) (hf : MulFree V) :
    ∀ c : ℂ, ¬ ∀ b ∈ surfaceProj '' V, firstChar b = c := by
  intro c h
  obtain ⟨x,hx⟩ := hi.1
  have hn : c ≠ 0 := (h (surfaceProj x) ⟨x,hx,rfl⟩) ▸ (hc.1 hx 0)
  apply hf (Pi.single 0 1) (by simp) c hn
  intro y hy
  have he : wc y 0 = c := h (surfaceProj y) ⟨y,hy,rfl⟩
  simpa [wpow,Fin.prod_univ_succ] using he

/-- Multiply the lifting test by a product of linear factors to exclude
any finite set of values of the first additive coordinate. -/
lemma solve_plane (h : SumZero) (hc : IsClosedG V) (hi : IsIrred V) (hf : Free V)
    (hd : dim V = 3) (hF : DenseIn V F)
    (hm : ∀ m, m ∈ Mv V hi ↔ ∃ t : ℤ, m = t • (Pi.single 0 1 : Fin 3 → ℤ)) :
    InfExp V := by
  classical
  have := hi.2
  have h0 := (hm (Pi.single 0 1)).mpr ⟨1,(one_smul ℤ _).symm⟩
  obtain ⟨P,D,hP,he,hD,hlift⟩ := plane_lift hc hi hd hF h0
  have hs := support_full hi hc.1 hm P hP he
  choose a ha using fun i : P.support => restrict_surjective V (P.coeff i.val)
  have hn (i : P.support) : a i ∉ vanishingIdeal ℂ (surfaceProj '' V) := by
    rw [proj_rel]
    intro hz
    apply mem_support_iff.mp i.property
    rw [← ha]
    exact Subtype.ext hz
  have hfree : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ,
      ¬ ∀ b ∈ surfaceProj '' V, dot m (addCoords b) = c := by
    intro m hm' c h'
    exact hf.1 m hm' c fun x hx => h' _ ⟨x,hx,rfl⟩
  have hdA : dimA (addCoords '' (surfaceProj '' V)) = 2 := by
    rw [Set.image_image]
    change dimA (zc '' V) = 2
    rw [dimA_eq_trdeg_Kf V,Kf,trdeg_adjoin,trdeg_z hi hF,Cardinal.toNat_ofNat]
    norm_num
  intro hfin
  obtain ⟨A,hA⟩ := (hfin.image (fun z => z 0)).exists_finset
  let Q := fun c : ℂ => (X (Sum.inl 0) - C c : Test)
  have hp := proj_prime hi
  have hQ : ∏ c ∈ A, Q c ∉ vanishingIdeal ℂ (surfaceProj '' V) := by
    intro hprod
    obtain ⟨c,_,hc'⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
    apply hfree (Pi.single 0 1) (by simp) c
    intro b hb
    simpa [Q, dot, Pi.single_apply, addCoords, sub_eq_zero] using
      mem_vanishingIdeal_iff.mp hc' b hb
  obtain ⟨b,hb,havoid,ht,hzero⟩ := h _ hdA hp (proj_dim hi hF h0) hfree
    (first_nonconstant hc hi hf.2) _ hs a hn _ (hp.mul_notMem hD hQ)
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at havoid
  obtain ⟨hDb,hoff⟩ := havoid
  obtain ⟨l,hl,hroot⟩ := hlift b hb hDb
  let z := addCoords b
  let w : Fin 2 → ℂ := fun i => Complex.exp (z i.succ)
  have hmke : complete b w = mk z (cexp z) := by
    funext j
    cases j with
    | inl j => rfl
    | inr j =>
      cases j using Fin.cases with
      | zero => exact ht
      | succ i => simp [complete,mk,cexp,w]
  suffices hz : ExpPt V z from
    hoff (z 0) ((hA _).mpr ⟨z,hz,rfl⟩) (by simp [Q,z,addCoords])
  rw [ExpPt,← hmke]
  apply hroot
  · rw [hmke]
    exact fun i => Complex.exp_ne_zero _
  rw [eval_pair]
  have hl' (i : P.support) : l (P.coeff i.val) = eval b (a i) := by
    rw [← ha i,← RingHom.comp_apply,hl]
  simp only [hl']
  exact hzero

end Eac3.Inert

namespace Eac3

theorem theoremT_of_sumZero (h : Inert.SumZero) : TheoremT := by
  intro V F hi _ _ hc hf _ hd hF _ _ _ hm
  exact Inert.solve_plane h hc hi hf hd hF hm

end Eac3

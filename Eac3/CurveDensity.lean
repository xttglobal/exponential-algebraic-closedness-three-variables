/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs
import EAC21.Main

/-!
# Exponential density over a curve

The external theorem is `EAC21.dense_transverse_points` from
ZiconMiyonowiki/model-theory-lean-EAC21 at f427906. Its points are pairs
and its polynomials put the multiplicative block first. Here the exchange
of blocks is made explicit on polynomial tests and on coordinate rings.
-/

open MvPolynomial
noncomputable section

namespace Eac3.Curve

variable {n : ℕ} {V : Set (Pt n)}

def pair (x : Pt n) : EAC21.Ambient (Fin n) := (zc x, wc x)

def base (V : Set (Pt n)) := EAC21.ZarClosure (zc '' V)

lemma swap_eval (x : Pt n) (P : Poly n) :
    EAC21.polyAt (rename Sum.swap P) (pair x) = eval x P := by
  unfold EAC21.polyAt
  rw [eval_rename]
  have h : EAC21.coords (pair x) ∘ Sum.swap = x := by
    funext i
    cases i <;> rfl
  rw [h]

lemma swap_ideal (V : Set (Pt n)) (P : Poly n) :
    P ∈ Iv V ↔ rename Sum.swap P ∈ vanishingIdeal ℂ (EAC21.coords '' (pair '' V)) := by
  simp only [Iv, EAC21.mem_poly_ideal, Set.forall_mem_image]
  exact forall₂_congr fun x _ => by rw [← swap_eval x P]; rfl

lemma pair_prime (hi : IsIrred V) :
    (vanishingIdeal ℂ (EAC21.coords '' (pair '' V))).IsPrime := by
  exact (EAC21.prime_change (rename Sum.swap).toRingHom
    (rename_surjective _ (Equiv.sumComm (Fin n) (Fin n)).surjective) (swap_ideal V)).mpr hi.2

lemma pair_dim (V : Set (Pt n)) : EAC21.pointDim (pair '' V) = dim V := by
  exact (ringKrullDim_eq_of_ringEquiv (EAC21.quotientChange (rename Sum.swap).toRingHom
    (rename_surjective _ (Equiv.sumComm (Fin n) (Fin n)).surjective) (swap_ideal V))).symm

lemma mem_pair (z w : Fin n → ℂ) : (z,w) ∈ pair '' V ↔ mk z w ∈ V := by
  constructor
  · rintro ⟨x,hx,h⟩
    have h' : mk (zc x) (wc x) = x := by funext i; cases i <;> rfl
    have ha : zc x = z := congrArg Prod.fst h
    have hb : wc x = w := congrArg Prod.snd h
    rwa [← ha, ← hb, h']
  · exact fun h => ⟨mk z w,h,rfl⟩

lemma pair_closed (h : IsClosedG V) :
    EAC21.ClosedIn (pair '' V) (base V ×ˢ EAC21.torus (Fin n)) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨EAC21.subset_zarClosure _ ⟨x,hx,rfl⟩,h.1 hx⟩
  rintro ⟨z,w⟩ ⟨_,hw⟩ hall
  apply (mem_pair z w).mpr
  apply h.2 _ hw
  intro P hP
  rw [← swap_eval]
  apply hall
  rintro _ ⟨x,hx,rfl⟩
  rw [swap_eval]
  exact EAC21.mem_poly_ideal.mp hP _ hx

lemma pair_dominates (V : Set (Pt n)) : EAC21.Dominates (base V) (pair '' V) := by
  unfold EAC21.Dominates
  rw [Set.image_image]
  exact Set.Subset.rfl

lemma base_ideal (V : Set (Pt n)) : vanishingIdeal ℂ (base V) = vanishingIdeal ℂ (zc '' V) :=
  EAC21.ideal_zarClosure _

lemma base_prime (hi : IsIrred V) : (vanishingIdeal ℂ (base V)).IsPrime := by
  rw [base_ideal]
  have he : vanishingIdeal ℂ (zc '' V) =
      (Iv V).comap (rename (Sum.inl : Fin n → Fin n ⊕ Fin n)) := by
    ext f
    simp only [Ideal.mem_comap, Iv, EAC21.mem_poly_ideal, Set.forall_mem_image]
    refine forall₂_congr fun x _ => ?_
    rw [eval_rename]
    rfl
  rw [he]
  have := hi.2
  exact Ideal.comap_isPrime _ _

lemma base_dim (V : Set (Pt n)) :
    ringKrullDim (EAC21.BaseRing (base V)) = dimA (zc '' V) := by
  unfold EAC21.BaseRing dimA
  rw [base_ideal]

lemma base_locally_closed (V : Set (Pt n)) : EAC21.LocallyClosed (base V) := by
  have he : EAC21.ZarClosure (base V) = base V := EAC21.zarClosure_idem _
  unfold EAC21.LocallyClosed EAC21.RelativeClosed
  rw [he, Set.sdiff_self]
  simp [EAC21.ZarClosure, vanishingIdeal_empty, zeroLocus_top]

lemma base_free (ha : AddFree V) : EAC21.AddFree (base V) := by
  intro m hm c
  by_contra! he
  apply ha m hm c
  intro x hx
  exact he _ (EAC21.subset_zarClosure _ ⟨x,hx,rfl⟩)

lemma pair_free (hc : IsClosedG V) (hi : IsIrred V) (hf : MulFree V) :
    EAC21.MulFree (pair '' V) := by
  intro m hm c
  by_cases h : c = 0
  · obtain ⟨x,hx⟩ := hi.1
    refine ⟨pair x,⟨x,hx,rfl⟩,?_⟩
    rw [h]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hc.1 hx i)
  by_contra! he
  exact hf m hm c h fun x hx => he _ ⟨x,hx,rfl⟩

/-- In the free case, a polynomial which is not identically zero on the
variety can be avoided by an exponential point. -/
theorem test (hc : IsClosedG V) (hi : IsIrred V) (ha : AddFree V) (hm : MulFree V)
    (hd : 0 < dimA (zc '' V)) (hdim : dimA (zc '' V) + n ≤ dim V + 1)
    (P : Poly n) (hP : P ∉ Iv V) :
    ∃ z, ExpPt V z ∧ eval (mk z (cexp z)) P ≠ 0 := by
  have hpos := (base_dim V).symm ▸ hd
  have he : ringKrullDim (EAC21.BaseRing (base V)) + Fintype.card (Fin n) ≤
      EAC21.pointDim (pair '' V) + 1 := by
    rw [base_dim, Fintype.card_fin, pair_dim]
    exact hdim
  have h := EAC21.dense_transverse_points (base_locally_closed V)
    (EAC21.irreduciblePoints_iff.mpr (base_prime hi)) hpos (base_free ha)
    (pair_closed hc) (EAC21.irreduciblePoints_iff.mpr (pair_prime hi))
    (pair_dominates V) (pair_free hc hi hm) he 1 (fun _ => one_ne_zero)
  have hp : ∃ p ∈ pair '' V, EAC21.polyAt (rename Sum.swap P) p ≠ 0 := by
    by_contra! hall
    exact hP (EAC21.mem_poly_ideal.mpr fun x hx => (swap_eval x P) ▸ hall _ ⟨x,hx,rfl⟩)
  obtain ⟨_,⟨z,rfl,hz⟩,hne⟩ := (EAC21.zariskiDense_iff h.1).mp h _ hp
  have hgraph : EAC21.graph (EAC21.expMap 1) z = pair (mk z (cexp z)) := by
    apply Prod.ext
    · rfl
    funext i
    exact one_mul _
  have hmem := hz.mem
  rw [hgraph] at hmem hne
  rw [swap_eval] at hne
  exact ⟨z,(mem_pair _ _).mp hmem,hne⟩

/-- A coordinate difference gives a polynomial vanishing on a specified
base point while remaining nonzero on the irreducible variety. -/
theorem coord_not_mem (ha : AddFree V) (i : Fin n) (c : ℂ) :
    X (Sum.inl i) - C c ∉ Iv V := by
  intro h
  apply ha (Pi.single i 1) (fun he => by have := congrFun he i; simp at this) c
  intro x hx
  have he := EAC21.mem_poly_ideal.mp h x hx
  rw [map_sub, eval_X, eval_C, sub_eq_zero] at he
  simp [dot, Pi.single_apply, zc, he]

/-- Remove the specified proper closed subset and any finite list of
additional base points by multiplying polynomial tests. -/
theorem infinite_off (hc : IsClosedG V) (hi : IsIrred V) (ha : AddFree V) (hm : MulFree V)
    (hd : 0 < dimA (zc '' V)) (hdim : dimA (zc '' V) + n ≤ dim V + 1)
    (i : Fin n) {S : Set (Pt n)} (hs : IsClosedG S) (hproper : ¬ V ⊆ S) :
    {z | ExpPt V z ∧ mk z (cexp z) ∉ S}.Infinite := by
  classical
  have := hi.2
  have hsep : ∃ P ∈ Iv S, P ∉ Iv V := by
    by_contra! he
    exact hproper fun x hx => hs.2 _ (hc.1 hx) fun P hP =>
      EAC21.mem_poly_ideal.mp (he P hP) x hx
  obtain ⟨P,hS,hP⟩ := hsep
  intro hfin
  obtain ⟨s,hs'⟩ := hfin.exists_finset
  let Q : (Fin n → ℂ) → Poly n := fun z => X (Sum.inl i) - C (z i)
  have hQ : ∏ z ∈ s, Q z ∉ Iv V := by
    intro h
    obtain ⟨z,_,hz⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact coord_not_mem ha i (z i) hz
  obtain ⟨z,hz,hne⟩ := test hc hi ha hm hd hdim _ (hi.2.mul_notMem hP hQ)
  rw [map_mul, map_prod] at hne
  have hnot : mk z (cexp z) ∉ S := by
    intro h
    exact hne (by rw [EAC21.mem_poly_ideal.mp hS _ h, zero_mul])
  have hz' := (hs' z).mpr ⟨hz,hnot⟩
  apply hne
  rw [Finset.prod_eq_zero hz' (by simp [Q, mk]),mul_zero]

end Eac3.Curve

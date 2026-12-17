/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceGraph
import Eac3.ConeRootBound

/-!
# The bounded analytic section over a free character

Only finitely many polynomials need to be controlled on the parameter
domain. The set of these polynomials depends on the variety alone.
-/

open MvPolynomial Set

namespace Eac3

open Surface

theorem surface_section {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}
    (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∉ Mv V hi) :
    ∃ S : Finset (MvPolynomial SurfaceIndex ℂ),
      (∀ p ∈ S, p ∉ vanishingIdeal ℂ (surfaceProj '' V)) ∧
      ∀ (U : Set (Fin 2 → ℂ)), IsOpen U → Convex ℝ U → U.Nonempty →
        ∀ (b : (Fin 2 → ℂ) → SurfaceIndex → ℂ),
        (∀ i, AnalyticOnNhd ℂ (fun z => b z i) U) →
        (∀ z ∈ U, eval (fun i => b z (.inl i)) F = 0) →
        (∀ z ∈ U, ∀ p ∈ S, eval (b z) p ≠ 0) →
        ∃ G : (Fin 2 → ℂ) → Fin 2 → ℂ, (∀ z ∈ U, DifferentiableAt ℂ G z) ∧
          (∀ z ∈ U, mk (fun i => b z (.inl i)) (Fin.cons (b z (.inr ())) (cexp (G z))) ∈ V) ∧
          ∀ z ∈ U, ∀ Q : ℝ, 1 ≤ Q →
            (∀ p ∈ S, 1 ≤ Q * ‖eval (b z) p‖ ∧ ‖eval (b z) p‖ ≤ Q) →
            ∀ i, |(G z i).re| ≤ Real.log (Q^2+1) := by
  classical
  obtain ⟨D,hD,himg⟩ := proj_surj hc hi
  choose P Δ d hΔ hrel hg using fun i : Fin 2 => sep_coord hc hi hd hF hm i.succ
  let J := vanishingIdeal ℂ (surfaceProj '' V)
  let L := Finset.univ.biUnion (fun i => (P i).support.image (P i).coeff)
  let S := insert D ((Finset.univ.image Δ) ∪ L.filter (fun p => p ∉ J))
  have hS : ∀ p ∈ S, p ∉ J := by
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_union,Finset.mem_image,Finset.mem_filter] at hp
    rcases hp with rfl | ⟨i,-,rfl⟩ | ⟨-,hp⟩
    · exact hD
    · exact hΔ i
    · exact hp
  refine ⟨S,hS,?_⟩
  intro U ho hcv hne b hb hF' hn
  have hZ (z) (hz : z ∈ U) := proj_locus hi hF hm (hF' z hz)
  have hu (z) (hz : z ∈ U) := himg _ (hZ z hz) (hn z hz D (Finset.mem_insert_self _ _))
  have hr (z) (hz : z ∈ U) (i) := hg i _ (hZ z hz)
    (hn z hz (Δ i) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem Δ (Finset.mem_univ _)))))
  obtain ⟨G,hG,hsec⟩ := graph_log hc ho hcv hne b hb hu P d (fun x hx i => hrel i x hx) hr
  refine ⟨G,hG,hsec,?_⟩
  intro z hz Q hQ hbound i
  have hroot := hrel i _ (hsec z hz)
  rw [proj_complete] at hroot
  have hroot' : ((P i).map (eval (b z))).IsRoot (Complex.exp (G z i)) := by
    simpa only [complete,wc,mk,Sum.elim_inr,Fin.cons_succ,cexp] using hroot
  suffices h : |(G z i).re| ≤ (Real.log (Q^2+1) + (0 : ℕ)) * (1 + Real.log 1) by simpa using h
  apply Cone.root_log hQ le_rfl (hr z hz i).2.1 _ hroot'
  intro j
  rw [Polynomial.coeff_map]
  intro hj
  have hnJ : (P i).coeff j ∉ J := by
    intro h
    exact hj (by simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp (hZ z hz) _ h)
  have hmem : (P i).coeff j ∈ L := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
    Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr
      (fun he => hj (by rw [he,map_zero])))⟩
  have hin : (P i).coeff j ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem,hnJ⟩))
  simpa using hbound _ hin

end Eac3

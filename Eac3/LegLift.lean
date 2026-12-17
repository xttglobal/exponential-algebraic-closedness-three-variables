/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegGraph
import Eac3.LegSpecialization

/-!
# All roots of an auxiliary coordinate lift to the original variety

Use the graph of an arbitrary polynomial coordinate over the projection
to the additive surface and a transcendental character.  Above one
principal open, every root of its equation is realized on the variety.
-/

namespace Eac3.Leg

open MvPolynomial Eac3.Surface

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}

lemma tuple_algebraic (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∉ Mv V hi) :
    letI := hi.2
    let A := (aeval (R := ℂ) (tuple V)).range
    ∀ y : FF V, ∃ p : Polynomial A, p ≠ 0 ∧ p.eval₂ A.val.toRingHom y = 0 := by
  let _ := hi.2
  let A := (aeval (R := ℂ) (tuple V)).range
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  have hg : Function.Injective A.val.toRingHom := fun _ _ h => Subtype.ext h
  dsimp only
  intro y
  by_cases hy : y = 0
  · exact ⟨Polynomial.X, Polynomial.X_ne_zero, by rw [Polynomial.eval₂_X,hy]⟩
  obtain ⟨p,_,_,hp,hrel,_⟩ := Separate.relation_of_trdeg (n := 3) A.val hg
    (by simpa using trdeg_tuple hi hd hF hm) (Separate.trdeg_FF (V := V) (by simpa using hd)) hy
  exact ⟨p,fun h => by simp [h] at hp,hrel⟩

theorem all_roots_lift (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi) (Y : Poly 3) :
    ∃ (P : Polynomial (MvPolynomial SurfaceIndex ℂ)) (D : MvPolynomial SurfaceIndex ℂ) (k : ℕ),
      D ∉ vanishingIdeal ℂ (surfaceProj '' V) ∧ 0 < k ∧
      (∀ x ∈ V, (P.map (eval (surfaceProj x))).IsRoot (eval x Y)) ∧
      ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ (surfaceProj '' V)), eval b D ≠ 0 →
        (P.map (eval b)).natDegree = k ∧
        ∀ u, (P.map (eval b)).IsRoot u → ∃ x ∈ V, surfaceProj x = b ∧ eval x Y = u := by
  let _ := hi.2
  let g := aeval (R := ℂ) (tuple V)
  let A := g.range
  let f : MvPolynomial SurfaceIndex ℂ →+* A := g.rangeRestrict.toRingHom
  have hf : Function.Surjective f := g.rangeRestrict_surjective
  have hg : Function.Injective A.val.toRingHom := fun _ _ h => Subtype.ext h
  let E := optionEquivLeft ℂ SurfaceIndex
  let Q := fun q => (E q).map f
  have mem (q) : q ∈ vanishingIdeal ℂ (graph Y '' V) ↔
      (Q q).eval₂ A.val.toRingHom (value V Y) = 0 := by
    rw [graph_relation]
    unfold Q
    rw [Polynomial.eval₂_map]
    rfl
  obtain ⟨Δ,hΔ,hopen⟩ := graph_open hc hi Y
  have hΔ' := mt (mem Δ).mpr hΔ
  obtain ⟨p,d,hd',hp,hrel,hreg⟩ :=
    all_roots_open hg (tuple_algebraic hi hd hF hm) (Q Δ) hΔ'
  obtain ⟨P,hP⟩ := Polynomial.map_surjective f hf p
  obtain ⟨D,hD⟩ := hf d
  refine ⟨P,D,p.natDegree,?_,hp,(relation_iff Y P).mp ?_,?_⟩
  · rw [proj_rel]
    intro h
    exact hd' (hD ▸ (show f D = 0 from Subtype.ext h))
  · rw [← hP,Polynomial.eval₂_map] at hrel
    exact hrel
  intro b hb hDb
  obtain ⟨l,hl⟩ := eval_base b hb
  have hld : l d ≠ 0 := by rw [← hD,← RingHom.comp_apply,show l.comp f = _ from hl]; exact hDb
  have hmap : P.map (eval b) = p.map l := by
    rw [← hP,Polynomial.map_map,show l.comp f = _ from hl]
  obtain ⟨hdeg,hroots⟩ := hreg l hld
  refine ⟨hmap ▸ hdeg,fun u hu => ?_⟩
  rw [hmap,Polynomial.IsRoot.def,Polynomial.eval_map] at hu
  obtain ⟨hgood,hall⟩ := hroots u hu
  let y := fun i : Option SurfaceIndex => i.elim u b
  have hev (q) : eval y q = (Q q).eval₂ l u := by
    unfold y Q
    rw [optionEquivLeft_elim_eval,Polynomial.eval_map,Polynomial.eval₂_map,
      show l.comp f = _ from hl]
  have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ (graph Y '' V)) := by
    apply mem_zeroLocus_iff.mpr
    intro q hq
    rw [aeval_eq_eval,hev]
    exact hall _ ((mem q).mp hq)
  obtain ⟨x,hx,hxy⟩ := hopen y hy (by rw [hev]; exact hgood)
  exact ⟨x,hx,funext fun i => congrFun hxy (some i),congrFun hxy none⟩

end Eac3.Leg

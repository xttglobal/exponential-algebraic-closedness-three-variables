/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertGeneric
import Eac3.InertSimple
import Eac3.CurveImage

/-!
# Every specialized root occurs above the plane

Project the graph of a polynomial function G to the coordinates x,t,G.
Its image contains an open subset of the closure. The least-degree
equation and one extra nonvanishing condition make every specialized
root lie in that subset. For nonzero G, another equation with nonzero
constant term excludes all zeros of G over a principal open.
-/

open MvPolynomial Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {B : Set BasePoint}

def xtGraph (G : Test) (b : BasePoint) : Option (Fin 2) → ℂ :=
  fun i => i.elim (eval b G) (xt b)

lemma xt_graph_image (hp : (vanishingIdeal ℂ B).IsPrime) (G : Test) :
    ∃ D ∉ vanishingIdeal ℂ (xtGraph G '' B),
      ∀ y ∈ zeroLocus ℂ (vanishingIdeal ℂ (xtGraph G '' B)), eval y D ≠ 0 →
        ∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), xtGraph G b = y := by
  let p : Option (Fin 2) → Test := fun i => i.elim G (fun j => X (xtIndex j))
  have hg : (fun b : BasePoint => fun i => eval b (p i)) = xtGraph G := by
    funext b i
    cases i with
    | none => rfl
    | some j =>
      change eval b (X (xtIndex j)) = xt b j
      rw [eval_X]
      exact congrFun (xt_eq b) j
  have him := dense_open_image hp p 1 (Ideal.IsPrime.one_notMem hp)
  dsimp only at him
  rw [hg] at him
  obtain ⟨D,hD,h⟩ := him
  refine ⟨D,hD,fun y hy hn => ?_⟩
  obtain ⟨b,hb,_,he⟩ := h y hy hn
  exact ⟨b,hb,(congrFun hg b).symm.trans he⟩

lemma xt_graph_ideal [(vanishingIdeal ℂ B).IsPrime] (G : Test)
    (q : MvPolynomial (Option (Fin 2)) ℂ) :
    q ∈ vanishingIdeal ℂ (xtGraph G '' B) ↔
      (optionEquivLeft ℂ (Fin 2) q).eval₂ (xtHom B).toRingHom (xtValue B G) = 0 := by
  rw [xt_eval_rel,mem_vanishingIdeal_iff,Set.forall_mem_image]
  refine forall₂_congr fun b _ => ?_
  rw [aeval_eq_eval]
  unfold xtGraph
  rw [optionEquivLeft_elim_eval]
  rfl

theorem xt_relation (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) (G : Test) :
    ∃ (P : Polynomial XTPoly) (D : XTPoly), D ≠ 0 ∧ 0 < P.natDegree ∧
      (∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), (P.map (eval (xt b))).IsRoot (eval b G)) ∧
      ∀ p, eval p D ≠ 0 → (P.map (eval p)).natDegree = P.natDegree ∧
        (P.map (eval p)).Separable ∧ ∀ u, (P.map (eval p)).IsRoot u →
          ∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), xt b = p ∧ eval b G = u := by
  obtain ⟨Δ,hΔ,himg⟩ := xt_graph_image hp G
  obtain ⟨P,D,hD,hp',hrel,hreg⟩ := simple_all_roots (xtHom_injective he) (xtField_alg hd he)
    (optionEquivLeft ℂ (Fin 2) Δ) (mt (xt_graph_ideal G Δ).mpr hΔ)
  refine ⟨P,D,hD,hp',xt_rel_closure ((xt_eval_rel G P).mp hrel),fun p h => ?_⟩
  obtain ⟨hdeg,hsep,hroots⟩ := hreg (eval p) h
  refine ⟨hdeg,hsep,fun u hu => ?_⟩
  rw [Polynomial.IsRoot.def,Polynomial.eval_map] at hu
  obtain ⟨hgood,hall⟩ := hroots u hu
  let y := fun i : Option (Fin 2) => i.elim u p
  have hev (q) : eval y q = (optionEquivLeft ℂ (Fin 2) q).eval₂ (eval p) u := by
    unfold y
    rw [optionEquivLeft_elim_eval,Polynomial.eval_map]
  have hy : y ∈ zeroLocus ℂ (vanishingIdeal ℂ (xtGraph G '' B)) := by
    apply mem_zeroLocus_iff.mpr
    intro q hq
    rw [aeval_eq_eval,hev]
    exact hall _ ((xt_graph_ideal G q).mp hq)
  obtain ⟨b,hb,heq⟩ := himg y hy (by rw [hev]; exact hgood)
  exact ⟨b,hb,funext fun i => congrFun heq (some i),congrFun heq none⟩

theorem xt_exclude (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) {G : Test} (hG : G ∉ vanishingIdeal ℂ B) :
    ∃ D : XTPoly, D ≠ 0 ∧ ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B),
      eval (xt b) D ≠ 0 → eval b G ≠ 0 := by
  have hn : xtValue B G ≠ 0 := mt (xtValue_eq G).mp hG
  obtain ⟨P,D,hD,_,hrel,hreg⟩ := Separate.relation_of_trdeg (n := 2) (xtHom B)
    (xtHom_injective he) (by simp [XTPoly]) (xtField_trdeg hd) hn
  refine ⟨D,hD,fun b hb h hzero => ?_⟩
  have hz := xt_rel_closure ((xt_eval_rel G P).mp hrel) b hb
  rw [hzero,Polynomial.IsRoot.def,← Polynomial.coeff_zero_eq_eval_zero] at hz
  exact (hreg (eval (xt b)) h).2.2.2 hz

end Eac3.Inert

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertLine

/-!
# A coefficient ratio with exponential growth

At least one of the two additive coordinates needs t in its algebraic
equation. Some ratio of its coefficients must therefore grow along one
of three kinds of path, approaching a finite pole or one of the two
real ends. Every root of the selected equation lifts to the surface
outside one proper exceptional set in the plane.
-/

open MvPolynomial Set Filter
namespace Eac3.Inert

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

theorem xt_growth {B : Set BasePoint} (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) (ha : dimA (addCoords '' B) = 2) :
    ∃ (G : Test) (P : Polynomial XTPoly) (D : XTPoly), D ≠ 0 ∧ 0 < P.natDegree ∧
      (∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), (P.map (eval (xt b))).IsRoot (eval b G)) ∧
      (∀ p, eval p D ≠ 0 → (P.map (eval p)).natDegree = P.natDegree ∧
        (P.map (eval p)).Separable ∧ ∀ u, (P.map (eval p)).IsRoot u →
          ∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), xt b = p ∧ eval b G = u) ∧
      (G = X (.inl 1) ∨ G = X (.inl 2)) ∧
      ∃ (i : ℕ) (x : ℂ → ℂ) (c : ℝ), i < P.natDegree ∧
        (x = id ∨ x = (fun z => -z) ∨ ∃ x₀, x = fun z => x₀ + Complex.exp (-z)) ∧
        0 < c ∧ ∀ᶠ u : ℝ in atTop,
          Real.exp (c*u) * ‖eval (expPair (x u)) P.leadingCoeff‖ ≤
            ‖eval (expPair (x u)) (P.coeff i)‖ := by
  choose P D hD hpos hrel hreg using fun k : Fin 3 => xt_relation hp hd he (X (.inl k))
  have h : ∃ k : Fin 3, k ≠ 0 ∧ ∃ i < (P k).natDegree,
      Fast (expandT ((P k).coeff i)) (expandT (P k).leadingCoeff) := by
    by_contra! hslow
    have hline : dimA (addCoords '' B) ≤ 1 := by
      apply additive_line he
      intro k hk
      have hn : P k ≠ 0 := fun h0 => (hpos k).ne' (by rw [h0,Polynomial.natDegree_zero])
      have hg := (xt_eval_rel (B := B) (X (.inl k)) (P k)).mpr
        (fun b hb => hrel k b (mem_zeroLocus_iff.mpr (fun _ h => mem_vanishingIdeal_iff.mp h b hb)))
      exact ⟨_,topCoeffs_ne hn,descend_relation (xtHom_injective he) hn hg (hslow k hk)⟩
    rw [ha] at hline
    norm_num at hline
  obtain ⟨k,hk,i,hi,x,c,hx,hc,hg⟩ := h
  refine ⟨_,_,_,hD k,hpos k,hrel k,hreg k,?_,i,x,c,hi,hx,hc,?_⟩
  · fin_cases k
    · exact (hk rfl).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  simpa only [evalT_expandT] using hg

end Eac3.Inert

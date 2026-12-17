/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.FunctionDimension

/-!
# Freedom of the last torus coordinate

A transcendental element can be replaced by an arbitrary value in every
polynomial equation over the smaller field. Apply this first at the generic
point, then specialize the resulting polynomial identity on the entire variety.
-/

open MvPolynomial

namespace Eac3

lemma vary_transcendental {ι K E : Type} [Field K] [Field E] [Algebra K E]
    (B : IntermediateField K E) (u : ι → E) (j : ι)
    (h : Transcendental B (u j)) (hB : ∀ i, i ≠ j → u i ∈ B)
    (p : MvPolynomial ι K) (hp : aeval u p = 0)
    (v : ι → E) (hv : ∀ i, i ≠ j → v i = u i) : aeval v p = 0 := by
  classical
  let w : ι → Polynomial B := fun i =>
    if hi : i = j then Polynomial.X else Polynomial.C ⟨u i, hB i hi⟩
  let P := aeval w p
  have hs (a : ι → E) (ha : ∀ i, i ≠ j → a i = u i) :
      Polynomial.aeval (a j) P = aeval a p := by
    let f : Polynomial B →ₐ[K] E := (Polynomial.aeval (a j)).restrictScalars K
    change (f.comp (aeval w)) p = _
    rw [comp_aeval]
    have he : (fun i => f (w i)) = a := by
      funext i
      change Polynomial.aeval (a j) (w i) = a i
      by_cases hi : i = j
      · subst i
        simp [w]
      · simp only [w, dite_eq_right hi, Polynomial.aeval_C, ha i hi]
        rfl
    rw [he]
  have hzero := transcendental_iff.mp h P ((hs u (fun _ _ => rfl)).trans hp)
  rw [← hs v hv, hzero, map_zero]

lemma third_transcendental {V : Set (Pt 3)} [(Iv V).IsPrime]
    (hn : ¬ ∀ i, wpowF V (Pi.single i 1) ∈ Lf V)
    (h0 : wF V 0 ∈ Lf V) (h1 : wF V 1 ∈ Lf V) :
    Transcendental (Lf V) (wF V 2) := by
  apply Transcendental.algebraicClosure
  intro ha
  apply hn
  intro i
  rw [wpowF_single]
  fin_cases i
  · exact h0
  · exact h1
  · exact mem_algebraicClosure_iff.mpr ha

/-- The third torus coordinate can be multiplied by any nonzero constant. -/
theorem hInvariance3 : HInvariance3 := by
  intro V F hV hd hi h0 h1 x hx t ht
  have := hi.2
  change wpowF V (Pi.single 0 1) ∈ Lf V at h0
  change wpowF V (Pi.single 1 1) ∈ Lf V at h1
  rw [wpowF_single] at h0 h1
  have hn := third_transcendental (dimNotAlg3 V F hV hd hi) h0 h1
  let j : Fin 3 ⊕ Fin 3 := .inr 2
  let u := Cut.genericTuple V
  let B := (Lf V).restrictScalars ℂ
  have hB : ∀ i, i ≠ j → u i ∈ B := by
    rintro (i | i) h
    · exact zF_mem_Lf V i
    · fin_cases i
      · exact h0
      · exact h1
      · exact False.elim (h rfl)
  apply hV.closed.2
  · intro i
    simp only [wc_mk]
    split
    · exact mul_ne_zero (hV.closed.1 hx i) ht
    · exact hV.closed.1 hx i
  intro p hp
  let s : Fin 3 ⊕ Fin 3 → Poly 3 := fun i => if i = j then X i * C t else X i
  have hm : bind₁ s p ∈ Iv V := by
    rw [generic_eval, aeval_bind₁]
    refine vary_transcendental B u j hn hB p ((generic_eval V p).mp hp) _ ?_
    intro i hij
    simp [s, hij, u]
  have he : (fun i => aeval x (s i)) =
      mk (zc x) (fun i => if i = 2 then wc x i * t else wc x i) := by
    funext i
    cases i with
    | inl i => simp [s, j, mk, wc, zc]
    | inr i => by_cases h : i = 2 <;> simp [s, j, mk, wc, h]
  have h := mem_vanishingIdeal_iff.mp hm x hx
  rw [aeval_bind₁, he, aeval_eq_eval] at h
  exact h

end Eac3

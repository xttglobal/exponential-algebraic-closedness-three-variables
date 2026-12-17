/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertEquation
import Eac3.LineMonomials

/-!
# The exponent pairs span the plane

No nonzero character in the last two coordinates can be algebraic over
the additive field. All coefficients are in its relative algebraic closure.
Consequently every nonzero fibre equation has noncollinear support.
-/

open MvPolynomial

set_option maxHeartbeats 900000

namespace Eac3.Inert

open Surface

variable {V : Set (Pt 3)}

def fullSupport (s : Finset Exponent) : Prop :=
  ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 →
    ∃ i j : s, ((i.val 0 : ℤ) - j.val 0) * b ≠ ((i.val 1 : ℤ) - j.val 1) * a

lemma eval_pair {A L : Type} [CommRing A] [CommRing L] (g : A →+* L)
    (w : Fin 2 → L) (P : MvPolynomial (Fin 2) A) :
    eval₂Hom g w P = ∑ i : P.support, g (P.coeff i.val) * (w 0 ^ i.val 0 * w 1 ^ i.val 1) := by
  change eval₂ g w P = _
  rw [eval₂_eq]
  conv_rhs =>
    change ∑ i ∈ P.support.attach, g (P.coeff i.val) * (w 0 ^ i.val 0 * w 1 ^ i.val 1)
  rw [Finset.sum_attach P.support (fun i => g (P.coeff i) * (w 0 ^ i 0 * w 1 ^ i 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := Finsupp.prod_fintype i (fun j k => w j ^ k) (by simp)
  rw [Fin.prod_univ_two] at he
  exact congrArg (g (P.coeff i) * ·) he

lemma base_le_Lf (hi : IsIrred V) (hm : Pi.single 0 1 ∈ Mv V hi) :
    letI := hi.2
    base V ≤ ((Lf V).restrictScalars ℂ).toSubalgebra := by
  have := hi.2
  change wpowF V (Pi.single 0 1) ∈ Lf V at hm
  rw [wpowF_single] at hm
  unfold base
  rw [← Algebra.adjoin_range_eq_range_aeval]
  apply Algebra.adjoin_le
  rintro _ ⟨i|i,rfl⟩
  · exact zF_mem_Lf V i
  · exact hm

lemma tail_transcendental (hi : IsIrred V)
    (hm : ∀ m, m ∈ Mv V hi ↔ ∃ t : ℤ, m = t • (Pi.single 0 1 : Fin 3 → ℤ))
    (a b : ℤ) (hne : a ≠ 0 ∨ b ≠ 0) :
    letI := hi.2
    Transcendental (Lf V) (wF V 1 ^ a * wF V 2 ^ b) := by
  have := hi.2
  apply Transcendental.algebraicClosure
  intro ha
  have hmem : ![0,a,b] ∈ Mv V hi := by
    change wpowF V ![0,a,b] ∈ Lf V
    simpa [wpowF, Fin.prod_univ_succ, Lf] using (mem_algebraicClosure_iff.mpr ha)
  obtain ⟨t,ht⟩ := (hm _).mp hmem
  have ha0 := congrFun ht 1
  have hb0 := congrFun ht 2
  simp at ha0 hb0
  exact hne.elim (fun h => h ha0) (fun h => h hb0)

theorem support_full (hi : IsIrred V) (ht : V ⊆ torus 3)
    (hm : ∀ m, m ∈ Mv V hi ↔ ∃ t : ℤ, m = t • (Pi.single 0 1 : Fin 3 → ℤ)) :
    letI := hi.2
    ∀ P : MvPolynomial (Fin 2) (base V), P ≠ 0 → fibreMap V P = 0 → fullSupport P.support := by
  have := hi.2
  intro P hp he
  have h0 := (hm (Pi.single 0 1)).mpr ⟨1,(one_smul ℤ _).symm⟩
  have hsub := base_le_Lf hi h0
  let c : P.support → Lf V := fun i => ⟨(P.coeff i.val).val,hsub (P.coeff i.val).property⟩
  have hc : ∀ i, c i ≠ 0 := by
    intro i h
    apply mem_support_iff.mp i.property
    exact Subtype.ext (congrArg (fun y : Lf V => (y : FF V)) h)
  have hs : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
  apply monomial_line P.support hs c hc (wF_ne_zero V hi.1 ht 1)
    (wF_ne_zero V hi.1 ht 2) (tail_transcendental hi hm)
  rw [fibreMap,eval_pair] at he
  exact he

end Eac3.Inert

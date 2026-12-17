/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceHomogeneous
import Eac3.FunctionDimension

/-!
# Rational factors in normal coordinates

A primitive character outside the algebraic character lattice can be
made the first coordinate.  Its torus coordinate is then transcendental
over the additive field, and the transformed top form is divisible by
the first variable. The character rank and the avoidance of rational
additive hyperplanes are unchanged.
-/

namespace Eac3.Surface

open Eac3.Normal MvPolynomial
open scoped Matrix

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} {V : Set (Pt n)}

lemma h2_act (hBA : B * A = 1) {F : MvPolynomial (Fin n) ℂ}
    (h2 : ∀ m, m ≠ 0 → H2m F m) :
    ∀ m, m ≠ 0 → H2m (pull B F) m := by
  intro m hm c hc
  apply h2 _ (vecMul_ne_zero hBA hm) c
  intro z hz
  rw [← dot_vecMul]
  apply hc
  change eval _ (pull B F) = 0
  rw [eval_pull]
  simpa only [dot_mul, hBA, dot_one] using (show eval z F = 0 from hz)

lemma hv_act (hBA : B * A = 1) (hi : IsIrred V) (ht : V ⊆ torus n)
    (hj : IsIrred (act A '' V)) : hv (act A '' V) hj = hv V hi := by
  let _ := hi.2
  let _ := hj.2
  let S := MVsub hj.1 (act_torus A ht)
  let T := MVsub hi.1 ht
  have hAB := mul_eq_one_comm.mp hBA
  let e : S ≃ₗ[ℤ] T := {
    toFun := fun x => ⟨x.val ᵥ* A, (MV_act hBA hi ht hj x).mp x.property⟩
    invFun := fun y => ⟨y.val ᵥ* B, (MV_act hBA hi ht hj _).mpr (by
      rw [Matrix.vecMul_vecMul,hBA,Matrix.vecMul_one]
      exact y.property)⟩
    left_inv := by
      intro x
      apply Subtype.ext
      exact (Matrix.vecMul_vecMul x.val A B).trans (by rw [hAB,Matrix.vecMul_one])
    right_inv := by
      intro y
      apply Subtype.ext
      exact (Matrix.vecMul_vecMul y.val B A).trans (by rw [hBA,Matrix.vecMul_one])
    map_add' := fun x y => Subtype.ext (Matrix.add_vecMul A x.val y.val)
    map_smul' := fun t x => Subtype.ext (Matrix.smul_vecMul t x.val A)
  }
  unfold hv hV
  rw [span_MV hi.1 ht, span_MV hj.1 (act_torus A ht), e.finrank_eq]

lemma coordinate_transcendental (hi : IsIrred V) (i : Fin n) :
    Pi.single i 1 ∉ Mv V hi ↔ Transcendental (@Kf n V hi.2) (wF V i) := by
  let _ := hi.2
  change wpowF V (Pi.single i 1) ∉ algebraicClosure (Kf V) (FF V) ↔ _
  rw [wpowF_single, mem_algebraicClosure_iff]
  rfl

lemma rational_normal_form {V : Set (Pt 3)} {F q : MvPolynomial (Fin 3) ℂ}
    (hi : IsIrred V) (hc : IsClosedG V) (hd : dim V = 3) (hF : DenseIn V F)
    (h2 : ∀ m, m ≠ 0 → H2m F m) (hq : q ∣ topForm F)
    (hn : ∀ m ∈ Mv V hi, m ≠ 0 → ¬ Associated q (linForm m))
    {m : Fin 3 → ℤ} (hm : m ≠ 0) (ha : Associated q (linForm m)) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧
      IsClosedG (act A '' V) ∧ ∃ hj : IsIrred (act A '' V),
      dim (act A '' V) = 3 ∧ DenseIn (act A '' V) (pull B F) ∧
      (∀ u, u ≠ 0 → H2m (pull B F) u) ∧ hv (act A '' V) hj = hv V hi ∧
      X 0 ∣ topForm (pull B F) ∧
      Transcendental (@Kf 3 (act A '' V) hj.2) (wF (act A '' V) 0) := by
  obtain ⟨p,hp,hmp⟩ := primitive_direction hm
  have hqp := ha.trans hmp
  have hp0 := primitive_ne_zero hp
  have hpn : p ∉ Mv V hi := fun h => hn p h hp0 hqp
  obtain ⟨A,B,hBA,hA⟩ := row_of_primitive p hp
  have hj := irred_act A hi hc.1
  refine ⟨A,B,hBA,closed_act hBA hc,hj,(dim_act hBA hi hc.1).trans hd,
    denseIn_act hBA hF,h2_act hBA h2,hv_act hBA hi hc.1 hj,?_,?_⟩
  · have h : linForm (A 0) ∣ topForm F := by
      rw [hA]
      exact hqp.symm.dvd.trans hq
    have h' := map_dvd (pull B) h
    rwa [topForm_pull hBA, ← show pull B (linForm (A 0)) = X 0 by
      rw [← pull_X, pull_inv (mul_eq_one_comm.mp hBA)]]
  · rw [← coordinate_transcendental hj 0, MV_single_act hBA hi hc.1 hj, hA]
    exact hpn

end Eac3.Surface

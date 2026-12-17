/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Change

/-!
# Freeness and rotundity under unimodular changes of coordinates
-/

open MvPolynomial

namespace Eac3

variable {n : ℕ}

lemma dot_vecMul (m : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℂ) :
    dot m (fun i => dot (A i) z) = dot (Matrix.vecMul m A) z := by
  simp only [dot, Matrix.vecMul, dotProduct, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma wpow_vecMul (m : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) :
    wpow m (fun i => wpow (A i) w) = wpow (Matrix.vecMul m A) w := by
  simp only [wpow, Matrix.vecMul, dotProduct]
  simp_rw [prod_zpow', ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [prod_zpow_sum _ (hw j)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma vecMul_ne_zero {A B : Matrix (Fin n) (Fin n) ℤ} (hBA : B * A = 1) {m : Fin n → ℤ} (hm : m ≠ 0) :
    Matrix.vecMul m A ≠ 0 := by
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  intro h
  apply hm
  have : Matrix.vecMul (Matrix.vecMul m A) B = m := by
    rw [Matrix.vecMul_vecMul, hAB, Matrix.vecMul_one]
  rw [← this, h, Matrix.zero_vecMul]

/-- Freeness survives `φ_A`. -/
lemma free_act {A B : Matrix (Fin n) (Fin n) ℤ} (hBA : B * A = 1) {V : Set (Pt n)} (hT : V ⊆ torus n)
    (hV : Free V) : Free (act A '' V) := by
  refine ⟨?_, ?_⟩
  · intro m hm c hc
    apply hV.1 _ (vecMul_ne_zero hBA hm) c
    intro x hx
    have := hc (act A x) ⟨x, hx, rfl⟩
    simpa [act, dot_vecMul] using this
  · intro m hm c hc0 hc
    apply hV.2 _ (vecMul_ne_zero hBA hm) c hc0
    intro x hx
    have := hc (act A x) ⟨x, hx, rfl⟩
    simp only [act, wc_mk] at this
    rwa [wpow_vecMul _ _ _ (hT hx)] at this

lemma rk_mul {M A B : Matrix (Fin n) (Fin n) ℤ} (hBA : B * A = 1) : rk (M * A) = rk M := by
  unfold rk
  have hmul : ∀ P Q : Matrix (Fin n) (Fin n) ℤ,
      (P * Q).map (Int.cast : ℤ → ℚ) = P.map Int.cast * Q.map Int.cast := fun P Q =>
    (Matrix.map_mul (f := Int.castRingHom ℚ) : _)
  rw [hmul]
  have hinv : B.map (Int.cast : ℤ → ℚ) * A.map Int.cast = 1 := by
    rw [← hmul, hBA]; exact Matrix.map_one _ (by simp) (by simp)
  exact Matrix.rank_mul_eq_left_of_isUnit_det _ _ (Matrix.isUnit_det_of_left_inverse hinv)

/-- Rotundity survives `φ_A`. -/
lemma rotund_act {A B : Matrix (Fin n) (Fin n) ℤ} (hBA : B * A = 1) {V : Set (Pt n)} (hT : V ⊆ torus n)
    (hV : Rotund V) : Rotund (act A '' V) := by
  intro M
  have himg : act M '' (act A '' V) = act (M * A) '' V := by
    rw [Set.image_image]
    exact Set.image_congr fun x hx => act_act M A x (hT hx)
  rw [himg, ← rk_mul (M := M) hBA]
  exact hV (M * A)

/-- `φ_A(V) ⊆ Gⁿ`. -/
lemma act_torus (A : Matrix (Fin n) (Fin n) ℤ) {V : Set (Pt n)} (hT : V ⊆ torus n) :
    act A '' V ⊆ torus n := by
  rintro _ ⟨x, hx, rfl⟩ i
  simp only [act, wc_mk, wpow]
  exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hT hx j)

end Eac3

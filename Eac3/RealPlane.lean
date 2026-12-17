/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealFunctional

/-!
# Preserving sides of rational planes

For two independent integral rows, a single determinant test controls
the side of their span. Cramer's rule then supplies the coefficients
of a vector in that span.
-/

noncomputable section
namespace Eac3.RealCase

private lemma in_plane (p q z : Fin 3 → ℝ) (i j k : Fin 3)
    (hall : ∀ l, l = i ∨ l = j ∨ l = k)
    (hd : p i * q j - p j * q i ≠ 0)
    (h : (p i * q j - p j * q i) * z k + (q i * p k - p i * q k) * z j +
      (p j * q k - q j * p k) * z i = 0) :
    ∃ u v : ℝ, ∀ l, z l = u * p l + v * q l := by
  refine ⟨(z i * q j - z j * q i) / (p i * q j - p j * q i),
    (p i * z j - p j * z i) / (p i * q j - p j * q i),fun l => ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hd]
  rcases hall l with rfl|rfl|rfl
  · ring
  · ring
  · linear_combination h

lemma plane_test (p q : Fin 3 → ℤ) (hpq : ∃ i j, p i * q j ≠ p j * q i)
    (x : Fin 3 → ℝ) :
    ∃ t : ℝ, ∀ (f : ℝ →ₗ[ℚ] ℚ) (s : ℝ), t = s * (f t : ℝ) →
      ∃ u v : ℝ, ∀ l, x l = s * (f (x l) : ℝ) + u * p l + v * q l := by
  obtain ⟨i,j,hij⟩ := hpq
  have hne : i ≠ j := by rintro rfl; exact hij rfl
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, ∀ l, l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> fin_cases j <;> first | decide | contradiction
  let A := p i * q j - p j * q i
  let B := q i * p k - p i * q k
  let C := p j * q k - q j * p k
  refine ⟨A • x k + B • x j + C • x i,fun f s h => ?_⟩
  let z (l) := x l - s * (f (x l) : ℝ)
  have hd : (p i : ℝ) * q j - p j * q i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have he : (A : ℝ) * z k + (B : ℝ) * z j + (C : ℝ) * z i = 0 := by
    simp only [map_add,map_zsmul] at h
    simp only [zsmul_eq_mul,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast] at h
    unfold z
    linear_combination h
  simp only [A,B,C,Int.cast_sub,Int.cast_mul] at he
  obtain ⟨u,v,hu⟩ :=
    in_plane (fun l => (p l : ℝ)) (fun l => (q l : ℝ)) z i j k hk hd he
  refine ⟨u,v,fun l => ?_⟩
  rw [add_assoc,← hu]
  simp [z]

end Eac3.RealCase

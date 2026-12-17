/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepFree

/-!
# Exponential points in the projected base with polynomial exclusions

On adjoining two free characters the codimension of a torus fibre is
at most one. The density theorem of EAC21 then permits any polynomial
test in all six coordinates which does not vanish identically.
-/

open MvPolynomial

set_option maxHeartbeats 600000

namespace Eac3.Inert

open Surface

variable {B : Set BasePoint}

lemma cylinder_dim (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) :
    IsIrred (cylinder B) ∧ dim (cylinder B) = 4 := by
  obtain ⟨e⟩ := cylinder_ring hp ht
  obtain ⟨_,⟨b,hb,rfl⟩,hn⟩ := (first_infinite hp ht).nonempty
  refine ⟨⟨⟨_,mem_cylinder hb hn (w := 1) (fun _ => one_ne_zero)⟩,
    (Ideal.Quotient.isDomain_iff_prime _).mp (Function.Injective.isDomain e e.injective)⟩,?_⟩
  rw [dim,e.ringKrullDim,ringKrullDim_of_isNoetherianRing_of_finite,hd,
    Nat.card_eq_fintype_card,Fintype.card_fin]
  norm_num

lemma cylinder_projection_dim (hi : IsIrred (cylinder B))
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2) :
    dimA (zc '' cylinder B) ≤ 2 := by
  let I := vanishingIdeal ℂ (zc '' cylinder B)
  have hp : I.IsPrime := vI_zc_prime hi
  have hn : I ≠ ⊥ := by
    intro hne
    let f : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] Test := rename Sum.inl
    have he : (vanishingIdeal ℂ B).comap f = ⊥ := by
      apply eq_bot_iff.mpr
      intro P hP
      rw [← hne]
      apply EAC21.mem_poly_ideal.mpr
      rintro _ ⟨x,hx,rfl⟩
      have hh := mem_zeroLocus_iff.mp hx.2 (f P) hP
      rw [aeval_eq_eval] at hh
      unfold f at hh
      rw [eval_rename] at hh
      exact hh
    have hl := dim_le_of_dense_coordinates _ f he
    rw [hd] at hl
    norm_num at hl
  exact dim_quotient_le (a := 1) (b := 2) I
    (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hn)) rfl

theorem projection_exp_test (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c)
    (Q : MvPolynomial (Fin 2) Test) (hQ : ∃ i, Q.coeff i ∉ vanishingIdeal ℂ B) :
    ∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), firstChar b = Complex.exp (addCoords b 0) ∧
      eval₂Hom (eval b) (fun i : Fin 2 => Complex.exp (addCoords b i.succ)) Q ≠ 0 := by
  obtain ⟨hi,h4⟩ := cylinder_dim hp hd ht
  have hf := cylinder_add_free hp ha ht
  have hm := cylinder_mul_free hp ht
  have hd' : dimA (zc '' cylinder B) + (↑(3:ℕ) : WithBot ℕ∞) ≤ dim (cylinder B) + 1 := by
    rw [h4]
    exact (add_le_add_left (cylinder_projection_dim hi hd) _).trans (by norm_num)
  obtain ⟨P,rfl⟩ := separate_surjective Q
  obtain ⟨i,hn⟩ := hQ
  have hP : P ∉ Iv (cylinder B) := fun h => hn ((cylinder_ideal hp ht P).mp h i)
  obtain ⟨z,hz,hP'⟩ := Curve.test (cylinder_closed B) hi hf hm
    (Curve.positive_dim hi hf 0) hd' P hP
  let x := mk z (cexp z)
  refine ⟨surfaceProj x,hz.2,rfl,?_⟩
  have he := eval_complete (surfaceProj x) (fun i => wc x i.succ) P
  rw [complete_proj,eval_map] at he
  exact fun h => hP' (he.symm.trans h)

end Eac3.Inert

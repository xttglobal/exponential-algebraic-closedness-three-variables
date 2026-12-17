/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegDirection
import Eac3.LegProfile

/-!
# Rational shears of an additive surface
-/

namespace Eac3.Leg
noncomputable section

open MvPolynomial

def shift (b c : ℚ) (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![z 0,z 1 + b * z 0,z 2 + c * z 0]

def shear (b c : ℚ) : AddPoly →ₐ[ℂ] AddPoly :=
  aeval ![X 0,X 1 + C (b : ℂ) * X 0,X 2 + C (c : ℂ) * X 0]

variable (b c : ℚ)

lemma eval_shear (z : Fin 3 → ℂ) (q : AddPoly) :
    eval z (shear b c q) = eval (shift b c z) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [shear]
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | mul_X _ i h =>
    rw [map_mul,map_mul,map_mul,h,eval_X]
    fin_cases i <;> simp [shear,shift]

lemma shear_inv (q : AddPoly) : shear (-b) (-c) (shear b c q) = q := by
  apply MvPolynomial.funext
  intro z
  rw [eval_shear,eval_shear]
  have he : shift b c (shift (-b) (-c) z) = z := by
    funext i
    fin_cases i <;> simp [shift]
  rw [he]

def shearEquiv : AddPoly ≃ₐ[ℂ] AddPoly := AlgEquiv.ofAlgHom (shear b c) (shear (-b) (-c))
  (by apply DFunLike.ext; intro q; change shear b c (shear (-b) (-c) q) = q; simpa only [neg_neg] using shear_inv (-b) (-c) q)
  (by apply DFunLike.ext; intro q; exact shear_inv b c q)

lemma shear_irreducible {q : AddPoly} (hq : Irreducible q) : Irreducible (shear b c q) :=
  (MulEquiv.irreducible_iff (x := q) (shearEquiv b c)).mpr hq

lemma shear_avoids {F G : AddPoly} (h : ¬ F ∣ G) : ¬ shear b c F ∣ shear b c G := by
  intro he
  have hs := map_dvd (shear (-b) (-c)) he
  rw [shear_inv,shear_inv] at hs
  exact h hs

lemma shear_homogeneous {q : AddPoly} {d : ℕ} (hh : q.IsHomogeneous d) :
    (shear b c q).IsHomogeneous d := by
  have h (i : Fin 3) :
      (![X 0,X 1 + C (b : ℂ) * X 0,X 2 + C (c : ℂ) * X 0] i : AddPoly).IsHomogeneous 1 := by
    fin_cases i
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).add ((isHomogeneous_X _ _).C_mul _)
    · exact (isHomogeneous_X _ _).add ((isHomogeneous_X _ _).C_mul _)
  simpa only [shear,one_mul] using hh.aeval _ h

lemma shear_component (j : ℕ) (f : AddPoly) :
    homogeneousComponent j (shear b c f) = shear b c (homogeneousComponent j f) := by
  have hp (i : ℕ) :
      homogeneousComponent j (shear b c (homogeneousComponent i f)) =
        shear b c (homogeneousComponent j (homogeneousComponent i f)) := by
    have h : (homogeneousComponent i f).IsHomogeneous i := homogeneousComponent_mem i f
    rw [homogeneousComponent_of_mem (shear_homogeneous b c h), homogeneousComponent_of_mem h]
    split <;> simp
  rw [← sum_homogeneousComponent f]
  simp only [map_sum,hp]

lemma degree_shear_le (f : AddPoly) : (shear b c f).totalDegree ≤ f.totalDegree := by
  by_cases hz : shear b c f = 0
  · simp [hz]
  by_contra! h
  apply topForm_ne_zero hz
  rw [topForm,shear_component,homogeneousComponent_eq_zero _ _ h,map_zero]

lemma topForm_shear (f : AddPoly) : topForm (shear b c f) = shear b c (topForm f) := by
  have h := degree_shear_le (-b) (-c) (shear b c f)
  rw [shear_inv] at h
  rw [topForm,le_antisymm (degree_shear_le b c f) h,shear_component,topForm]

lemma shear_sparse {q : AddPoly} (hs : SparseReal q) : SparseReal (shear b c q) := by
  obtain ⟨A,hA,h⟩ := hs
  refine ⟨shear b c A,shear_avoids _ _ hA,?_⟩
  intro x hx he
  rw [eval_shear] at he ⊢
  refine h _ ?_ he
  intro i
  fin_cases i <;> simp [shift,hx,Complex.mul_im]

end
end Eac3.Leg

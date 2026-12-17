/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegShear
import Eac3.LegChain

/-!
# One character transverse to every subsequent shear
-/

namespace Eac3.Leg

open MvPolynomial Eac3.Normal Surface

variable {V : Set (Pt 3)} {F q : AddPoly} {A B : Matrix (Fin 3) (Fin 3) ℤ}

lemma pull_sparse (hBA : B * A = 1) (hs : SparseReal q) : SparseReal (pull B q) := by
  obtain ⟨D,hD,hs⟩ := hs
  refine ⟨pull B D,?_,?_⟩
  · intro h
    have he := map_dvd (pull A) h
    rw [pull_inv hBA,pull_inv hBA] at he
    exact hD he
  intro x hx hq
  rw [eval_pull] at hq ⊢
  exact hs _ (fun i => by simp [dot,Complex.im_sum,Complex.mul_im,hx]) hq

lemma pull_sparse_iff (hBA : B * A = 1) : SparseReal (pull B q) ↔ SparseReal q := by
  refine ⟨fun h => ?_,pull_sparse hBA⟩
  have hh := pull_sparse (mul_eq_one_comm.mp hBA) h
  rwa [pull_inv hBA] at hh

lemma shear_deriv (b c : ℚ) : ∀ i, pderiv 0 (shear b c (X i)) = C ((![1,b,c] i : ℚ) : ℂ) := by
  intro i
  fin_cases i <;> simp [shear]

lemma pull_injective (hBA : B * A = 1) : Function.Injective (pull B) :=
  Function.LeftInverse.injective (show Function.LeftInverse (pull A) (pull B) from pull_inv hBA)

lemma pull_irreducible (hBA : B * A = 1) (hq : Irreducible q) : Irreducible (pull B q) := by
  let e := AlgEquiv.ofAlgHom (pull B) (pull A)
    (by apply DFunLike.ext; intro p; exact pull_inv (mul_eq_one_comm.mp hBA) p)
    (by apply DFunLike.ext; intro p; exact pull_inv hBA p)
  exact (MulEquiv.irreducible_iff (x := q) e).mpr hq

lemma shear_transverse (hBA : B * A = 1) {d : ℚ} (hd : d ≠ 0)
    {f : AddPoly →ₗ[ℚ] ℚ} (hf : ∀ i, f (pderiv i q) = d * A 0 i) (b c : ℚ) :
    0 < (shear b c (pull B q)).degreeOf 0 := by
  let φ := (shear b c).comp (pull B)
  let r := fun i => ∑ j, (B i j : ℚ) * ![1,b,c] j
  have he (i) : pderiv 0 (φ (X i)) = C (r i : ℂ) := by
    rw [show φ (X i) = shear b c (pull B (X i)) from rfl,pull_X]
    exact linear_derivative (shear_deriv b c) (B i)
  have hinj : Function.Injective φ := (shearEquiv b c).injective.comp (pull_injective hBA)
  have hp : φ (linForm (A 0)) = X 0 := by
    unfold φ
    rw [AlgHom.comp_apply,← pull_X,pull_inv (mul_eq_one_comm.mp hBA)]
    simp [shear]
  exact degree_of_transverse he hinj hp hd hf

theorem normal_change (hi : IsIrred V) (hc : IsClosedG V) (hd : dim V = 3)
    (hF : DenseIn V F) (hh : 2 ≤ hv V hi) (hq : Irreducible q) (hdvd : q ∣ topForm F)
    (hn : ∀ m ∈ Mv V hi, m ≠ 0 → ¬ Associated q (linForm m)) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧ IsClosedG (act A '' V) ∧
      ∃ hj : IsIrred (act A '' V), dim (act A '' V) = 3 ∧ DenseIn (act A '' V) (pull B F) ∧
        Pi.single 0 1 ∉ Mv (act A '' V) hj ∧ Irreducible (pull B q) ∧
        pull B q ∣ topForm (pull B F) ∧ (SparseReal (pull B q) ↔ SparseReal q) ∧
        ∀ b c : ℚ, 0 < (shear b c (pull B q)).degreeOf 0 := by
  obtain ⟨p,d,f,hp,hp',hd',hf⟩ := normal_character hi hc.1 hh hq
    (homogeneous_factor hF.1 hdvd) hn
  obtain ⟨A,B,hBA,hA⟩ := row_of_primitive p hp
  have hj := irred_act A hi hc.1
  refine ⟨A,B,hBA,closed_act hBA hc,hj,(dim_act hBA hi hc.1).trans hd,denseIn_act hBA hF,
    ?_,pull_irreducible hBA hq,?_,pull_sparse_iff hBA,?_⟩
  · rwa [MV_single_act hBA hi hc.1 hj,hA]
  · rw [topForm_pull hBA]
    exact map_dvd _ hdvd
  · rw [← hA] at hf
    exact shear_transverse hBA hd' hf

end Eac3.Leg

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ProjectionCases

/-!
# Linear substitution in the equation of the additive projection

Under the change of coordinates with matrix A, the equation is pulled back by
the inverse matrix.  The substitution preserves each homogeneous summand.
-/

namespace Eac3.Normal

open MvPolynomial

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}

noncomputable def pull (A : Matrix (Fin n) (Fin n) ℤ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval (fun i => linForm (A i))

lemma pull_X (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    pull A (X i) = linForm (A i) := aeval_X _ i

lemma pull_C (A : Matrix (Fin n) (Fin n) ℤ) (c : ℂ) :
    pull A (C c) = C c := aeval_C _ c

lemma eval_pull (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℂ)
    (f : MvPolynomial (Fin n) ℂ) :
    eval z (pull A f) = eval (fun i => dot (A i) z) f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [pull_C, eval_C, eval_C]
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h => rw [map_mul, map_mul, map_mul, h, pull_X, eval_linForm, eval_X]

lemma pull_inv (hBA : B * A = 1) (f : MvPolynomial (Fin n) ℂ) :
    pull A (pull B f) = f := by
  apply MvPolynomial.funext
  intro z
  rw [eval_pull, eval_pull]
  simp only [dot_mul, hBA, dot_one]

lemma denseIn_act {V : Set (Pt n)} {F : MvPolynomial (Fin n) ℂ}
    (hBA : B * A = 1) (hF : DenseIn V F) :
    DenseIn (act A '' V) (pull B F) := by
  have hAB := mul_eq_one_comm.mp hBA
  let e := AlgEquiv.ofAlgHom (pull B) (pull A)
    (by apply DFunLike.ext; intro f; exact pull_inv hAB f)
    (by apply DFunLike.ext; intro f; exact pull_inv hBA f)
  refine ⟨(MulEquiv.irreducible_iff (x := F) e).mpr hF.1, ?_⟩
  have hm (p : MvPolynomial (Fin n) ℂ) :
      p ∈ vanishingIdeal ℂ (zc '' (act A '' V)) ↔
      pull A p ∈ vanishingIdeal ℂ (zc '' V) := by
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, aeval_eq_eval, eval_pull]
    rfl
  ext p
  rw [hm, hF.2, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  constructor
  · intro hp
    have h := map_dvd (pull B) hp
    rwa [pull_inv hAB] at h
  · intro hp
    have h := map_dvd (pull A) hp
    rwa [pull_inv hBA] at h

lemma homogeneous_pull (A : Matrix (Fin n) (Fin n) ℤ) {f : MvPolynomial (Fin n) ℂ}
    {j : ℕ} (hf : f.IsHomogeneous j) : (pull A f).IsHomogeneous j := by
  have hl (i : Fin n) : (linForm (A i)).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun r _ => (isHomogeneous_X _ _).C_mul _
  simpa only [pull, one_mul] using hf.aeval _ hl

lemma pull_component (A : Matrix (Fin n) (Fin n) ℤ) (j : ℕ)
    (f : MvPolynomial (Fin n) ℂ) :
    homogeneousComponent j (pull A f) = pull A (homogeneousComponent j f) := by
  have hp (i : ℕ) :
      homogeneousComponent j (pull A (homogeneousComponent i f)) =
        pull A (homogeneousComponent j (homogeneousComponent i f)) := by
    have h : (homogeneousComponent i f).IsHomogeneous i := homogeneousComponent_mem i f
    rw [homogeneousComponent_of_mem (homogeneous_pull A h), homogeneousComponent_of_mem h]
    split <;> simp
  rw [← sum_homogeneousComponent f]
  simp only [map_sum, hp]

private lemma totalDegree_pull_le (A : Matrix (Fin n) (Fin n) ℤ)
    (f : MvPolynomial (Fin n) ℂ) : (pull A f).totalDegree ≤ f.totalDegree := by
  by_cases hz : pull A f = 0
  · simp [hz]
  by_contra! h
  apply topForm_ne_zero hz
  rw [topForm, pull_component, homogeneousComponent_eq_zero _ _ h, map_zero]

lemma topForm_pull (hBA : B * A = 1) (f : MvPolynomial (Fin n) ℂ) :
    topForm (pull B f) = pull B (topForm f) := by
  have h := totalDegree_pull_le A (pull B f)
  rw [pull_inv hBA] at h
  rw [topForm, le_antisymm (totalDegree_pull_le B f) h, pull_component, topForm]

lemma topForm_pull_power (hBA : B * A = 1) {f : MvPolynomial (Fin n) ℂ}
    {c : ℂ} {k : ℕ} {i : Fin n} (hf : topForm f = C c * linForm (A i) ^ k) :
    topForm (pull B f) = C c * X i ^ k := by
  rw [topForm_pull hBA, hf, map_mul, pull_C, map_pow, ← pull_X,
    pull_inv (mul_eq_one_comm.mp hBA)]

end Eac3.Normal

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertSplit
import Eac3.CurveCases

/-!
# The cylinder with two free torus coordinates

Adjoin the two unconstrained characters to the four-coordinate base.
The coordinate ring is a polynomial algebra in two variables over the
base ring. The nonzero restrictions remove no irreducible component.
-/

open Set MvPolynomial

set_option maxHeartbeats 600000

noncomputable section

namespace Eac3.Inert

open Surface

variable {B : Set BasePoint}

def cylinder (B : Set BasePoint) : Set (Pt 3) :=
  {x | x ∈ torus 3 ∧ surfaceProj x ∈ zeroLocus ℂ (vanishingIdeal ℂ B)}

lemma mem_cylinder {b : BasePoint} (hb : b ∈ B) (ht : firstChar b ≠ 0)
    {w : Fin 2 → ℂ} (hw : ∀ i, w i ≠ 0) : complete b w ∈ cylinder B := by
  refine ⟨fun i => ?_,?_⟩
  · cases i using Fin.cases with
    | zero => exact ht
    | succ i => simpa [complete,wc,mk] using hw i
  rw [proj_complete]
  exact EAC21.subset_zarClosure _ hb

lemma proj_eval (x : Pt 3) (Q : Test) : eval x (rename idx Q) = eval (surfaceProj x) Q := by
  have hi : x ∘ idx = surfaceProj x := by funext i; cases i <;> rfl
  rw [eval_rename,hi]

lemma cylinder_closed (B : Set BasePoint) : IsClosedG (cylinder B) := by
  refine ⟨fun _ h => h.1,fun x ht h => ⟨ht,?_⟩⟩
  intro Q hQ
  rw [aeval_eq_eval,← proj_eval]
  apply h
  apply EAC21.mem_poly_ideal.mpr
  intro y hy
  rw [proj_eval]
  simpa only [aeval_eq_eval] using (mem_zeroLocus_iff.mp hy.2) Q hQ

lemma separate_rename (Q : Test) : separate (rename idx Q) = C Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [separate]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,rename_X]
    cases i with
    | inl i => simp [separate,pack,idx]
    | inr i => simp [separate,pack,idx]

lemma separate_surjective : Function.Surjective separate := by
  intro Q
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨_,separate_rename c⟩
  | add p q hp hq =>
    obtain ⟨a,rfl⟩ := hp
    obtain ⟨b,rfl⟩ := hq
    exact ⟨a+b,map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨a,rfl⟩ := hp
    exact ⟨a * X (.inr i.succ),by simp [separate,pack]⟩

lemma eval_complete (b : BasePoint) (w : Fin 2 → ℂ) (q : Poly 3) :
    eval w (MvPolynomial.map (eval b) (separate q)) = eval (complete b w) q := by
  rw [eval_map]
  exact eval_separate (RingHom.id ℂ) b w q

lemma off_first (hp : (vanishingIdeal ℂ B).IsPrime)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) {P : Test}
    (h : ∀ b ∈ B, firstChar b ≠ 0 → eval b P = 0) : P ∈ vanishingIdeal ℂ B := by
  let t : Test := X (.inr ())
  have ht' : t ∉ vanishingIdeal ℂ B := fun h0 => ht 0 fun b hb => by
    simpa [t,firstChar] using EAC21.mem_poly_ideal.mp h0 b hb
  apply Or.resolve_left _ ht'
  apply hp.mem_or_mem
  apply EAC21.mem_poly_ideal.mpr
  intro b hb
  rw [map_mul,show eval b t = firstChar b from eval_X _,mul_eq_zero]
  exact or_iff_not_imp_left.mpr (h _ hb)

lemma infinite_nonzero : {z : ℂ | z ≠ 0}.Infinite :=
  (Set.finite_singleton (0 : ℂ)).infinite_compl

lemma cylinder_ideal (hp : (vanishingIdeal ℂ B).IsPrime)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) (q : Poly 3) :
    q ∈ Iv (cylinder B) ↔ ∀ i, (separate q).coeff i ∈ vanishingIdeal ℂ B := by
  constructor
  · intro h i
    apply off_first hp ht
    intro b hb ht
    have he : MvPolynomial.map (eval b) (separate q) = 0 := by
      apply MvPolynomial.funext_set (fun _ => {z : ℂ | z ≠ 0}) (fun _ => infinite_nonzero)
      intro w hw
      rw [map_zero,eval_complete]
      exact EAC21.mem_poly_ideal.mp h _ (mem_cylinder hb ht fun i => hw i trivial)
    simp [← coeff_map,he]
  · intro h
    apply EAC21.mem_poly_ideal.mpr
    intro x hx
    have he : MvPolynomial.map (eval (surfaceProj x)) (separate q) = 0 := by
      apply MvPolynomial.ext
      intro i
      rw [coeff_map]
      simp only [AddMonoidAlgebra.coeff_zero]
      simpa [aeval_eq_eval] using mem_zeroLocus_iff.mp hx.2 _ (h i)
    have hz := eval_complete (surfaceProj x) (fun i => wc x i.succ) q
    rwa [complete_proj,he,map_zero,eq_comm] at hz

lemma cylinder_ring (hp : (vanishingIdeal ℂ B).IsPrime)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) :
    Nonempty ((Poly 3 ⧸ Iv (cylinder B)) ≃+* MvPolynomial (Fin 2) (Test ⧸ vanishingIdeal ℂ B)) := by
  let f := (MvPolynomial.map (σ := Fin 2) (Ideal.Quotient.mk (vanishingIdeal ℂ B))).comp separate
  have he : Iv (cylinder B) = RingHom.ker f := by
    ext q
    rw [cylinder_ideal hp ht,RingHom.mem_ker]
    exact ⟨fun h => MvPolynomial.ext _ _ (fun i => by
      simp [f,coeff_map,Ideal.Quotient.eq_zero_iff_mem,h]),
      fun h i => by
        have he := congrArg (fun p : MvPolynomial (Fin 2) (Test ⧸ vanishingIdeal ℂ B) => p.coeff i) h
        simpa [f,coeff_map,Ideal.Quotient.eq_zero_iff_mem] using he⟩
  rw [he]
  exact ⟨RingHom.quotientKerEquivOfSurjective
    ((MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp separate_surjective)⟩

end Eac3.Inert

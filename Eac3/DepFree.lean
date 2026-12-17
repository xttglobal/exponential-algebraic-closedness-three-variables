/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepCylinder

/-!
# Both freeness conditions on the cylinder

The first character takes infinitely many nonzero values by primality.
The two spare characters can be varied independently.
-/

open MvPolynomial Set

namespace Eac3.Inert

open Surface

variable {B : Set BasePoint}

lemma first_infinite (hp : (vanishingIdeal ℂ B).IsPrime)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) :
    (firstChar '' B \ {0}).Infinite := by
  classical
  suffices (firstChar '' B).Infinite from this.sdiff (Set.finite_singleton _)
  intro h
  obtain ⟨s,hs⟩ := h.exists_finset
  let p := fun c : ℂ => (X (Sum.inr ()) - C c : Test)
  have hprod : (∏ c ∈ s, p c) ∈ vanishingIdeal ℂ B := by
    apply EAC21.mem_poly_ideal.mpr
    intro b hb
    rw [map_prod]
    exact Finset.prod_eq_zero ((hs _).mpr ⟨b,hb,rfl⟩) (by simp [p,firstChar])
  obtain ⟨c,_,hc⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
  apply ht c
  intro b hb
  simpa [p,firstChar,sub_eq_zero] using EAC21.mem_poly_ideal.mp hc b hb

lemma constant_power {S : Set ℂ} (hs : S.Infinite) (m : ℕ) (c : ℂ)
    (h : ∀ z ∈ S, z ^ m = c) : m = 0 := by
  have he : (Polynomial.X : Polynomial ℂ) ^ m = Polynomial.C c := by
    apply Polynomial.eq_of_infinite_eval_eq
    exact hs.mono fun z hz => by simpa using h z hz
  by_contra hm
  have h0 := congrArg (Polynomial.eval (0:ℂ)) he
  have h1 := congrArg (Polynomial.eval (1:ℂ)) he
  simp [zero_pow hm] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

lemma constant_zpower {S : Set ℂ} (hs : S.Infinite) (m : ℤ) (c : ℂ)
    (h : ∀ z ∈ S, z ^ m = c) : m = 0 := by
  cases m with
  | ofNat n =>
    have he := constant_power hs n c (fun z hz => by simpa using h z hz)
    simp [he]
  | negSucc n =>
    have he := constant_power hs (n+1) c⁻¹ fun z hz => by
      rw [← h z hz,zpow_negSucc,inv_inv]
    omega

set_option maxHeartbeats 700000 in
lemma cylinder_add_free (hp : (vanishingIdeal ℂ B).IsPrime)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) :
    AddFree (cylinder B) := by
  intro m hm c h
  let P : Test := rename (Sum.inl : Fin 3 → SurfaceIndex) (linForm m) - C c
  have he (b : BasePoint) : eval b P = 0 ↔ dot m (addCoords b) = c := by
    unfold P
    rw [map_sub,eval_C,sub_eq_zero,eval_rename,eval_linForm]
    rfl
  have hP : P ∈ vanishingIdeal ℂ B := off_first hp ht fun b hb hn =>
    (he b).mpr (h _ (mem_cylinder hb hn (w := 1) fun _ => one_ne_zero))
  exact ha m hm c fun b hb => (he b).mp (EAC21.mem_poly_ideal.mp hP b hb)

lemma cylinder_mul_free (hp : (vanishingIdeal ℂ B).IsPrime)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) :
    MulFree (cylinder B) := by
  intro m hm c _ h
  have h₀ : m 0 = 0 := by
    apply constant_zpower (first_infinite hp ht) _ c
    rintro _ ⟨⟨b,hb,rfl⟩,hn⟩
    have he := h _ (mem_cylinder hb hn (w := 1) fun _ => one_ne_zero)
    simpa [firstChar,wpow,wc,complete,mk,Fin.prod_univ_succ] using he
  obtain ⟨_,⟨b,hb,rfl⟩,hn⟩ := (first_infinite hp ht).nonempty
  have h₁ : m 1 = 0 := by
    apply constant_zpower infinite_nonzero _ c
    intro z hz
    have he := h _ (mem_cylinder hb hn (w := ![z,1]) (by
      intro i; fin_cases i; exact hz; exact one_ne_zero))
    simpa [wpow,wc,complete,mk,Fin.prod_univ_succ,h₀] using he
  have h₂ : m 2 = 0 := by
    apply constant_zpower infinite_nonzero _ c
    intro z hz
    have he := h _ (mem_cylinder hb hn (w := ![1,z]) (by
      intro i; fin_cases i; exact one_ne_zero; exact hz))
    simpa [wpow,wc,complete,mk,Fin.prod_univ_succ,h₀] using he
  apply hm
  funext i
  fin_cases i <;> assumption

end Eac3.Inert

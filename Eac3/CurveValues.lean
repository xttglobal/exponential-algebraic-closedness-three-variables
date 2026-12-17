/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CurveCases
import Eac3.CurveImage

/-!
# Values of a nonconstant regular function

A nonconstant polynomial on an irreducible affine variety attains a
value in every infinite subset of the complex line. In particular an
integer linear form can be made to agree with its value at a logarithm
of a given torus point, after changing one branch of the logarithm.
-/

open MvPolynomial
namespace Eac3.Curve

lemma meets_infinite {σ : Type} [Finite σ] {S : Set (σ → ℂ)}
    (hp : (vanishingIdeal ℂ S).IsPrime) (p : MvPolynomial σ ℂ)
    (h : ∀ c : ℂ, ∃ x ∈ S, eval x p ≠ c) {T : Set ℂ} (hT : T.Infinite) :
    ∃ x ∈ EAC21.ZarClosure S, eval x p ∈ T := by
  classical
  have hinf : ((fun x => eval x p) '' S).Infinite := by
    intro hfin
    obtain ⟨s,hs⟩ := hfin.exists_finset
    have hprod : (∏ c ∈ s, (p - C c)) ∈ vanishingIdeal ℂ S := by
      apply EAC21.mem_poly_ideal.mpr
      intro x hx
      rw [map_prod]
      exact Finset.prod_eq_zero ((hs _).mpr ⟨x,hx,rfl⟩) (by simp)
    obtain ⟨c,_,hc⟩ := Ideal.IsPrime.prod_mem_iff.mp hprod
    obtain ⟨x,hx,hne⟩ := h c
    have he := EAC21.mem_poly_ideal.mp hc x hx
    rw [map_sub,eval_C,sub_eq_zero] at he
    exact hne he
  let f := fun x : σ → ℂ => fun _ : Unit => eval x p
  have hi : vanishingIdeal ℂ (f '' S) = ⊥ := by
    apply eq_bot_iff.mpr
    intro Q hQ
    apply Ideal.mem_bot.mpr
    apply MvPolynomial.funext_set (fun _ => (fun x => eval x p) '' S) (fun _ => hinf)
    intro y hy
    obtain ⟨x,hx,he⟩ := hy () trivial
    have he' : f x = y := by funext i; cases i; exact he
    rw [map_zero]
    exact EAC21.mem_poly_ideal.mp hQ y ⟨x,hx,he'⟩
  have hone : (1 : MvPolynomial σ ℂ) ∉ vanishingIdeal ℂ S := fun h' =>
    hp.ne_top ((vanishingIdeal ℂ S).eq_top_iff_one.mpr h')
  obtain ⟨g,hg,hg'⟩ := dense_open_image hp (fun _ : Unit => p) 1 hone
  change g ∉ vanishingIdeal ℂ (f '' S) at hg
  change ∀ y ∈ EAC21.ZarClosure (f '' S), eval y g ≠ 0 →
    ∃ x ∈ EAC21.ZarClosure S, eval x 1 ≠ 0 ∧ f x = y at hg'
  rw [hi, Ideal.mem_bot] at hg
  by_contra! hbad
  apply hg
  apply MvPolynomial.funext_set (fun _ => T) (fun _ => hT)
  intro y hy
  rw [map_zero]
  by_contra hne
  have hy' : y ∈ EAC21.ZarClosure (f '' S) := by
    rw [EAC21.ZarClosure, hi, zeroLocus_bot]
    trivial
  obtain ⟨x,hx,_,he⟩ := hg' y hy' hne
  apply hbad x hx
  change f x () ∈ T
  rw [he]
  exact hy () trivial

variable {n : ℕ} {V : Set (Pt n)}

/-- Branch changes of a logarithm supply infinitely many values of the
integer linear form. No primitivity assumption on m is necessary. -/
lemma log_values {w : Fin n → ℂ} (hw : ∀ i, w i ≠ 0) {m : Fin n → ℤ} (hm : m ≠ 0) :
    (dot m '' {u | cexp u = w}).Infinite := by
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hm (funext h)
  let l : Fin n → ℂ := fun j => Complex.log (w j)
  let r : ℂ := 2 * Real.pi * Complex.I
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let f := fun k : ℕ => dot m l + (m i : ℂ) * ((k : ℂ) * r)
  have hf : Function.Injective f := by
    intro a b h
    have hi' : (m i : ℂ) ≠ 0 := by exact_mod_cast hi
    exact Nat.cast_injective (R := ℂ)
      (mul_right_cancel₀ hr (mul_left_cancel₀ hi' (add_left_cancel h)))
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨k,rfl⟩
  refine ⟨fun j => l j + if j = i then (k : ℂ) * r else 0,?_,?_⟩
  · funext j
    simp only [cexp, l, Complex.exp_add, Complex.exp_log (hw j)]
    split
    · rw [show Complex.exp (k * r) = 1 from Complex.exp_nat_mul_two_pi_mul_I k, mul_one]
    · rw [Complex.exp_zero, mul_one]
  · simp [f, dot, mul_add, Finset.sum_add_distrib, mul_ite]

/-- Match the linear form at a base point and a logarithm of a given torus
point, avoiding any prescribed finite set of base points. -/
lemma match_log (hi : IsIrred V) (ha : AddFree V)
    {w : Fin n → ℂ} (hw : ∀ i, w i ≠ 0) {m : Fin n → ℤ} (hm : m ≠ 0)
    {s : Set (Fin n → ℂ)} (hs : s.Finite) :
    ∃ z ∈ base V, z ∉ s ∧ ∃ u, cexp u = w ∧ dot m u = dot m z := by
  have h : ∀ c : ℂ, ∃ z ∈ base V, eval z (linForm m) ≠ c := by
    intro c
    obtain ⟨z,hz,hne⟩ := base_free ha m hm c
    exact ⟨z,hz,by rw [eval_linForm]; exact hne⟩
  obtain ⟨z,hz,hz'⟩ := meets_infinite (base_prime hi) _ h
    ((log_values hw hm).sdiff (hs.image (dot m)))
  rw [eval_linForm] at hz'
  have he : EAC21.ZarClosure (base V) = base V := EAC21.zarClosure_idem _
  rw [he] at hz
  exact ⟨z,hz,fun hmem => hz'.2 ⟨z,hmem,rfl⟩,hz'.1⟩

end Eac3.Curve

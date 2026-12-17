/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertSplit

/-!
# Through each point on a surface there is a curve in a prescribed fibre

Noether normalization and going down show that every complex point of
an integral affine surface has height two. The principal ideal theorem
therefore gives a proper subprime through that point.
-/

open MvPolynomial

namespace Eac3.Inert

lemma plane_height_two {I J : Ideal (MvPolynomial (Fin 2) ℂ)} [I.IsPrime] [J.IsPrime]
    (hn : I ≠ ⊥) (hl : I < J) : 2 ≤ J.height := by
  have hh : 1 ≤ I.height := Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hn)
  exact (show (2 : ℕ∞) = 1+1 by norm_num).le.trans
    ((add_le_add_left hh 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hl))

lemma plane_point_height (u : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) :
    2 ≤ (RingHom.ker u.toRingHom).height := by
  let f : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    aeval ![Polynomial.C (u (X 0)), Polynomial.X]
  let g := Polynomial.aeval (R := ℂ) (u (X 1))
  have he : g.comp f = u := by
    ext i
    fin_cases i <;> simp [g,f]
  have hl : RingHom.ker f.toRingHom ≤ RingHom.ker u.toRingHom := by
    intro p hp
    rw [RingHom.mem_ker,← he]
    change g (f p) = 0
    change f p = 0 at hp
    rw [hp,map_zero]
  have hne : RingHom.ker f.toRingHom ≠ ⊥ := by
    have hx : X 0 - C (u (X 0)) ∈ RingHom.ker f.toRingHom := by simp [f]
    intro h
    rw [h,Ideal.mem_bot] at hx
    have h1 := congrArg (eval (fun _ => u (X 0) + 1)) hx
    simp at h1
  have hp : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hp' : (RingHom.ker u.toRingHom).IsPrime := RingHom.ker_isPrime _
  apply plane_height_two hne (lt_of_le_of_ne hl ?_)
  intro h
  have hx : X 1 - C (u (X 1)) ∈ RingHom.ker u.toRingHom := by simp
  rw [← h] at hx
  exact Polynomial.X_ne_C _ (by simpa [f,sub_eq_zero] using hx)

open OAI.AlgebraicGeometry.DivisorClass.Chern.IntegralDimension.Construction

variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

set_option maxHeartbeats 650000 in
lemma surface_point_height (hd : ringKrullDim R = 2) (u : R →ₐ[ℂ] ℂ) :
    2 ≤ (RingHom.ker u.toRingHom).height := by
  obtain ⟨n,f,hinj,hint⟩ := exists_integral_inj_algHom_of_fg ℂ R
  have hn : n = 2 := by
    let := f.toRingHom.toAlgebra
    let : Algebra.IsIntegral (MvPolynomial (Fin n) ℂ) R := ⟨hint⟩
    have h := integral_ringKrullDim_eq (R := MvPolynomial (Fin n) ℂ) (S := R) hinj
    rw [hd] at h
    have h' : (2 : WithBot ℕ∞) = n := by simpa using h
    exact_mod_cast h'.symm
  subst n
  let A := MvPolynomial (Fin 2) ℂ
  let : Algebra A R := f.toRingHom.toAlgebra
  let : Algebra.IsIntegral A R := ⟨hint⟩
  let : FaithfulSMul A R := (faithfulSMul_iff_algebraMap_injective A R).mpr hinj
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  let P := RingHom.ker u.toRingHom
  have hp : (RingHom.ker u.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hp' : (P.under A).IsPrime := Ideal.comap_isPrime _ _
  have hh : 2 ≤ (P.under A).height := plane_point_height (u.comp f)
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under A) (RingHom.ker u.toRingHom)]
  exact hh.trans le_self_add

set_option maxHeartbeats 650000 in
lemma curve_prime (hd : ringKrullDim R = 2) (u : R →ₐ[ℂ] ℂ)
    {x : R} (hx : x ≠ 0) (hx' : u x = 0) :
    ∃ P : Ideal R, P.IsPrime ∧ x ∈ P ∧ P < RingHom.ker u.toRingHom ∧ ringKrullDim (R ⧸ P) ≤ 1 := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have hpk : (RingHom.ker u.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hs : Ideal.span {x} ≤ RingHom.ker u.toRingHom := (Ideal.span_singleton_le_iff_mem _).mpr hx'
  obtain ⟨P,hP,hle⟩ := Ideal.exists_minimalPrimes_le hs
  have hp : P.IsPrime := hP.1.1
  have hm := (Ideal.span_singleton_le_iff_mem _).mp hP.1.2
  have hn : P ≠ ⊥ := fun he => hx (Ideal.mem_bot.mp (he ▸ hm))
  have h1 : 1 ≤ P.height := Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hn)
  have h2 : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hP
  refine ⟨P,hp,hm,lt_of_le_of_ne hle ?_,?_⟩
  · intro he
    have h : (2:ℕ∞) ≤ 1 := (surface_point_height hd u).trans (he ▸ h2)
    norm_num at h
  have h := EAC21.height_add_dimension_le P
  rw [hd,le_antisymm h2 h1] at h
  generalize ringKrullDim (R ⧸ P) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    have h' : (1:ℕ∞) + d ≤ 1 + 1 := by
      rw [show (1:ℕ∞) + 1 = 2 by norm_num]
      exact WithBot.coe_le_coe.mp h
    exact WithBot.coe_le_coe.mpr ((ENat.add_le_add_iff_left (by simp : (1:ℕ∞) ≠ ⊤)).mp h')

end Eac3.Inert

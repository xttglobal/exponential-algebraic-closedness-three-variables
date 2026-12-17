/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ProjectionCases
import Eac3.Dimension
import EAC21.Dimension

/-! Bounds for primes of a polynomial ring, and for images under projection. -/

open MvPolynomial
namespace Eac3

lemma dim_quotient_le {n a b : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ)) [I.IsPrime]
    (ha : (a : ℕ∞) ≤ I.height) (hs : n = a + b) :
    ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) ≤ (b : WithBot ℕ∞) := by
  have h := EAC21.height_add_dimension_le I
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have h' : (a : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) ≤ n :=
    (add_le_add_left (WithBot.coe_le_coe.mpr ha) _).trans h
  conv_rhs at h' => rw [hs, Nat.cast_add]
  generalize ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) = d at h' ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    apply WithBot.coe_le_coe.mpr
    apply (ENat.add_le_add_iff_left (by simp : (a : ℕ∞) ≠ ⊤)).mp
    exact WithBot.coe_le_coe.mp h'

lemma prime_principal_or_dim_le {n b : ℕ} (hs : n = 2 + b)
    (I : Ideal (MvPolynomial (Fin n) ℂ)) (hI : I.IsPrime) (hne : I ≠ ⊥) :
    (∃ F, Irreducible F ∧ I = Ideal.span {F}) ∨
      ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) ≤ (b : WithBot ℕ∞) := by
  have hpos : 1 ≤ I.height := Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hne)
  rcases hpos.eq_or_lt with he | hl
  · obtain ⟨f, hf, hp⟩ := hI.exists_mem_prime_of_ne_bot hne
    exact .inl ⟨f, hp.irreducible, Ideal.eq_span_singleton_of_height_eq_one he.symm hf hp⟩
  · exact .inr (dim_quotient_le I ((ENat.add_one_le_iff (by simp : (1 : ℕ∞) ≠ ⊤)).mpr hl) hs)

theorem projPrimeCases : ProjPrimeCases := by
  intro J hJ
  by_cases h : J = ⊥
  · exact .inl h
  · right
    simpa using prime_principal_or_dim_le (b := 1) rfl J hJ h

/-- An injective polynomial map into a finite-type domain gives a dimension lower bound. -/
lemma le_dim_of_poly_injection {n : ℕ} {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hf : Function.Injective f) : (n : WithBot ℕ∞) ≤ ringKrullDim A := by
  have h := ((algebraicIndependent_X (Fin n) ℂ).map (f := f) hf.injOn).cardinalMk_le_trdeg
  rw [Cardinal.mk_fin] at h
  have ht := Cardinal.toNat_le_toNat h trdeg_lt_aleph0_of_finiteType
  rw [Cardinal.toNat_natCast] at ht
  rw [dim_eq_trdeg ℂ A]
  exact_mod_cast ht

/-- A prime can be chosen above any ideal disjoint from the nonzero base polynomials. -/
lemma dim_le_of_dense_coordinates {n : ℕ} {σ : Type} [Finite σ]
    (I : Ideal (MvPolynomial σ ℂ)) (f : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial σ ℂ)
    (h : I.comap f = ⊥) : (n : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℂ ⧸ I) := by
  let S := (nonZeroDivisors (MvPolynomial (Fin n) ℂ)).map f.toMonoidHom
  have hdis : Disjoint (I : Set (MvPolynomial σ ℂ)) (S : Set (MvPolynomial σ ℂ)) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨p,hp,rfl⟩
    have hp0 : p ∈ I.comap f := hx
    rw [h, Ideal.mem_bot] at hp0
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hp) hp0
  obtain ⟨P,hP,hIP,hd⟩ := I.exists_le_prime_disjoint S hdis
  let g := (Ideal.Quotient.mkₐ ℂ P).comp f
  have hinj : Function.Injective g := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro p hp
    by_contra hne
    apply (Set.disjoint_left.mp hd) (a := f p)
    · exact Ideal.Quotient.eq_zero_iff_mem.mp hp
    · exact ⟨p, mem_nonZeroDivisors_iff_ne_zero.mpr hne, rfl⟩
  exact (le_dim_of_poly_injection g hinj).trans
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIP) (Ideal.Quotient.factor_surjective hIP))

theorem dimProjLe : DimProjLe := by
  intro S hdim h
  rw [vI_zc] at h
  have hle := dim_le_of_dense_coordinates (Iv S) (rename Sum.inl) h
  have bad : (2 : WithBot ℕ∞) ≤ 1 := hle.trans hdim
  norm_num at bad

end Eac3

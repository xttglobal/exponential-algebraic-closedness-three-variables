/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# A polynomial image contains a principal open of its closure

Apply Chevalley's theorem on prime spectra to the chosen principal open.
A constructible set containing a prime contains a neighbourhood of that
prime in its closure. The Nullstellensatz then gives a complex point in
each of the required fibres.
-/

open Topology

namespace Eac3

section Spec
open PrimeSpectrum

/-- A constructible set contains a relatively open neighbourhood of each
of its points in the closure of that point. -/
lemma constructible_open_at {R : Type} [CommRing R] {A : Set (PrimeSpectrum R)}
    (ha : IsConstructible A) {p : PrimeSpectrum R} (hp : p ∈ A) :
    ∃ g ∉ p.asIdeal, ∀ q : PrimeSpectrum R, p.asIdeal ≤ q.asIdeal → g ∉ q.asIdeal → q ∈ A := by
  induction A, ha using IsConstructible.induction_of_isTopologicalBasis
      _ (isTopologicalBasis_basic_opens (R := R)) with
  | isCompact_basis i => exact isCompact_basicOpen i
  | sdiff i s hs =>
    refine ⟨i, hp.1, fun q hpq hi => ⟨hi, ?_⟩⟩
    intro h
    obtain ⟨j,hj,hq⟩ := Set.mem_iUnion₂.mp h
    exact hp.2 (Set.mem_iUnion₂.mpr ⟨j,hj,fun hjp => hq (hpq hjp)⟩)
  | union s hs t ht ihs iht =>
    rcases hp with h | h
    · obtain ⟨g,hg,hg'⟩ := ihs h
      exact ⟨g,hg,fun q hq h' => Or.inl (hg' q hq h')⟩
    · obtain ⟨g,hg,hg'⟩ := iht h
      exact ⟨g,hg,fun q hq h' => Or.inr (hg' q hq h')⟩

/-- Over the indicated open, every prime in the closure of the image
has a prime above it avoiding the requested denominator. -/
lemma dense_open_comap {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing S]
    {f : R →+* S} (hf : f.FinitePresentation) (p : PrimeSpectrum S)
    {d : S} (hd : d ∉ p.asIdeal) :
    ∃ g ∉ p.asIdeal.comap f, ∀ q : PrimeSpectrum R, p.asIdeal.comap f ≤ q.asIdeal →
      g ∉ q.asIdeal → ∃ x : PrimeSpectrum S,
        p.asIdeal ≤ x.asIdeal ∧ d ∉ x.asIdeal ∧ x.asIdeal.comap f = q.asIdeal := by
  have hclosed : IsConstructible (zeroLocus (p.asIdeal : Set S)) := by
    rw [← isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl_of_fg (IsNoetherian.noetherian p.asIdeal)).isConstructible
      (isClosed_zeroLocus _).isOpen_compl
  have hset := isConstructible_comap_image hf
    (hclosed.inter (isConstructible_basicOpen (f := d)))
  obtain ⟨g,hg,hg'⟩ := constructible_open_at hset
    (show comap f p ∈ _ from ⟨p,⟨le_refl p.asIdeal,hd⟩,rfl⟩)
  refine ⟨g,hg,fun q hq hq' => ?_⟩
  obtain ⟨x,⟨hx,hxd⟩,he⟩ := hg' q hq hq'
  exact ⟨x,hx,hxd,congrArg PrimeSpectrum.asIdeal he⟩

end Spec

open MvPolynomial

variable {σ τ : Type}

/-- Substitution carries the ideal of a polynomial image back to the
preimage of the original ideal. -/
lemma polynomial_image_ideal (S : Set (σ → ℂ)) (p : τ → MvPolynomial σ ℂ) :
    vanishingIdeal ℂ ((fun x : σ → ℂ => fun i => eval x (p i)) '' S) =
      (vanishingIdeal ℂ S).comap (bind₁ p).toRingHom := by
  ext Q
  simp only [Ideal.mem_comap, mem_vanishingIdeal_iff, Set.forall_mem_image,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_bind₁, aeval_eq_eval]

/-- Take the image of the open where d is nonzero in the closure of S.
It contains an open, specified by a single polynomial g, in the closure
of the image of S. -/
theorem dense_open_image [Finite σ] [Finite τ] {S : Set (σ → ℂ)}
    (hp : (vanishingIdeal ℂ S).IsPrime) (p : τ → MvPolynomial σ ℂ)
    (d : MvPolynomial σ ℂ) (hd : d ∉ vanishingIdeal ℂ S) :
    let f := fun x : σ → ℂ => fun i => eval x (p i)
    ∃ g : MvPolynomial τ ℂ, g ∉ vanishingIdeal ℂ (f '' S) ∧
      ∀ y ∈ zeroLocus ℂ (vanishingIdeal ℂ (f '' S)), eval y g ≠ 0 →
        ∃ x ∈ zeroLocus ℂ (vanishingIdeal ℂ S), eval x d ≠ 0 ∧ f x = y := by
  let F := (bind₁ p).toRingHom
  have hF : F.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial τ ℂ))
    rw [show F.comp (algebraMap ℂ (MvPolynomial τ ℂ)) = algebraMap ℂ (MvPolynomial σ ℂ)
      from (bind₁ p).comp_algebraMap, RingHom.finiteType_algebraMap]
    infer_instance
  let P : PrimeSpectrum (MvPolynomial σ ℂ) := ⟨_,hp⟩
  obtain ⟨g,hg,hg'⟩ := dense_open_comap hF P hd
  dsimp only
  rw [polynomial_image_ideal]
  refine ⟨g,hg,fun y hy hne => ?_⟩
  let Y : PrimeSpectrum (MvPolynomial τ ℂ) := ⟨vanishingIdeal ℂ {y},inferInstance⟩
  have hY : P.asIdeal.comap F ≤ Y.asIdeal := fun Q hQ =>
    (mem_vanishingIdeal_singleton_iff y Q).mpr (hy Q hQ)
  have hgY : g ∉ Y.asIdeal := fun h =>
    hne (by simpa only [aeval_eq_eval] using (mem_vanishingIdeal_singleton_iff y g).mp h)
  obtain ⟨q,hq,hqd,he⟩ := hg' Y hY hgY
  have hex : ∃ x ∈ zeroLocus ℂ q.asIdeal, eval x d ≠ 0 := by
    by_contra! hall
    have hmem : d ∈ vanishingIdeal ℂ (zeroLocus ℂ q.asIdeal) := by
      apply mem_vanishingIdeal_iff.mpr
      simpa only [aeval_eq_eval] using hall
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hmem
    exact hqd hmem
  obtain ⟨x,hx,hxd⟩ := hex
  refine ⟨x,zeroLocus_anti_mono hq hx,hxd,?_⟩
  funext i
  have hm : X i - C (y i) ∈ q.asIdeal.comap F := by
    rw [he]
    apply (mem_vanishingIdeal_singleton_iff y _).mpr
    simp
  have hev := hx _ (Ideal.mem_comap.mp hm)
  simpa [F, aeval_eq_eval, sub_eq_zero] using hev

end Eac3

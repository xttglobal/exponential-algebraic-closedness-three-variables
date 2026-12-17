/-
OpenAI, Apache License 2.0. See ThirdParty/OAI/LICENSE.
Origin: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/DivisorClass/Chern/IntegralDimension.lean
Extract for Lean 4.36.0 with the going-down lemma omitted and its import narrowed.
-/
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.RingTheory.KrullDimension.Basic

/-! # Integral Dimension -/

namespace OAI.AlgebraicGeometry.DivisorClass.Chern.IntegralDimension.Construction

/-!
# ChernClass: dimension comparisons for integral algebra extensions

These order-theoretic facts support the comparison between divisor points
and the function-field dimension grading of the geometric cycle-class map.
-/

open _root_.Order

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]

/-- Incomparability makes contraction strictly monotone on chains of prime ideals. -/
theorem integral_comap_strictMono : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro p q hpq
  exact Ideal.IsIntegral.under_lt_under hpq

/-- Integral extensions preserve the lengths of chains above a prime, by going up. -/
theorem integral_comap_coheight (p : PrimeSpectrum S) :
    coheight p = coheight (PrimeSpectrum.comap (algebraMap R S) p) := by
  apply coheight_eq_of_strictMono _ integral_comap_strictMono
  intro q r hqr
  obtain ⟨r', hle, hprime, hcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime r.asIdeal q.asIdeal hqr.le
  refine ⟨⟨r', hprime⟩, ?_, PrimeSpectrum.ext hcomap⟩
  apply lt_of_le_of_ne hle
  intro heq
  have he : PrimeSpectrum.comap (algebraMap R S) q = r := by
    apply PrimeSpectrum.ext
    change q.asIdeal.comap (algebraMap R S) = r.asIdeal
    rw [heq]
    exact hcomap
  exact hqr.ne he

/-- An injective integral extension preserves Krull dimension. -/
theorem integral_ringKrullDim_eq (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) := by
    intro p
    obtain ⟨q, _, hprime, hcomap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal S)
      (by simpa only [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp hinj]
        using (bot_le : (⊥ : Ideal R) ≤ p.asIdeal))
    exact ⟨⟨q, hprime⟩, PrimeSpectrum.ext hcomap⟩
  unfold ringKrullDim
  rw [krullDim_eq_iSup_coheight, krullDim_eq_iSup_coheight]
  simp_rw [integral_comap_coheight (R := R) (S := S)]
  exact hsurj.iSup_comp (fun p : PrimeSpectrum R => (coheight p : WithBot ℕ∞))

end OAI.AlgebraicGeometry.DivisorClass.Chern.IntegralDimension.Construction

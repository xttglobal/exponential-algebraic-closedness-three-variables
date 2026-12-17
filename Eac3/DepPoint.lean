/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepMass

/-!
# From meromorphic germs to affine points

Choose a representative for each coordinate separately. The evaluations
of each polynomial agree with their representatives sufficiently far
out, hence finite generation imposes every relation simultaneously.
-/

open Filter Topology Bornology EAC21.Roots EAC21.Roots.Exterior MvPolynomial

noncomputable section

namespace Eac3.Inert

variable {K σ J : Type} [Field K] [Algebra ℂ K]

def placePoint (P : CurvePlace K) (u : MvPolynomial σ ℂ →ₐ[ℂ] K) (z : ℂ) (i : σ) : ℂ :=
  P.fn (u (X i)) z

lemma place_eval (P : CurvePlace K) (u : MvPolynomial σ ℂ →ₐ[ℂ] K) (q : MvPolynomial σ ℂ) :
    Rep (P.embed (u q)) (fun z => eval (placePoint P u z) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    have he : u (C c) = algebraMap ℂ K c := u.commutes c
    simp only [he,P.embed.commutes,eval_C]
    exact Rep.const c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul (P.rep _)

lemma place_eq (P : CurvePlace K) (u : MvPolynomial σ ℂ →ₐ[ℂ] K) (q : MvPolynomial σ ℂ) :
    ∀ᶠ z in cobounded ℂ, P.fn (u q) z = eval (placePoint P u z) q :=
  (P.rep _).eventuallyEq (place_eval P u q)

lemma place_membership [Finite σ] {I : Ideal (MvPolynomial σ ℂ)}
    (P : CurvePlace K) (u : MvPolynomial σ ℂ →ₐ[ℂ] K)
    (hu : ∀ q ∈ I, u q = 0) :
    ∀ᶠ z in cobounded ℂ, placePoint P u z ∈ zeroLocus ℂ I := by
  obtain ⟨s,hs⟩ := I.fg_of_isNoetherianRing
  have h : ∀ᶠ z in cobounded ℂ, ∀ q ∈ s, eval (placePoint P u z) q = 0 := by
    apply (eventually_all_finset s).mpr
    intro q hq
    apply (place_eval P u q).zero_iff.mp
    rw [hu q (by rw [← hs]; exact Ideal.subset_span hq),map_zero]
  filter_upwards [h] with z hz q hq
  rw [aeval_eq_eval]
  have he : I ≤ RingHom.ker (eval (placePoint P u z)) := by
    rw [← hs,Ideal.span_le]
    exact fun _ h' => hz _ h'
  exact he hq

lemma realize_zero [Finite σ] [Fintype J] {I : Ideal (MvPolynomial σ ℂ)}
    (P : CurvePlace K) (u : MvPolynomial σ ℂ →ₐ[ℂ] K) (hu : ∀ q ∈ I, u q = 0)
    {D : MvPolynomial σ ℂ} (hD : u D ≠ 0) (a q : J → MvPolynomial σ ℂ)
    (hz : ∃ᶠ z in cobounded ℂ, ∑ i, P.fn (u (a i)) z * Complex.exp (P.fn (u (q i)) z) = 0) :
    ∃ v ∈ zeroLocus ℂ I, eval v D ≠ 0 ∧
      ∑ i, eval v (a i) * Complex.exp (eval v (q i)) = 0 := by
  have hs : ∀ᶠ z in cobounded ℂ, ∀ i, P.fn (u (a i)) z = eval (placePoint P u z) (a i) ∧
      P.fn (u (q i)) z = eval (placePoint P u z) (q i) :=
    eventually_all.mpr fun i => (place_eq P u _).and (place_eq P u _)
  obtain ⟨z,he,hz',h1,h2,h3⟩ := (hz.and_eventually ((place_membership P u hu).and
    ((P.fn_ne hD).and ((place_eq P u D).and hs)))).exists
  refine ⟨_,hz',h2 ▸ h1,?_⟩
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  rw [(h3 i).1,(h3 i).2]

lemma trdeg_curve_ring {R : Type} [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R] (hd : ringKrullDim R ≤ 1) :
    Algebra.trdeg ℂ (FractionRing R) ≤ 1 := by
  rw [trdeg_fraction ℂ R]
  rw [dim_eq_trdeg ℂ R] at hd
  have hn : (Algebra.trdeg ℂ R).toNat ≤ 1 := by exact_mod_cast hd
  rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0_of_finiteType (R := ℂ) (S := R))]
  exact_mod_cast hn

end Eac3.Inert

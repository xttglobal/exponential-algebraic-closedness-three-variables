/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EAC21.RootInterface
import Eac3.InertSplit

/-!
# Specializing a zero germ of an exponential sum on a curve

Normalize every phase by subtracting its value at a prescribed point.
Distinct normalized phases have distinct derivatives. Differential
independence on a curve gives a linear functional taking each normalized
exponential to one. Applied to a zero sum of germs this recovers its
value at the prescribed point, even when some phases differ by constants.
-/

open EAC21.Roots EAC21.Roots.Exterior

noncomputable section

namespace Eac3.Inert

variable {K R : Type} [Field K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]

omit [Algebra ℂ K] in
lemma linear_values {V J : Type} [AddCommGroup V] [Module K V]
    {y : J → V} (h : LinearIndependent K y) (u : J → K) :
    ∃ L : V →ₗ[K] K, ∀ j, L (y j) = u j := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp h)
  refine ⟨(Finsupp.linearCombination K u).comp g,fun j => ?_⟩
  have hc := LinearMap.congr_fun hg (Finsupp.single j 1)
  simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at hc
  rw [LinearMap.comp_apply,hc,Finsupp.linearCombination_single,one_smul]

def normalized (ι : R →ₐ[ℂ] K) (u : R →ₐ[ℂ] ℂ) (x : R) : K :=
  ι x - algebraMap ℂ K (u x)

lemma normalized_sep (ι : R →ₐ[ℂ] K) (hi : Function.Injective ι) (u : R →ₐ[ℂ] ℂ)
    (P : CurvePlace K) (N : P.Normalized) :
    Function.Injective fun j : Set.range (normalized ι u) => N.d j.val := by
  rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
  change N.d (normalized ι u x) = N.d (normalized ι u y) at he
  simp only [normalized,map_sub,Derivation.map_algebraMap,sub_zero] at he
  obtain ⟨c,hc⟩ := (deriv_eq_zero_iff_constant N.d N.d_ne P.trdeg (ι (x-y))).mp
    (by rw [map_sub,map_sub,he,sub_self])
  have hxy : x-y = algebraMap ℂ R c := hi (by rw [ι.commutes,hc])
  have h' : u x - u y = c := by
    rw [← map_sub,hxy,u.commutes,Algebra.algebraMap_self_apply]
  apply Subtype.ext
  change normalized ι u x = normalized ι u y
  unfold normalized
  rw [sub_eq_sub_iff_sub_eq_sub,← map_sub,← map_sub,h',hc]

lemma exterior_const (c : ℂ) :
    Exterior.exp (algebraMap ℂ Exterior c) = algebraMap ℂ Exterior (Complex.exp c) := by
  exact Subtype.ext ((Rep.const c).exp.symm.trans (Rep.const (Complex.exp c)))

set_option maxHeartbeats 600000 in
theorem germ_functional (ι : R →ₐ[ℂ] K) (hi : Function.Injective ι) (u : R →ₐ[ℂ] ℂ)
    (P : CurvePlace K) (N : P.Normalized) :
    letI := P.scalar
    ∃ L : Exterior →ₗ[K] K, ∀ x, L (Exterior.exp (P.embed (ι x))) =
      algebraMap ℂ K (Complex.exp (u x)) := by
  let := P.scalar
  let y := fun j : Set.range (normalized ι u) => Exterior.exp (P.embed j.val)
  have hind : LinearIndependent K y :=
    exponential_independent N.d N.delta N.delta_embed P.trdeg Subtype.val y
      (normalized_sep ι hi u P N) (fun _ => (exp_unit _).ne_zero)
      (fun j => N.delta_exp j.val)
  obtain ⟨L,hL⟩ := linear_values hind (fun _ => 1)
  refine ⟨L,fun x => ?_⟩
  let j := Set.rangeFactorization (normalized ι u) x
  have hx : ι x = algebraMap ℂ K (u x) + j.val :=
    (add_sub_cancel _ _).symm
  rw [hx,map_add,Exterior.exp_add,P.embed.commutes,exterior_const,← P.embed.commutes]
  change L ((algebraMap ℂ K (Complex.exp (u x))) • y j) = _
  rw [map_smul,hL,smul_eq_mul,mul_one]

set_option maxHeartbeats 550000 in
theorem specialize_zero {J : Type} (s : Finset J) (a q : J → R)
    (ι : R →ₐ[ℂ] K) (hi : Function.Injective ι) (u : R →ₐ[ℂ] ℂ)
    (P : CurvePlace K) (N : P.Normalized)
    (hz : ∑ i ∈ s, P.embed (ι (a i)) * Exterior.exp (P.embed (ι (q i))) = 0) :
    ∑ i ∈ s, u (a i) * Complex.exp (u (q i)) = 0 := by
  let := P.scalar
  obtain ⟨L,hL⟩ := germ_functional ι hi u P N
  have ha : ∑ i ∈ s, a i * algebraMap ℂ R (Complex.exp (u (q i))) = 0 := by
    apply hi
    rw [map_zero,map_sum]
    rw [← map_zero L,← hz,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change ι _ = L (ι (a i) • Exterior.exp _)
    rw [map_mul,ι.commutes,map_smul,hL,smul_eq_mul]
  simpa using congrArg u ha

end Eac3.Inert

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepIndependence

/-!
# Exponential sums on a curve have zeros away from any fixed finite set

Take a pole of one nonconstant phase and assume another phase is zero.
After possible cancellations among polar parts, the EAC21 mass estimate
still applies because every nonempty subsum is nonzero at one point.
-/

open Filter Topology Bornology EAC21 EAC21.Roots EAC21.Roots.Exterior

namespace Eac3.Inert

lemma mass_zeros {f : ℂ → ℂ} {d : ℕ} (h : PositiveMass f d) (hf : HolExterior f) :
    ∃ᶠ u in cobounded ℂ, f u = 0 := by
  obtain ⟨κ,hκ,hk⟩ := h
  intro bad
  obtain ⟨R,⟨h1,h2⟩,h3,h4⟩ := ((hk.and (analytic_shell hf)).and
    ((eventually_gt_atTop (0 : ℝ)).and (exterior_iff.mp bad))).exists
  have he : annulusRoots f R = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u hu
    have hu' := (annulusRoots_mem h2).mp hu
    exact h4 _ hu'.1 hu'.2.2.1
  rw [he,mass,Finset.sum_empty,Nat.cast_zero] at h1
  exact (not_le.mpr (mul_pos hκ (pow_pos h3 d))) h1

variable {K R J : Type} [Field K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]

lemma active_place [Algebra.EssFiniteType ℂ K] (ht : Algebra.trdeg ℂ K ≤ 1)
    {x : K} (hx : ∀ c : ℂ, x ≠ algebraMap ℂ K c) :
    ∃ P : CurvePlace K, ¬ RegularInfinity (P.fn x) := by
  obtain ⟨k,hk,ψ,hp⟩ := Place.at_infinity ht hx
  let P := Place.countingPlace ψ ht
  have hr : Rep (P.embed x) (fun u : ℂ => (u⁻¹ ^ k)⁻¹) :=
    Place.rep_inv ht (ψ := ψ) (x := x) (f := fun u : ℂ => (u ^ k)⁻¹) (by rw [hp]; rfl)
  refine ⟨P,fun h => ?_⟩
  have h0 := (P.mero x).poleOrder_zero.mpr h
  rw [poleOrder_congr ((P.rep x).eventuallyEq hr)] at h0
  have he := reciprocal_order (fun u : ℂ => (u ^ k)⁻¹)
  rw [Place.pole_order] at he
  simp at he h0
  exact hk.ne' (he.symm.trans h0)

lemma rep_partial (P : CurvePlace K) (a q : J → K) (s : Finset J) :
    Rep (∑ i ∈ s, P.embed (a i) * Exterior.exp (P.embed (q i)))
      (fun z => ∑ i ∈ s, expTerm (P.fn (a i)) (P.fn (q i)) z) :=
  Rep.sum (F := fun i => expTerm (P.fn (a i)) (P.fn (q i)))
    (fun _ _ => (P.rep _).mul (P.rep _).exp)

set_option maxHeartbeats 700000 in
theorem curve_germ_zeros [Fintype J] [Algebra.EssFiniteType ℂ K]
    (ht : Algebra.trdeg ℂ K ≤ 1) (ι : R →ₐ[ℂ] K) (hi : Function.Injective ι)
    (u : R →ₐ[ℂ] ℂ) (a q : J → R) (i j : J)
    (hi' : ∀ c : ℂ, ι (q i) ≠ algebraMap ℂ K c) (hj : q j = 0)
    (hn : ∀ s : Finset J, s.Nonempty → ∑ l ∈ s, u (a l) * Complex.exp (u (q l)) ≠ 0) :
    ∃ P : CurvePlace K, ∃ᶠ z in cobounded ℂ,
      ∑ l, P.fn (ι (a l)) z * Complex.exp (P.fn (ι (q l)) z) = 0 := by
  obtain ⟨P,hP⟩ := active_place ht hi'
  obtain ⟨N⟩ := P.normalize _ (fun c => (hi' c).symm)
  let b := fun l => P.fn (ι (a l))
  let H := fun l => P.fn (ι (q l))
  have hm (l) : MeroInfinity (H l) := P.mero _
  obtain ⟨d,hd,_,c,hc,⟨k,hk⟩,he⟩ := exists_leading hm ⟨i,hP⟩
  have hj' : RegularInfinity (H j) := by
    refine ⟨fun _ => 0,analyticAt_const,(P.rep _).zero_iff.mp ?_⟩
    rw [hj,map_zero,map_zero]
  have hsep : c k ≠ c j := by
    intro h
    have h' := (he j).mp (h ▸ hk)
    exact hd.ne ((hm j).poleOrder_zero.mpr hj' |>.symm.trans h')
  have hne : NoVanishingSubsum b H := by
    intro s hs hz
    apply hn s hs
    exact specialize_zero s a q ι hi u P N ((rep_partial P (ι ∘ a) (ι ∘ q) s).zero_iff.mpr hz)
  have hmass := positiveMass_expSum (fun _ => P.mero _) hne hm hd hc ⟨k,j,hsep⟩
  exact ⟨P,mass_zeros hmass (rep_partial P (ι ∘ a) (ι ∘ q) Finset.univ).hol⟩

end Eac3.Inert

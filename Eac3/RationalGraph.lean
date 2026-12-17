/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalDensity
import Eac3.PrimeDimension
import Eac3.SurfaceTranscendence

/-!
# Density of the surface chart with one exponential

A graph over a ball on the irreducible surface is Zariski dense, since
projection back to the ball gives the full dimension. Its height cannot
be constant by additive freeness in the first coordinate. Vary that
height along one of the two coordinate slices and apply the same dimension
argument after adjoining its exponential.
-/

open MvPolynomial Set Filter Topology Metric
noncomputable section
namespace Eac3.RationalFactor

variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}

lemma full_dimension {σ : Type} [Finite σ] {n : ℕ} (hcard : Nat.card σ = n + 1)
    {I J : Ideal (MvPolynomial σ ℂ)} (hi : I.IsPrime) (hne : I ≠ ⊥) (hle : I ≤ J)
    (f : Fin n → σ) (hd : J.comap (rename f) = ⊥) : J = I := by
  have hlow := dim_le_of_dense_coordinates J (rename f) hd
  obtain ⟨p,hp,hpn⟩ : ∃ p ∈ I, p ≠ 0 := by
    by_contra! h
    exact hne (eq_bot_iff.mpr fun _ hp => Ideal.mem_bot.mpr (h _ hp))
  have hup := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_iff_ne_zero.mpr hpn)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hp)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add,hcard,Nat.cast_add,Nat.cast_one] at hup
  refine le_antisymm (fun q hq => ?_) hle
  by_contra hqn
  have hz : Ideal.Quotient.mk I q ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hqn
  have hm := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) (mem_nonZeroDivisors_iff_ne_zero.mpr hz)
    (Ideal.Quotient.eq_zero_iff_mem.mpr hq)
  have hbad : (n : WithBot ℕ∞) + 1 + 1 ≤ n + 1 :=
    (add_le_add_left ((add_le_add_left hlow 1).trans hm) 1).trans hup
  have hbad' : ((n+1+1:ℕ) : WithBot ℕ∞) ≤ ((n+1:ℕ) : WithBot ℕ∞) := by
    push_cast
    exact hbad
  exact (Nat.not_succ_le_self _) (by exact_mod_cast hbad')

lemma varying_height (hi : IsIrred V) (hF : DenseIn V F)
    (h2 : H2m F (Pi.single 0 1)) {x : Plane} {r : ℝ} (hr : 0 < r)
    {H : Plane → ℂ} (h : ∀ y ∈ ball x r, eval (Fin.cons (H y) y) F = 0) :
    ∃ y ∈ ball x r, H y ≠ H x := by
  let B := fun y : Plane => (Fin.cons (H y) y : Fin 3 → ℂ)
  let S := B '' ball x r
  have hsub : vanishingIdeal ℂ (zc '' V) ≤ vanishingIdeal ℂ S := by
    rw [hF.2,Ideal.span_singleton_le_iff_mem]
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [aeval_eq_eval]
    exact h y hy
  have hne : vanishingIdeal ℂ (zc '' V) ≠ ⊥ := by
    rw [hF.2,ne_eq,Ideal.span_singleton_eq_bot]
    exact hF.1.ne_zero
  have hd : (vanishingIdeal ℂ S).comap (rename Fin.succ) = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    apply Ideal.mem_bot.mpr
    apply EAC21.polynomial_zero_of_eventually (x := x)
    filter_upwards [ball_mem_nhds x hr] with y hy
    have he := mem_vanishingIdeal_iff.mp (show rename Fin.succ p ∈ vanishingIdeal ℂ S from hp)
      _ (mem_image_of_mem B hy)
    have e : B y ∘ Fin.succ = y := by funext i; simp [B]
    rwa [aeval_rename,e,aeval_eq_eval] at he
  have he := full_dimension (by simp) (vI_zc_prime hi) hne hsub Fin.succ hd
  by_contra! hc
  have hmem : X 0 - C (H x) ∈ vanishingIdeal ℂ S := by
    apply mem_vanishingIdeal_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    simp [B,hc y hy]
  rw [he,hF.2,Ideal.mem_span_singleton] at hmem
  obtain ⟨Q,hQ⟩ := hmem
  apply h2 (H x)
  intro z hz
  have he' := congrArg (eval z) hQ
  change eval z F = 0 at hz
  rw [map_sub,eval_X,eval_C,map_mul,hz,zero_mul,sub_eq_zero] at he'
  simpa [dot,Pi.single_apply] using he'

lemma varying_slice {x : Plane} {r : ℝ} (hr : 0 < r)
    {H : Plane → ℂ} (h : ∃ y ∈ ball x r, H y ≠ H x) :
    ∃ j : Fin 2, ∃ a ∈ ball x r, ∃ b ∈ ball x r, a j = b j ∧ H a ≠ H b := by
  obtain ⟨y,hy,hn⟩ := h
  let w : Plane := ![y 0,x 1]
  have hw : w ∈ ball x r := by
    rw [mem_ball,dist_pi_lt_iff hr] at hy ⊢
    intro j
    fin_cases j
    · exact hy 0
    · simpa [w] using hr
  by_cases e : H y = H w
  · exact ⟨1,w,hw,x,mem_ball_self hr,rfl,e ▸ hn⟩
  · exact ⟨0,y,hy,w,hw,rfl,e⟩

lemma projected_prime (hi : IsIrred V) :
    (vanishingIdeal ℂ (surfaceProj '' V)).IsPrime := by
  have := hi.2
  have he : vanishingIdeal ℂ (surfaceProj '' V) =
      RingHom.ker (aeval (R := ℂ) (Surface.tuple V)).toRingHom := by
    ext p
    exact (Surface.proj_rel p).trans RingHom.mem_ker.symm
  rw [he]
  exact RingHom.ker_isPrime _

theorem graph_ideal (hi : IsIrred V) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∉ Mv V hi) (h2 : H2m F (Pi.single 0 1))
    {x : Plane} {r : ℝ} (hr : 0 < r) {H : Plane → ℂ} (hc : ContinuousOn H (ball x r))
    (h : ∀ y ∈ ball x r, eval (Fin.cons (H y) y) F = 0) :
    vanishingIdeal ℂ (graph H '' ball x r) = vanishingIdeal ℂ (surfaceProj '' V) := by
  have hs : vanishingIdeal ℂ (surfaceProj '' V) ≤ vanishingIdeal ℂ (graph H '' ball x r) := by
    apply le_zeroLocus_iff_le_vanishingIdeal.mp
    rintro _ ⟨y,hy,rfl⟩
    exact Surface.proj_locus hi hF hm (h y hy)
  have hn : vanishingIdeal ℂ (surfaceProj '' V) ≠ ⊥ := by
    have hmem : rename (Sum.inl : Fin 3 → SurfaceIndex) F ∈ vanishingIdeal ℂ (surfaceProj '' V) := by
      apply mem_vanishingIdeal_iff.mpr
      rintro _ ⟨p,hp,rfl⟩
      rw [aeval_rename]
      exact mem_vanishingIdeal_iff.mp (show F ∈ vanishingIdeal ℂ (zc '' V) by
        rw [hF.2]; exact Ideal.subset_span (mem_singleton _)) _ (mem_image_of_mem _ hp)
    intro he
    rw [he,Ideal.mem_bot] at hmem
    exact hF.1.ne_zero (rename_injective _ Sum.inl_injective (hmem.trans (map_zero _).symm))
  obtain ⟨j,a,ha,b,hb,hu,hne⟩ := varying_slice hr (varying_height hi hF h2 hr h)
  exact full_dimension (by simp [SurfaceIndex,Nat.card_eq_fintype_card]) (projected_prime hi)
    hn hs (indices j) (independent_slice isOpen_ball (convex_ball _ _) hc j ha hb hu hne)

end Eac3.RationalFactor

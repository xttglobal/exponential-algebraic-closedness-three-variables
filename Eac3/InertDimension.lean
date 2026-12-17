/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.GenericPlane
import Eac3.InertRing

/-!
# The generic fibre has exactly one independent equation

The projection to the additive surface and the algebraic character has
dimension two. The two remaining coordinates contribute just one more
dimension. The plane equation applies over the projected coordinate ring.
-/

open MvPolynomial
open scoped Cardinal

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

namespace Eac3.Inert

open Surface

variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}

lemma trdeg_z (hi : IsIrred V) (hF : DenseIn V F) :
    letI := hi.2
    Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range (zF V))) = 2 := by
  have := hi.2
  have hp := vI_zc_prime hi
  have hne : vanishingIdeal ℂ (zc '' V) ≠ ⊥ := by
    rw [hF.2,ne_eq,Ideal.span_singleton_eq_bot]
    exact hF.1.ne_zero
  have hle : dimA (zc '' V) ≤ 2 :=
    dim_quotient_le (a := 1) (b := 2) _ (Order.one_le_iff_ne_zero.mpr
      (mt Ideal.height_eq_zero_iff_eq_bot.mp hne)) rfl
  rw [dimA_eq_trdeg_Kf V,Kf,trdeg_adjoin] at hle
  have hf := Cut.trdeg_finite (K := ℂ) (Set.finite_range (zF V))
  have hn : (Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range (zF V)))).toNat ≤ 2 := by
    exact_mod_cast hle
  refine le_antisymm ?_ (trdeg_z_ge hF)
  exact (Cardinal.cast_toNat_of_lt_aleph0 hf).symm.le.trans (by exact_mod_cast hn)

lemma base_trdeg (hi : IsIrred V) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∈ Mv V hi) :
    letI := hi.2
    Algebra.trdeg ℂ (base V) = 2 := by
  have := hi.2
  change wpowF V (Pi.single 0 1) ∈ Lf V at hm
  rw [wpowF_single] at hm
  unfold base
  rw [← Algebra.adjoin_range_eq_range_aeval]
  let A := Algebra.adjoin ℂ (Set.range (tuple V))
  have hz : Algebra.adjoin ℂ (Set.range (zF V)) ≤ A := by
    apply Algebra.adjoin_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩
  have hA : A ≤ ((Lf V).restrictScalars ℂ).toSubalgebra := by
    apply Algebra.adjoin_le
    rintro _ ⟨i|i,rfl⟩
    · exact zF_mem_Lf V i
    · exact hm
  have hu : Algebra.trdeg ℂ A ≤ Algebra.trdeg ℂ (Lf V) :=
    trdeg_le_of_injective (Subalgebra.inclusion hA) (Subalgebra.inclusion_injective hA)
  have halg : Algebra.IsAlgebraic (Kf V) (Lf V) := algebraicClosure.isAlgebraic _ _
  rw [trdeg_of_algebraic_tower (K := ℂ) halg,Kf,trdeg_adjoin,trdeg_z hi hF] at hu
  exact le_antisymm hu ((trdeg_z hi hF).symm.le.trans (Cut.trdeg_mono hz))

theorem generic_fibre (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∈ Mv V hi) :
    letI := hi.2
    ∃ P : MvPolynomial (Fin 2) (base V), fibreMap V P = 0 ∧ P ≠ 0 ∧
      ∃ r : base V, r ≠ 0 ∧ ∀ Q, fibreMap V Q = 0 → P ∣ C r * Q := by
  have := hi.2
  have := finite_base V
  have := Algebra.FiniteType.isNoetherianRing ℂ (base V)
  have ha : ringKrullDim (base V) = 2 := by
    rw [dim_eq_trdeg ℂ (base V),base_trdeg hi hF hm,Cardinal.toNat_ofNat]
    norm_num
  apply plane_equation (A := base V) (K := FF V) (base V).val.toRingHom
    (fun _ _ h => Subtype.ext h) (fun i : Fin 2 => wF V i.succ) ha
  exact (RingEquiv.subringCongr (fibre_range V)).ringKrullDim.trans ((range_dim V).trans hd)

end Eac3.Inert

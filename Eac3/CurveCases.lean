/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CurveDensity
import Eac3.ProjectionStatements

/-!
# The two curve cases from EAC21

The dimension bound for a plane curve only needs the height inequality.
This proof of the three-coordinate case uses both parts of freeness.
-/

open MvPolynomial

namespace Eac3.Curve

variable {n : ℕ} {V : Set (Pt n)}

lemma additive_of_dense {G : MvPolynomial (Fin n) ℂ} (hg : DenseIn V G)
    (hf : ∀ m : Fin n → ℤ, m ≠ 0 → H2m G m) : AddFree V := by
  intro m hm c hall
  have hmem : linForm m - C c ∈ vanishingIdeal ℂ (zc '' V) := by
    apply EAC21.mem_poly_ideal.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [map_sub, eval_linForm, eval_C, hall x hx, sub_self]
  rw [hg.2, Ideal.mem_span_singleton] at hmem
  obtain ⟨Q,hQ⟩ := hmem
  apply hf m hm c
  intro z hz
  have he := congrArg (eval z) hQ
  change eval z G = 0 at hz
  rwa [map_sub, eval_linForm, eval_C, map_mul, hz, zero_mul, sub_eq_zero] at he

lemma positive_dim (hi : IsIrred V) (ha : AddFree V) (i : Fin n) :
    0 < dimA (zc '' V) := by
  rw [← base_dim]
  have := base_prime hi
  apply lt_of_le_of_ne ringKrullDim_nonneg_of_nontrivial
  intro he
  have : Ring.KrullDimLE 0 (EAC21.BaseRing (base V)) :=
    ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr he.symm
  have hmax := Ideal.Quotient.maximal_of_isField (vanishingIdeal ℂ (base V))
    Ring.KrullDimLE.isField_of_isDomain
  obtain ⟨x,hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
  have hmem : X i - C (x i) ∈ vanishingIdeal ℂ (base V) := by
    rw [hx, mem_vanishingIdeal_singleton_iff]
    simp
  apply coord_not_mem ha i (x i)
  apply EAC21.mem_poly_ideal.mpr
  intro v hv
  simpa only [map_sub, eval_X, eval_C, zc] using
    EAC21.mem_poly_ideal.mp hmem _ (EAC21.subset_zarClosure _ ⟨v,hv,rfl⟩)

lemma plane_dim_le_one {S : Set (Pt 2)} (hi : IsIrred S)
    {G : MvPolynomial (Fin 2) ℂ} (hg : DenseIn S G) :
    dimA (zc '' S) ≤ 1 := by
  have hp := base_prime hi
  have hn : vanishingIdeal ℂ (base S) ≠ ⊥ := by
    rw [base_ideal, hg.2, ne_eq, Ideal.span_singleton_eq_bot]
    exact hg.1.ne_zero
  have hh : 1 ≤ (vanishingIdeal ℂ (base S)).height := by
    have := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hn)
    exact le_trans (le_add_self) this
  have hd := EAC21.height_add_dimension_le (vanishingIdeal ℂ (base S))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField ℂ), zero_add,
    Nat.card_eq_fintype_card, Fintype.card_fin] at hd
  have hh' : (1 : WithBot ℕ∞) ≤ ((vanishingIdeal ℂ (base S)).height : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr hh
  have h : (1 : WithBot ℕ∞) + dimA (zc '' S) ≤ 2 := by
    rw [← base_dim]
    exact (add_le_add_left hh' _).trans hd
  generalize dimA (zc '' S) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_ofNat, WithBot.coe_le_coe] at h
    apply WithBot.coe_le_coe.mpr
    apply (ENat.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    exact h

end Eac3.Curve

namespace Eac3

/-- EAC21 gives infinitely many exponential points on a free threefold over a curve. -/
theorem mantovaMasser_free (V : Set (Pt 3)) (hc : IsClosedG V) (hi : IsIrred V)
    (hd : dim V = 3) (hf : Free V) (hb : dimA (zc '' V) = 1) : InfExp V := by
  have hempty : IsClosedG (∅ : Set (Pt 3)) := by
    refine ⟨Set.empty_subset _, fun x _ h => ?_⟩
    simpa using h 1 (by simp [Iv])
  simpa [InfExp] using Curve.infinite_off hc hi hf.1 hf.2 (by rw [hb]; exact zero_lt_one)
    (by rw [hd,hb,add_comm]; norm_num) 0 hempty hi.1.not_subset_empty

/-- Infinitely many exponential points on the two-pair quotient avoid
a prescribed closed subset of dimension at most one. -/
theorem e2Full : E2Full := by
  intro G hg S Cs hc hi hd hdense hm hcs hsub hdim
  have ha := Curve.additive_of_dense hdense hg.2
  have hp : ¬ S ⊆ Cs := by
    intro hs
    rw [Set.Subset.antisymm hsub hs,hd] at hdim
    norm_num at hdim
  apply Curve.infinite_off hc hi ha hm (Curve.positive_dim hi ha 0) _ 0 hcs hp
  rw [hd, add_comm]
  norm_num
  exact add_le_add_right (Curve.plane_dim_le_one hi hdense) _

end Eac3

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Change

/-!
# Reduction by induction to dimension three
-/

open MvPolynomial

namespace Eac3

lemma dim_le_six (W : Set (Pt 3)) : dim W ≤ 6 := by
  unfold dim
  refine (ringKrullDim_le_of_surjective (Ideal.Quotient.mk (Iv W)) Ideal.Quotient.mk_surjective).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

lemma rk_one : rk (1 : Matrix (Fin 3) (Fin 3) ℤ) = 3 := by
  unfold rk
  rw [Matrix.map_one _ (by simp) (by simp), Matrix.rank_one]
  simp

lemma dim_ge3 {W : Set (Pt 3)} (hr : Rotund W) : (((3 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ dim W := by
  have h := hr 1
  have himg : act 1 '' W = W := by simp [act_one]
  rw [himg, rk_one] at h
  exact h

/-- Every free rotund irreducible variety of dimension at least four contains one of dimension one less. -/
def LemmaR2 : Prop :=
  ∀ W : Set (Pt 3), IsClosedG W → IsIrred W → Free W → Rotund W → ∀ k : ℕ, 4 ≤ k →
    dim W = ((k : ℕ∞) : WithBot ℕ∞) →
    ∃ W' ⊆ W, IsClosedG W' ∧ IsIrred W' ∧ Free W' ∧ Rotund W' ∧ dim W' = (((k - 1 : ℕ) : ℕ∞) : WithBot ℕ∞)

lemma nat_le_of_dim {k j : ℕ} (h : ((j : ℕ∞) : WithBot ℕ∞) ≤ ((k : ℕ∞) : WithBot ℕ∞)) : j ≤ k := by
  exact_mod_cast WithBot.coe_le_coe.mp h

lemma dim_eq_nat {W : Set (Pt 3)} (h3 : (((3 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ dim W) :
    ∃ k : ℕ, dim W = ((k : ℕ∞) : WithBot ℕ∞) := by
  have h6 := dim_le_six W
  generalize dim W = d at h3 h6 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h3 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exfalso; revert h6; norm_cast
    | coe k => exact ⟨k, rfl⟩

/-- Infinitely many exponential points on a cut threefold remain distinct in the original set. -/
theorem propR (hR2 : LemmaR2)
    (h3 : ∀ V : Set (Pt 3), IsClosedG V → IsIrred V → Free V → Rotund V → dim V = 3 → InfExp V) :
    ∀ V : Set (Pt 3), FreeRotund V → InfExp V := by
  have key : ∀ k : ℕ, ∀ W : Set (Pt 3), IsClosedG W → IsIrred W → Free W → Rotund W →
      dim W = ((k : ℕ∞) : WithBot ℕ∞) → InfExp W := by
    intro k
    induction k with
    | zero =>
      intro W _ _ _ hr hd
      have hge := dim_ge3 hr
      rw [hd] at hge
      have : (3 : ℕ) ≤ 0 := nat_le_of_dim hge
      omega
    | succ k ih =>
      intro W hc hi hf hr hd
      have hge := dim_ge3 hr
      rw [hd] at hge
      have hk3 : 3 ≤ k + 1 := nat_le_of_dim hge
      by_cases hk : k + 1 = 3
      · exact h3 W hc hi hf hr (by rw [hd, hk]; rfl)
      · obtain ⟨W', hW', hc', hi', hf', hr', hd'⟩ := hR2 W hc hi hf hr (k + 1) (by omega) hd
        refine Set.Infinite.mono ?_ (ih W' hc' hi' hf' hr' (by simpa using hd'))
        exact fun _ hz => hW' hz
  intro V ⟨W, hWV, hc, hi, hf, hr⟩
  obtain ⟨k, hk⟩ := dim_eq_nat (dim_ge3 hr)
  refine Set.Infinite.mono ?_ (key k W hc hi hf hr hk)
  exact fun _ hz => hWV hz

end Eac3

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertSum

/-!
# Separate a curve image from a dominant image

Project the surface to the first additive coordinate and the first
character. This pair will be restricted to the graph of the exponential.
-/

open MvPolynomial

namespace Eac3.Inert

def xt (b : BasePoint) : Fin 2 → ℂ := ![addCoords b 0, firstChar b]

/-- The scalar sum assertion for one fixed base. -/
def SumZeroOver (B : Set BasePoint) : Prop :=
  (vanishingIdeal ℂ B).IsPrime →
    ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2 →
    (∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c) →
    (∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c) →
    ∀ s : Finset Exponent, fullSupport s → ∀ a : s → Test,
      (∀ i, a i ∉ vanishingIdeal ℂ B) → ∀ D ∉ vanishingIdeal ℂ B,
      ∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B),
        eval b D ≠ 0 ∧ firstChar b = Complex.exp (addCoords b 0) ∧ sumAt s a b = 0

/-- The image of the first pair is a curve. Proved in DepSum. -/
def SumZeroDependent : Prop :=
  ∀ B : Set BasePoint, vanishingIdeal ℂ (xt '' B) ≠ ⊥ → SumZeroOver B

/-- Over the generic first pair the cover is finite. Proved in InertIndependent. -/
def SumZeroIndependent : Prop :=
  ∀ B : Set BasePoint, vanishingIdeal ℂ (xt '' B) = ⊥ → dimA (addCoords '' B) = 2 → SumZeroOver B

theorem sumZero_of_split (hd : SumZeroDependent) (hi : SumZeroIndependent) : SumZero := by
  intro B ha
  by_cases h : vanishingIdeal ℂ (xt '' B) = ⊥
  · exact hi B h ha
  · exact hd B h

end Eac3.Inert

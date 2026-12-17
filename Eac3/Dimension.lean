/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs
import ThirdParty.OAI.AlgebraicGeometry.DivisorClass.Chern.FiniteTypeDimension

/-! Krull dimension and transcendence degree for affine domains. -/
namespace Eac3

variable (K A : Type) [Field K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]

theorem dim_eq_trdeg : ringKrullDim A = ((Algebra.trdeg K A).toNat : WithBot ℕ∞) :=
  OAI.AlgebraicGeometry.DivisorClass.Chern.FiniteTypeDimension.Construction.finiteType_ringKrullDim_eq_trdeg K A

omit [Algebra.FiniteType K A] in
theorem trdeg_fraction : Algebra.trdeg K (FractionRing A) = Algebra.trdeg K A := by
  have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
  rw [← trdeg_add_eq K A, trdeg_eq_zero (R := A) (A := FractionRing A), add_zero]

theorem dim_eq_trdeg_fraction :
    ringKrullDim A = ((Algebra.trdeg K (FractionRing A)).toNat : WithBot ℕ∞) := by
  rw [trdeg_fraction K A, dim_eq_trdeg K A]

end Eac3

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceNormal

/-!
# The coordinate form of the rational factor case
-/

namespace Eac3

open MvPolynomial

/-- Obtain exponential points from a coordinate factor whose
character is transcendental over the additive field. -/
def RationalSurface : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hi : IsIrred V),
    IsClosedG V → dim V = 3 → DenseIn V F → (∀ m, m ≠ 0 → H2m F m) →
    2 ≤ hv V hi → X 0 ∣ topForm F →
    Transcendental (@Kf 3 V hi.2) (wF V 0) → InfExp V

end Eac3

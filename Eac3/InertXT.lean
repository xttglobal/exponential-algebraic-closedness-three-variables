/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertSplit

/-! The polynomial ring of the plane with coordinates x and t. -/

namespace Eac3.Inert

abbrev XTPoly := MvPolynomial (Fin 2) ℂ

def xtIndex : Fin 2 → SurfaceIndex := ![.inl 0,.inr ()]

lemma xt_eq (b : BasePoint) : b ∘ xtIndex = xt b := by
  funext i
  fin_cases i <;> rfl

end Eac3.Inert

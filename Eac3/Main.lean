/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DenseCone
import Eac3.RealSurface
import Eac3.InertIndependent
import Eac3.QuotientSurface
import Eac3.Curve
import Eac3.Cut
import Eac3.FreeCoordinate

/-!
# Exponential-algebraic closedness in three variables
-/

namespace Eac3

/-- Every free rotund variety in three variables has infinitely many exponential points. -/
theorem eac_three_infinite : ∀ V : Set (Pt 3), FreeRotund V → InfExp V :=
  propR lemmaR2 fun V hc hi hf hr hd =>
    eac_dim3 projPrimeCases dimNotAlg3 (dense_exponential 2) (dense_exponential 3)
      mantovaMasser e2Full normalForm1 hInvariance3 quotientSurface3 dimProjLe
      (case_h2_split otherFactorCase theoremT) trivialLatticeCase V ⟨hc, hi, hf, hr, hd⟩

/-- Zilber's exponential-algebraic closedness conjecture in three variables. -/
theorem eac_three : ∀ V : Set (Pt 3), FreeRotund V → ∃ z, ExpPt V z :=
  fun V hV => (eac_three_infinite V hV).nonempty

end Eac3

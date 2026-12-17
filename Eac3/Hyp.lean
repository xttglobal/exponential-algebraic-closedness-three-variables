/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Change

/-! # The character lattice, plane curves and relative closure -/

open MvPolynomial

namespace Eac3

variable {n : ℕ}

/-- `M_V`, for `V` given with a proof of irreducibility. -/
noncomputable def Mv (V : Set (Pt n)) (hI : IsIrred V) : Set (Fin n → ℤ) := @MV n V hI.2
/-- `h`, for `V` given with a proof of irreducibility. -/
noncomputable def hv (V : Set (Pt n)) (hI : IsIrred V) : ℕ := @hV n V hI.2

/-- `Y = {G = 0} ⊂ C²` is an irreducible plane curve in no rational line. -/
def CurveOK (G : MvPolynomial (Fin 2) ℂ) : Prop := Irreducible G ∧ ∀ a : Fin 2 → ℤ, a ≠ 0 → H2m G a

/-- The Zariski closure in `Gᵏ` of `S`. -/
def closG {k : ℕ} (S : Set (Pt k)) : Set (Pt k) := {x | x ∈ torus k ∧ ∀ f ∈ Iv S, eval x f = 0}

end Eac3

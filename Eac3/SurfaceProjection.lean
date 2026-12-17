/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.FunctionDimension

/-!
# Projection onto the additive coordinates and one torus coordinate
-/

namespace Eac3

abbrev SurfaceIndex := Fin 3 ⊕ Unit

def surfaceProj (x : Pt 3) : SurfaceIndex → ℂ :=
  Sum.elim (zc x) (fun _ => wc x 0)

end Eac3

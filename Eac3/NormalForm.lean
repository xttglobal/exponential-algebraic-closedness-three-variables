/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.NormalLattice
import Eac3.NormalLinear
import Eac3.NormalMV

/-!
# The two unimodular normal forms in dimension three

The first two rows in the rank-two case are characters algebraic over the
additive field.  In the cyclic case the first row is the given generator, so
the leading term of the new equation is a power of the first variable.
-/

namespace Eac3

open Eac3.Normal MvPolynomial

theorem normalForm1 : NormalForm1 := by
  intro V F hV hF hI h
  obtain ⟨A, B, hBA, h0, h1⟩ := rows_of_h_one hI hV.closed.1 h
  have hJ := irred_act A hI hV.closed.1
  refine ⟨A, B, hBA, pull B F, closed_act hBA hV.closed, hJ,
    (dim_act hBA hI hV.closed.1).trans hV.dim3, denseIn_act hBA hF, ?_, ?_⟩
  · exact (MV_single_act hBA hI hV.closed.1 hJ 0).mpr h0
  · exact (MV_single_act hBA hI hV.closed.1 hJ 1).mpr h1

theorem normalFormT : NormalFormT := by
  intro V F hV hF hI m c k hm h hp
  obtain ⟨A, B, hBA, h0⟩ := row_of_generator hI hV.closed.1 m hm h
  have hJ := irred_act A hI hV.closed.1
  refine ⟨A, B, hBA, pull B F, closed_act hBA hV.closed, hJ,
    (dim_act hBA hI hV.closed.1).trans hV.dim3, denseIn_act hBA hF, ?_, ?_⟩
  · apply topForm_pull_power hBA
    rwa [h0]
  · apply MV_generator_act hBA hI hV.closed.1 hJ 0
    rwa [h0]

end Eac3

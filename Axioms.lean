/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3

example : ∀ V : Set (Eac3.Pt 3), Eac3.FreeRotund V → Eac3.InfExp V :=
  Eac3.eac_three_infinite

example : ∀ V : Set (Eac3.Pt 3), Eac3.FreeRotund V → ∃ z, Eac3.ExpPt V z :=
  Eac3.eac_three

#print axioms Eac3.lemmaR2
#print axioms Eac3.propR
#print axioms Eac3.dense_exponential
#print axioms Eac3.Curve.constant_character
#print axioms Eac3.mantovaMasser_free
#print axioms Eac3.mantovaMasser
#print axioms Eac3.Curve.infinite_off
#print axioms Eac3.e2Full
#print axioms Eac3.quotientSurface3
#print axioms Eac3.case_h1
#print axioms Eac3.rank_one_top_split
#print axioms Eac3.case_h2_split
#print axioms Eac3.rationalSurface
#print axioms Eac3.Leg.complex_case
#print axioms Eac3.realTransverseSurface
#print axioms Eac3.nonInertFactor
#print axioms Eac3.Inert.sumZeroDependent
#print axioms Eac3.Inert.sumZeroIndependent
#print axioms Eac3.theoremT
#print axioms Eac3.eac_dim3
#print axioms Eac3.eac_three_infinite
#print axioms Eac3.eac_three

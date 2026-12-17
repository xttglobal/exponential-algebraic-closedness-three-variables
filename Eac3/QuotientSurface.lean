/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceCurve
import Eac3.SurfaceDimension
import Eac3.SurfaceOpen

/-!
# The quotient surface and its additive projection

The dimension bound uses the algebraicity of the first two torus
coordinates directly. Invariance in the third torus coordinate is needed
for the later lift of an exponential point.
-/

namespace Eac3

theorem quotientSurface3 : QuotientSurface3 := by
  intro V F hV hd hi h0 h1 _
  have hdim := Surface.dim_proj hV hd hi h0 h1
  obtain ⟨T,hc,ht,hd',ho⟩ := Surface.exceptional_set hV.closed hi hdim
  exact ⟨hdim,T,hc,ht,hd',ho,Surface.plane_curve_or_dense (closG_irred hV.closed.1 hi)
    (Surface.addFree_proj hV.closed.1 hV.free.1)⟩

end Eac3

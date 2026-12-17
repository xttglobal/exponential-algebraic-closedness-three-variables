/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealCharts
import Eac3.RealDrift
import Eac3.RationalSurface
import Eac3.LegReduction

/-!
# Real directions and factors outside the character lattice

Fix the character and the family of lines using the common gradient.
The chart solver now fixes the accuracy and the minimum relative radius.
Arbitrarily distant patches meet both demands.
-/

namespace Eac3
open RealCase

theorem realTransverseSurface : RealTransverseSurface := by
  intro V F hi hc hd hF _ hh hm q hq hdvd hs hn hdeg
  obtain ⟨H,g,m,T,C,ξ,K,J,hg,hC,hl,hξ,hK,hJ,hcharts⟩ :=
    real_charts hi hc hd hF hh hm hq hdvd hs hn (degree_at_zero hdeg)
  obtain ⟨η,D,hη,hD,hsolve⟩ := solve_chart hg hC hl hξ hK hJ
  apply unbounded_sheet
  intro B
  obtain ⟨a,L,W,r,M,ha,hB,hM,hr,h0,hgood,hL,hgrad,hW⟩ := hcharts D η B hD hη
  exact ⟨a,r,L,hB,hsolve a L W r M ha hM hr h0 hgood hL hgrad hW⟩

theorem nonInertFactor : NonInertFactor :=
  nonInertFactor_of_real rationalSurface realTransverseSurface

theorem trivialLatticeCase : TrivialLatticeCase := trivialLatticeCase_of_nonInert nonInertFactor

theorem otherFactorCase : OtherFactorCase := otherFactorCase_of_nonInert nonInertFactor

end Eac3

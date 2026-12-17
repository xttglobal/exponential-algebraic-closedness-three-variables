/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepCurve
import Eac3.DepPhase

/-!
# The aligned case with dependent first additive and torus coordinates

Choose an exponential first pair so that a point above it has no zero
subsum. The fibre through that point contains a curve. On this curve at
least one phase difference is nonconstant by the support condition, so
the finite exponential sum has a zero off the excluded divisor.
-/

open MvPolynomial

namespace Eac3.Inert

theorem sumZeroDependent : SumZeroDependent := by
  intro B hdep hp hd ha ht s hs a hn D hD
  obtain ⟨b,hb,he,hbD,hgood⟩ := avoid_subsums hp hd ha ht hn hD
  obtain ⟨P,hP,hle,hlt,h1,hx,hc⟩ := fibre_prime hp hd ha hdep hb
  have hDP : D ∉ P := fun h => hbD (hlt.le h)
  obtain ⟨i,j,hij⟩ := phase_difference hs hP hlt hx hc
  obtain ⟨v,hv,hvD,hzero⟩ :=
    curve_zero hP h1 hlt.le hDP a (fun l : s => phasePoly l) i j hij hgood
  obtain ⟨hvx,hvt⟩ := same_pair hx hc hv
  refine ⟨v,fun Q hQ => hv Q (hle hQ),hvD,by rw [hvt,he,hvx],?_⟩
  simpa only [sumAt,exp_phasePoly] using hzero

end Eac3.Inert

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegComplex
import Eac3.SurfaceTrichotomy

/-!
# Reduction to the real, transverse factor

The remaining factor has a Zariski-dense set of real zeros and is not a
rational linear form. The first torus coordinate is transcendental over
the additive field, and projection along every rational direction with
first coordinate one is generically finite on the component at infinity.
-/

namespace Eac3

open MvPolynomial Eac3.Normal Surface Leg

/-- Construct exponential points near a real component at
infinity after a transverse character has been chosen. -/
def RealTransverseSurface : Prop :=
  ∀ (V : Set (Pt 3)) (F : AddPoly) (hi : IsIrred V), IsClosedG V → dim V = 3 →
    DenseIn V F → (∀ m, m ≠ 0 → H2m F m) → 2 ≤ hv V hi → Pi.single 0 1 ∉ Mv V hi →
    ∀ q : AddPoly, Irreducible q → q ∣ topForm F → ¬ SparseReal q →
    (∀ m, m ≠ 0 → ¬ Associated q (linForm m)) →
    (∀ b c : ℚ, 0 < (shear b c q).degreeOf 0) → InfExp V

lemma Leg.pull_nonrational {A B : Matrix (Fin 3) (Fin 3) ℤ} {q : AddPoly}
    (hBA : B * A = 1) (hq : Irreducible q)
    (hn : ∀ m, m ≠ 0 → ¬ Associated q (linForm m)) :
    ∀ m, m ≠ 0 → ¬ Associated (pull B q) (linForm m) := by
  intro m hm ha
  have he : pull A (linForm m) = linForm (Matrix.vecMul m A) := by
    apply MvPolynomial.funext
    intro z
    rw [eval_pull,eval_linForm,dot_vecMul,eval_linForm]
  have hd := map_dvd (pull A) ha.symm.dvd
  rw [he,pull_inv hBA] at hd
  have hm' := vecMul_ne_zero hBA hm
  exact hn _ hm' ((hq.dvd_iff.mp hd).resolve_left (linForm_not_unit hm'))

theorem nonInertFactor_of_real (hr : RationalSurface) (ht : RealTransverseSurface) :
    NonInertFactor := by
  intro V F hi hc hd hF h2 hh q hq hdvd hn
  by_cases hs : SparseReal q
  · exact complex_case hi hc hd hF hh hq hdvd hn hs
  by_cases hnr : ∀ m, m ≠ 0 → ¬ Associated q (linForm m)
  · obtain ⟨A,B,hBA,hc',hj,hd',hF',hm',hq',hdvd',hs',htr⟩ :=
      normal_change hi hc hd hF hh hq hdvd hn
    have hh' : 2 ≤ hv (act A '' V) hj := by rwa [hv_act hBA hi hc.1 hj]
    exact infExp_of_act A B hBA V hc.1
      (ht _ _ hj hc' hd' hF' (h2_act hBA h2) hh' hm' _ hq' hdvd' (mt hs'.mp hs)
        (pull_nonrational hBA hq hnr) htr)
  push Not at hnr
  obtain ⟨m,hm,ha⟩ := hnr
  obtain ⟨A,B,hBA,hc',hj,hd',hF',h2',hh',hq',ht'⟩ :=
    rational_normal_form hi hc hd hF h2 hdvd hn hm ha
  exact infExp_of_act A B hBA V hc.1
    (hr _ _ hj hc' hd' hF' h2' (hh'.symm ▸ hh) hq' ht')

end Eac3

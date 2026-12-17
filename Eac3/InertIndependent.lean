/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepSum
import Eac3.InertPropagation
import Eac3.InertGrowth
import Eac3.LegVieta

/-!
# The scalar equation when x and t are algebraically independent

A growing coefficient ratio forces a large root on every sufficiently
large fibre. If the sum were zero-free, the bounds for phase differences
would control *all* roots on an unbounded sequence of fibres. The two
estimates contradict exponential growth.
-/

open MvPolynomial Set Filter
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000

lemma ratio_le_root {P : Polynomial XTPoly} {p : Fin 2 → ℂ} {i : ℕ} {A : ℝ}
    (hdeg : 0 < P.natDegree) (hi : i < P.natDegree)
    (hd : (P.map (eval p)).natDegree = P.natDegree)
    (h : A * ‖eval p P.leadingCoeff‖ ≤ ‖eval p (P.coeff i)‖) :
    ∃ w : ℂ, (P.map (eval p)).IsRoot w ∧
      A ≤ (P.natDegree.choose (P.natDegree-i) : ℝ) * ‖w‖^(P.natDegree-i) := by
  let Q := P.map (eval p)
  have hQ : 0 < Q.natDegree := by rwa [show Q.natDegree = _ from hd]
  have hne : Q ≠ 0 := fun h0 => by rw [h0,Polynomial.natDegree_zero] at hQ; omega
  obtain ⟨w,hw,hmax⟩ := Leg.max_root_bound hQ
  have hh := hmax i (by rw [show Q.natDegree = _ from hd]; exact hi.le)
  have hl : Q.leadingCoeff = eval p P.leadingCoeff := by
    rw [Polynomial.leadingCoeff,show Q.natDegree = _ from hd,Polynomial.leadingCoeff]
    exact Polynomial.coeff_map _ _
  have hp := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hne)
  rw [show Q.natDegree = _ from hd] at hh
  refine ⟨w,hw,le_of_mul_le_mul_left (a := ‖Q.leadingCoeff‖) ?_ hp⟩
  refine le_trans ?_ hh
  rw [hl,mul_comm,show Q.coeff i = _ from Polynomial.coeff_map _ _]
  exact h

theorem sumZeroIndependent : SumZeroIndependent := by
  classical
  intro B he hA hp hd ha ht s hs a hcoeff G hG
  obtain ⟨i,_,_⟩ := hs 0 1 (by simp)
  have : Nonempty ↥s := ⟨i⟩
  let e := fun j : s => j.val
  have hinj : Function.Injective e := Subtype.val_injective
  by_contra! hz
  have hn : ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), eval b G ≠ 0 →
      firstChar b = Complex.exp (addCoords b 0) → total Finset.univ e a b ≠ 0 := by
    intro b hb hbg he'
    simpa only [total,term,e,exp_phase,sumAt] using hz b hb hbg he'
  obtain ⟨Y,P,D,hD,hdeg,_,hreg,hY,j,x,c,hj,hx,hc,hgrow⟩ := xt_growth hp hd he hA
  have hpath : PathType x := hx
  have hpoly := propagate hpath hp hd he ha ht hinj hcoeff hG hn
  obtain ⟨K,hK,hbound⟩ := span_bound hs hY
  let m := P.natDegree - j
  let L := (P.natDegree.choose m : ℝ) * K^m
  refine growth_impossible (m := m) (L := L) hc ?_ hpoly
  filter_upwards [hgrow,hpath.central hD] with R hr hd' M hm hM
  obtain ⟨hdeg',_,hlift⟩ := hreg _ hd'
  obtain ⟨w,hw,hh⟩ := ratio_le_root hdeg hj hdeg' hr
  obtain ⟨b,hb,hx',hb'⟩ := hlift w hw
  have hw' := hbound hm (hM b hb hx')
  rw [hb'] at hw'
  refine hh.trans ?_
  unfold L
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' m) (by positivity)

theorem sumZero : SumZero := sumZero_of_split sumZeroDependent sumZeroIndependent

end Eac3.Inert

namespace Eac3
theorem theoremT : TheoremT := theoremT_of_sumZero Inert.sumZero
end Eac3

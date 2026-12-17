/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CurveOrbit
import Eac3.CurveValues

/-!
# The curve projection theorem without multiplicative freeness

For a constant character, changes of logarithm at a fixed torus point
give infinitely many values of the corresponding linear form. Match
one of these values at a base point outside any given finite set.
The difference of the two vectors lies in the character kernel.
-/

namespace Eac3

theorem Curve.constant_character {n : ℕ} {V : Set (Pt n)}
    (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = n) (ha : AddFree V)
    (hb : dimA (zc '' V) = 1) {m : Fin n → ℤ} (hm : m ≠ 0)
    {c : ℂ} (hchar : ∀ x ∈ V, wpow m (wc x) = c) : InfExp V := by
  intro hfin
  obtain ⟨x,hx⟩ := hi.1
  obtain ⟨z,hz,hout,u,hu,he⟩ := Curve.match_log hi ha (w := wc x) (hc.1 hx) hm hfin
  have hv : dot m (z - u) = 0 := by
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
    exact he.symm
  have h := Curve.sweep_subset_pair hc hi hd hb hm hchar hv
  refine hout ((Curve.mem_pair z (cexp z)).mp (h ⟨z,hz,x,hx,1,?_⟩))
  apply Prod.ext
  · rfl
  funext i
  change wc x i * Complex.exp (((1 : ℂ) • (z - u)) i) = Complex.exp (z i)
  rw [← hu, one_smul, Pi.sub_apply]
  change Complex.exp (u i) * Complex.exp (z i - u i) = _
  rw [← Complex.exp_add, add_sub_cancel]

/-- Mantova and Masser's curve case in dimension three. The multiplicatively free case follows from EAC21. -/
theorem mantovaMasser : MantovaMasser := by
  intro V hc hi hd ha hb
  by_cases hf : MulFree V
  · exact mantovaMasser_free V hc hi hd ⟨ha,hf⟩ hb
  unfold MulFree at hf
  push Not at hf
  obtain ⟨m,hm,c,_,hchar⟩ := hf
  exact Curve.constant_character hc hi (by simpa using hd) ha hb hm hchar

end Eac3

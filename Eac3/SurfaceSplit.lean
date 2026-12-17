/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.NormalForm

/-!
# Choosing the factor for the rank-one case

If every irreducible factor of the top form is the fixed character's
linear form up to a scalar, additive freeness forces its multiplicity
to be at least two.
-/

open MvPolynomial

namespace Eac3

lemma power_degree_ge_two {n : ℕ} {m : Fin n → ℤ} {F : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible F) (h : H2m F m) {c : ℂ} (hc : c ≠ 0) {k : ℕ}
    (hk : topForm F = C c * linForm m ^ k) : 2 ≤ k := by
  have hhom : (linForm m).IsHomogeneous 1 := by
    apply IsHomogeneous.sum
    exact fun r _ => (isHomogeneous_X _ _).C_mul _
  have ht : (topForm F).IsHomogeneous k := by
    rw [hk]
    simpa only [one_mul] using (hhom.pow k).C_mul c
  have hd : F.totalDegree = k :=
    (homogeneousComponent_isHomogeneous _ F).inj_right ht (topForm_ne_zero hi.ne_zero)
  have he := sum_homogeneousComponent F
  unfold topForm at hk
  rw [hd] at he hk
  by_contra! hsmall
  interval_cases k
  · rw [Finset.sum_range_one, hk, pow_zero, mul_one] at he
    exact hi.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map (C : ℂ →+* MvPolynomial (Fin n) ℂ))
  · rw [Finset.sum_range_succ, Finset.sum_range_one, homogeneousComponent_zero, hk, pow_one] at he
    apply h (-(F.coeff 0) / c)
    intro z hz
    change eval z F = 0 at hz
    rw [← he, map_add, map_mul, eval_C, eval_C, eval_linForm] at hz
    rw [eq_div_iff hc, mul_comm]
    linear_combination hz

lemma rank_one_top_split {n : ℕ} {m : Fin n → ℤ} {F : MvPolynomial (Fin n) ℂ}
    (hi : Irreducible F) (h : H2m F m) :
    (∃ q, Irreducible q ∧ q ∣ topForm F ∧ ¬ Associated q (linForm m)) ∨
      ∃ (c : ℂ) (k : ℕ), c ≠ 0 ∧ 2 ≤ k ∧ topForm F = C c * linForm m ^ k := by
  by_cases hb : ∃ q, Irreducible q ∧ q ∣ topForm F ∧ ¬ Associated q (linForm m)
  · exact Or.inl hb
  push Not at hb
  obtain ⟨u, k, hu, hPk, -⟩ := factor_pow (topForm_ne_zero hi.ne_zero) hb
  obtain ⟨c, hc, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  exact Or.inr ⟨c, k, hc.ne_zero, power_degree_ge_two hi h hc.ne_zero hPk, hPk⟩

theorem case_h2_split (hOther : OtherFactorCase) (hT : TheoremT)
    (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hV : HypV V) (hF : DenseIn V F) (hI : IsIrred V)
    (h2 : hv V hI = 2) : InfExp V := by
  have hH2 := h2_of_free hF hV.free.1
  obtain ⟨m, hm, hMV⟩ := MV_rank_one hI hV.closed.1 h2
  rcases rank_one_top_split hF.1 (hH2 m (primitive_ne_zero hm)) with hb | ⟨c,k,hc,hk,hPk⟩
  · exact hOther V F hI m hV.closed hV.free hV.rotund hV.dim3 hF hH2 hm hMV hb
  obtain ⟨A, B, hBA, F', hcl', hI', hdim', hd', htop', hMV'⟩ :=
    normalFormT V F hV hF hI m c k hm hMV hPk
  exact infExp_of_act A B hBA V hV.closed.1
    (hT (act A '' V) F' hI' c k hcl' (free_act hBA hV.closed.1 hV.free)
      (rotund_act hBA hV.closed.1 hV.rotund) hdim' hd' hc hk htop' hMV')

end Eac3

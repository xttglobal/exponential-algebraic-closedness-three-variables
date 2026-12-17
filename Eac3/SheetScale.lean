/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeRootLocal

/-!
# Complex rescaling at infinity

The affine equation evaluated at y/t and multiplied by the appropriate
power of t extends to a polynomial in t and y. Its value at t = 0 is
the top homogeneous part.
-/

open MvPolynomial Filter Topology

namespace Eac3.Sheet

variable {n : ℕ}

noncomputable def scaled (F : MvPolynomial (Fin n) ℂ) (t : ℂ) (y : Fin n → ℂ) : ℂ :=
  ∑ j ∈ Finset.range (F.totalDegree + 1), t ^ (F.totalDegree - j) *
    eval y (homogeneousComponent j F)

lemma analytic_scaled (F : MvPolynomial (Fin n) ℂ) (p : ℂ × (Fin n → ℂ)) :
    AnalyticAt ℂ (fun x : ℂ × (Fin n → ℂ) => scaled F x.1 x.2) p := by
  unfold scaled
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (analyticAt_fst.pow _).mul
    ((EAC21.analyticAt_eval_base (homogeneousComponent j F) p.2).comp analyticAt_snd)

lemma continuous_scaled (F : MvPolynomial (Fin n) ℂ) :
    Continuous (fun x : ℂ × (Fin n → ℂ) => scaled F x.1 x.2) :=
  continuous_iff_continuousAt.mpr fun p => (analytic_scaled F p).continuousAt

lemma scaled_zero (F : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    scaled F 0 y = eval y (topForm F) := by
  unfold scaled
  rw [Finset.sum_eq_single F.totalDegree]
  · simp [topForm]
  · intro j hj hne
    have h := Finset.mem_range.mp hj
    have hp : F.totalDegree - j ≠ 0 := by omega
    simp [zero_pow hp]
  · simp

lemma scaled_eq (F : MvPolynomial (Fin n) ℂ) {t : ℂ} (ht : t ≠ 0) (y : Fin n → ℂ) :
    scaled F t y = t ^ F.totalDegree * eval (t⁻¹ • y) F := by
  unfold scaled
  conv_rhs =>
    enter [2,2]
    rw [← sum_homogeneousComponent F]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ F.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [(homogeneousComponent_isHomogeneous j F).eval_smul, ← mul_assoc, inv_pow, ← div_eq_mul_inv]
  congr 1
  rw [eq_div_iff (pow_ne_zero j ht), ← pow_add, Nat.sub_add_cancel hj']

lemma off_discriminant {D : MvPolynomial (Fin n) ℂ} {b : Fin n → ℂ}
    (hb : eval b (topForm D) ≠ 0) :
    ∀ᶠ p : ℂ × (Fin n → ℂ) in 𝓝 (0,b), p.1 ≠ 0 → eval (p.1⁻¹ • p.2) D ≠ 0 := by
  have hn : scaled D 0 b ≠ 0 := by rwa [scaled_zero]
  filter_upwards [((continuous_scaled D).continuousAt (x := (0,b))).eventually_ne hn] with p hp ht
  rw [scaled_eq D ht] at hp
  exact right_ne_zero_of_mul hp

end Eac3.Sheet

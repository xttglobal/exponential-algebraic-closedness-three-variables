/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ProjectionCases

/-!
# A lattice direction avoiding finitely many leading forms

The scaled evaluation at the inverse radial parameter zero is the leading
form. A single neighbourhood of a lattice direction therefore gives upper
and lower bounds for every polynomial in a finite collection.
-/

open MvPolynomial Metric Set Filter Topology

namespace Eac3.Cone

variable {n : ℕ}

lemma lattice_direction [NeZero n] (S : Finset (MvPolynomial (Fin n) ℂ))
    (hS : ∀ p ∈ S, p ≠ 0) :
    ∃ b : Fin n → ℂ, b ≠ 0 ∧ (∀ i, ∃ t : ℤ, b i = t * (2 * Real.pi * Complex.I)) ∧
      ∀ p ∈ S, eval b (topForm p) ≠ 0 := by
  let P := X (0 : Fin n) * ∏ p ∈ S, topForm p
  have hP : P ≠ 0 := mul_ne_zero (X_ne_zero _) <|
    Finset.prod_ne_zero_iff.mpr fun p hp => topForm_ne_zero (hS p hp)
  let f := fun t : ℤ => (t : ℂ) * (2 * Real.pi * Complex.I)
  have hf : Function.Injective f := by
    intro t u h
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have := Real.pi_pos.ne'
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast this)) Complex.I_ne_zero
    exact_mod_cast (mul_right_cancel₀ hne h : (t : ℂ) = u)
  by_contra! h
  apply hP
  apply MvPolynomial.funext_set (fun _ => Set.range f)
    (fun _ => Set.infinite_range_of_injective hf)
  intro b hb
  rw [map_zero, show P = _ from rfl, map_mul, eval_X, map_prod]
  by_cases hn : b = 0
  · simp [hn]
  obtain ⟨p, hp, he⟩ := h b hn (fun i => by
    obtain ⟨t,ht⟩ := hb i trivial
    exact ⟨t, ht.symm⟩)
  rw [Finset.prod_eq_zero hp he, mul_zero]

noncomputable def radial (p : MvPolynomial (Fin n) ℂ) (x : ℝ × (Fin n → ℂ)) : ℂ :=
  ∑ j ∈ Finset.range (p.totalDegree + 1),
    (x.1 : ℂ) ^ (p.totalDegree - j) * eval x.2 (homogeneousComponent j p)

lemma radial_cont (p : MvPolynomial (Fin n) ℂ) : Continuous (radial p) := by
  unfold radial
  apply continuous_finsetSum
  intro j _
  exact ((Complex.continuous_ofReal.comp continuous_fst).pow _).mul
    ((MvPolynomial.continuous_eval _).comp continuous_snd)

lemma radial_zero (p : MvPolynomial (Fin n) ℂ) (b : Fin n → ℂ) :
    radial p (0,b) = eval b (topForm p) := by
  unfold radial
  rw [Finset.sum_eq_single p.totalDegree]
  · simp [topForm]
  · intro j hj hne
    have h := Finset.mem_range.mp hj
    have hp : p.totalDegree - j ≠ 0 := by omega
    simp [zero_pow hp]
  · simp

lemma eval_radial (p : MvPolynomial (Fin n) ℂ) {t : ℝ} (ht : 0 < t) (b : Fin n → ℂ) :
    eval (t • b) p = (t : ℂ) ^ p.totalDegree * radial p (t⁻¹,b) := by
  unfold radial
  rw [← Complex.coe_smul, Finset.mul_sum]
  conv_lhs => rw [← sum_homogeneousComponent p, map_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hj' : j ≤ p.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [(homogeneousComponent_isHomogeneous j p).eval_smul]
  simp only [Complex.ofReal_inv, ← mul_assoc]
  congr 1
  rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ ht'), ← pow_add, Nat.add_sub_of_le hj']

lemma radial_neighbourhood (S : Finset (MvPolynomial (Fin n) ℂ)) (b : Fin n → ℂ)
    (hb : ∀ p ∈ S, eval b (topForm p) ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε > 0, ∀ x : ℝ × (Fin n → ℂ), dist x (0,b) < ε →
      ∀ p ∈ S, 1 ≤ C * ‖radial p x‖ ∧ ‖radial p x‖ ≤ C := by
  classical
  let R := fun p => ‖radial p (0,b)‖
  obtain ⟨M,hM⟩ := (S.image (fun p => R p + (R p)⁻¹)).exists_le
  let C := max M 1 + 1
  have hc : 1 ≤ C := by unfold C; linarith [le_max_right M 1]
  have he : ∀ᶠ x in 𝓝 ((0 : ℝ),b), ∀ p ∈ S, 1 ≤ C * ‖radial p x‖ ∧ ‖radial p x‖ ≤ C := by
    rw [Finset.eventually_all]
    intro p hp
    have hr : 0 < R p := norm_pos_iff.mpr (by rw [radial_zero]; exact hb p hp)
    have hm : R p + (R p)⁻¹ ≤ M := hM _ (Finset.mem_image_of_mem _ hp)
    have hr1 : 1 < C * R p := by
      rw [← div_lt_iff₀ hr, one_div]
      unfold C
      linarith [le_max_left M 1]
    have hr2 : R p < C := by
      unfold C
      linarith [le_max_left M 1, inv_pos.mpr hr]
    have ht := (radial_cont p).norm.tendsto ((0 : ℝ), b)
    filter_upwards [((tendsto_const_nhds (x := C)).mul ht).eventually_const_lt hr1,
      ht.eventually_lt_const hr2] with x hx hy
    exact ⟨hx.le, hy.le⟩
  obtain ⟨ε,hε,he'⟩ := Metric.eventually_nhds_iff.mp he
  exact ⟨C,hc,ε,hε,fun _ h => he' h⟩

end Eac3.Cone

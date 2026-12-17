/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertSweep
import Eac3.ConeRootBound

/-!
# Uniform tests on all sheets

Use a single exponential upper and lower bound for all nonzero
coefficients in a polynomial relation. Cauchy's bound for roots and
the same bound for the reverse polynomial give simultaneous control
of a regular function and, if nonzero, its reciprocal.
-/

open Filter Metric MvPolynomial
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 600000

lemma uniform_finset {I : Type} (s : Finset I) (P : I → ℝ → ℂ → Prop)
    (hmono : ∀ i M N z, M ≤ N → P i M z → P i N z)
    (h : ∀ i ∈ s, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in sweep, P i (Real.exp (C*p.1)) p.2) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in sweep, ∀ i ∈ s, P i (Real.exp (C*p.1)) p.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,le_rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨C,hC,hc⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨D,hD,hd⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    filter_upwards [sweep_bounds,hc,hd] with p hp hi hs j hj
    have hp' : 0 ≤ p.1 := by linarith [hp.1]
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hmono _ _ _ _ (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp')) hi
    exact hmono _ _ _ _ (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp')) (hs j hj')

lemma exp_bound_large {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) : 2 ≤ Real.exp (C*R) := by
  nlinarith [Real.add_one_le_exp (C*R)]

lemma root_control {Q : Polynomial ℂ} {M : ℝ} {w : ℂ} (hm : 2 ≤ M)
    (hQ : Q ≠ 0) (hw : Q.IsRoot w) (hn : w ≠ 0)
    (hb : ∀ j, Q.coeff j ≠ 0 → 1 ≤ M * ‖Q.coeff j‖ ∧ ‖Q.coeff j‖ ≤ M) :
    ‖w‖ ≤ M^3 ∧ 1 ≤ M^3 * ‖w‖ := by
  have hu {P : Polynomial ℂ} {v : ℂ} (hp : P ≠ 0) (hv : P.IsRoot v)
      (h : ∀ j, P.coeff j ≠ 0 → 1 ≤ M * ‖P.coeff j‖ ∧ ‖P.coeff j‖ ≤ M) : ‖v‖ ≤ M^3 := by
    have hl := Cone.root_upper (N := 0) (show 1 ≤ M by linarith) le_rfl hp
      (fun j hj => by simpa using h j hj) hv
    simp only [pow_zero,mul_one] at hl
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg M)]
  refine ⟨hu hQ hw hb,(inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)).mp ?_⟩
  rw [← norm_inv]
  exact hu (mt Polynomial.reverse_eq_zero.mp hQ) (Cone.inverse_root hn hw)
    (fun j => by rw [Polynomial.coeff_reverse]; exact hb _)

variable {B : Set BasePoint} {x : ℂ → ℂ}
    (hv : ∀ P : XTPoly, P ≠ 0 → Moderate (fun z => eval (expPair (x z)) P))

include hv in
lemma uniform_coeff (P : Polynomial XTPoly) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in sweep, ∀ j,
      (P.map (eval (expPair (x p.2)))).coeff j ≠ 0 →
      1 ≤ Real.exp (C*p.1) * ‖(P.map (eval (expPair (x p.2)))).coeff j‖ ∧
      ‖(P.map (eval (expPair (x p.2)))).coeff j‖ ≤ Real.exp (C*p.1) := by
  obtain ⟨C,hC,h⟩ := uniform_finset P.support
    (fun j M z => 1 ≤ M * ‖eval (expPair (x z)) (P.coeff j)‖ ∧
      ‖eval (expPair (x z)) (P.coeff j)‖ ≤ M)
    (fun _ _ _ _ h h' => ⟨h'.1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),h'.2.trans h⟩)
    (fun j hj => (hv _ (Polynomial.mem_support_iff.mp hj)).bounds)
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp j
  rw [Polynomial.coeff_map]
  intro hn
  exact hp j (Polynomial.mem_support_iff.mpr (fun hz => hn (by rw [hz,map_zero])))

include hv in
lemma uniform_test (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) (G : Test) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in sweep, ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B),
      xt b = expPair (x p.2) → Controlled B (Real.exp (C*p.1)) b G := by
  by_cases hm : G ∈ vanishingIdeal ℂ B
  · refine ⟨1,le_rfl,Eventually.of_forall fun p b hb _ => ⟨?_,fun h => (h hm).elim⟩⟩
    have hh := mem_zeroLocus_iff.mp hb G hm
    rw [aeval_eq_eval] at hh
    rw [hh,norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨P,D,hD,hdeg,hrel,hgood⟩ := xt_relation hp hd he G
  obtain ⟨E,hE,havoid⟩ := xt_exclude hp hd he hm
  obtain ⟨C,hC,hb⟩ := uniform_coeff hv P
  obtain ⟨_,_,hD'⟩ := hv D hD
  obtain ⟨_,_,hE'⟩ := hv E hE
  refine ⟨3*C,by linarith,?_⟩
  filter_upwards [sweep_bounds,hb,hD',hE'] with p hp' hb' hd' he' b hmem hx
  have hn := havoid b hmem (by rw [hx]; exact he'.1)
  have hQ : (P.map (eval (expPair (x p.2)))) ≠ 0 := by
    have hh := (hgood _ hd'.1).1
    intro hz
    rw [hz,Polynomial.natDegree_zero] at hh
    omega
  have hr := hrel _ hmem
  rw [hx] at hr
  have hu := root_control (exp_bound_large hC hp'.1) hQ hr hn hb'
  have heq : Real.exp (3*C*p.1) = Real.exp (C*p.1) ^ 3 := by
    rw [mul_assoc,← Real.exp_nat_mul]; norm_num
  rw [heq]
  exact ⟨hu.1,fun _ => hu.2⟩

include hv in
lemma uniform_tests (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) (T : Finset Test) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in sweep, ∀ G ∈ T, ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B),
      xt b = expPair (x p.2) → Controlled B (Real.exp (C*p.1)) b G :=
  uniform_finset T (fun G M z => ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B),
    xt b = expPair (x z) → Controlled B M b G)
    (fun _ _ _ _ h h' b hb hx => (h' b hb hx).mono h)
    (fun G _ => uniform_test hv hp hd he G)

end Eac3.Inert

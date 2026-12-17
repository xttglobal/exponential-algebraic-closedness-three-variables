/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegSlope
import Eac3.LegVieta

/-!
# One slope always occurs

For positive u, the largest of the slopes to the leading term controls
the logarithm of the largest root modulus, in both directions.  The
upper bound follows from the leading term and a competing term.  The
lower bound follows from the coefficient realizing that slope.
-/

namespace Eac3.Leg

open Polynomial

private lemma remove_gap {j k : ℕ} (hjk : j < k) {a C : ℝ}
    (hC : 0 ≤ C) (h : ((k : ℝ) - j) * a ≤ C) : a ≤ C := by
  rcases le_total a 0 with hn | hp
  · exact hn.trans hC
  have hh : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j + 1 ≤ k from hjk)
  exact (le_mul_of_one_le_left hp (by linarith : 1 ≤ (k : ℝ) - j)).trans h

lemma slope_mul (d : ℕ → ℕ) {j k : ℕ} (hjk : j < k) (u : ℝ) :
    ((k : ℝ) - j) * ((slope d j k : ℝ) * u) = ((d j : ℝ) - d k) * u := by
  have hz : (k : ℝ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hjk.ne')
  unfold slope
  push_cast
  field_simp

variable {p : ℂ[X]} {x : ℂ} {u L : ℝ} {d : ℕ → ℕ} {k : ℕ}

lemma root_slope_upper (hp : p.natDegree = k) (hk : 0 < k)
    (hr : p.IsRoot x) (hx : x ≠ 0)
    (hb : ∀ i ∈ p.support, |Real.log ‖p.coeff i‖ - d i * u| ≤ L) (hL : 0 ≤ L) :
    ∃ j ∈ p.support.erase k, Real.log ‖x‖ - (slope d j k : ℝ) * u ≤
      2 * L + Real.log p.support.card := by
  subst k
  have hp0 : p ≠ 0 := by intro h; simp [h] at hk
  have hh := natDegree_mem_support_of_ne_zero hp0
  obtain ⟨j,hj,hj',he⟩ := competing_term hr hx hh
  have hlt := lt_of_le_of_ne (le_natDegree_of_mem_supp _ hj) hj'
  refine ⟨j,Finset.mem_erase.mpr ⟨hj',hj⟩,remove_gap hlt ?_ ?_⟩
  · exact add_nonneg (by positivity) (Real.log_natCast_nonneg _)
  rw [log_term hh hx,log_term hj hx] at he
  rw [mul_sub,slope_mul d hlt]
  linarith [(abs_le.mp (hb _ hh)).1,(abs_le.mp (hb _ hj)).2]

lemma root_slope_lower (hp : p.natDegree = k) (hk : 0 < k)
    (h0 : p.coeff 0 ≠ 0)
    (hb : ∀ i ∈ p.support, |Real.log ‖p.coeff i‖ - d i * u| ≤ L) (hL : 0 ≤ L) :
    ∃ x : ℂ, p.IsRoot x ∧ x ≠ 0 ∧ ∀ j ∈ p.support.erase k,
      (slope d j k : ℝ) * u - Real.log ‖x‖ ≤ 2 * L + k * Real.log 2 := by
  subst k
  have hp0 : p ≠ 0 := by intro h; simp [h] at hk
  have hh := natDegree_mem_support_of_ne_zero hp0
  obtain ⟨w,hw,hmax⟩ := max_root_bound hk
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact h0 ((coeff_zero_eq_eval_zero _).trans hw)
  refine ⟨w,hw,hw0,fun j hj => ?_⟩
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
  have hle := le_natDegree_of_mem_supp _ hj
  have hlt := lt_of_le_of_ne hle hne
  have hu : ‖p.coeff j‖ ≤ ‖p.leadingCoeff‖ *
      ((2 : ℝ) ^ p.natDegree * ‖w‖ ^ (p.natDegree - j)) := by
    refine (hmax j hle).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_two_pow p.natDegree (p.natDegree - j)
  have hlog := Real.log_le_log (norm_pos_iff.mpr (mem_support_iff.mp hj)) hu
  have hw' := norm_ne_zero_iff.mpr hw0
  have hl' := norm_ne_zero_iff.mpr (leadingCoeff_ne_zero.mpr hp0)
  rw [Real.log_mul hl' (by positivity),Real.log_mul (by positivity) (pow_ne_zero _ hw'),
    Real.log_pow,Real.log_pow,Nat.cast_sub hle,← coeff_natDegree] at hlog
  apply remove_gap hlt (add_nonneg (by positivity)
    (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))))
  rw [mul_sub,slope_mul d hlt]
  linarith [(abs_le.mp (hb _ hh)).2,(abs_le.mp (hb _ hj)).1]

theorem dominant_slope (s : Finset ℕ) (d : ℕ → ℕ) (k : ℕ) :
    ∃ a : ℚ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : ℂ[X]) (u L : ℝ), 0 ≤ u → 0 ≤ L → p.support = s → p.natDegree = k →
        0 < k → p.coeff 0 ≠ 0 →
        (∀ j ∈ s, |Real.log ‖p.coeff j‖ - d j * u| ≤ L) →
        ∃ x : ℂ, p.IsRoot x ∧ x ≠ 0 ∧ |Real.log ‖x‖ - (a : ℝ) * u| ≤ 2 * L + C := by
  by_cases hne : (s.erase k).Nonempty
  · obtain ⟨i,hi,him⟩ := Finset.exists_max_image _ (fun j => slope d j k) hne
    have hc := Real.log_natCast_nonneg s.card
    have hck : 0 ≤ (k : ℝ) * Real.log 2 :=
      mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
    refine ⟨slope d i k,Real.log s.card + k * Real.log 2,add_nonneg hc hck,?_⟩
    intro p u L hu hL hs hp hk h0 hb
    subst s
    obtain ⟨x,hx,hx0,hl⟩ := root_slope_lower hp hk h0 hb hL
    obtain ⟨j,hj,hj'⟩ := root_slope_upper hp hk hx hx0 hb hL
    have he := mul_le_mul_of_nonneg_right (Rat.cast_le (K := ℝ) |>.mpr (him j hj)) hu
    refine ⟨x,hx,hx0,abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [hl i hi]
    · linarith
  · refine ⟨0,0,le_rfl,?_⟩
    intro p u L hu hL hs hp hk h0 _
    exact (hne ⟨0,Finset.mem_erase.mpr ⟨hk.ne,hs ▸ mem_support_iff.mpr h0⟩⟩).elim

end Eac3.Leg

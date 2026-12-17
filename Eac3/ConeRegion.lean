/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeScale

/-!
# A convex open cone with simultaneous polynomial bounds

We dilate the lattice direction so that the entire open ball of radius
twice the radial parameter is in the good neighbourhood after scaling.
The closed ball of radius once that parameter then lies in the cone.
-/

open MvPolynomial Metric Set

namespace Eac3.Cone

variable {n : ℕ}

def region (a : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {z | ∃ s : ℝ, 1 ≤ s ∧ z ∈ ball (s • a) (2 * s)}

lemma region_open (a : Fin n → ℂ) : IsOpen (region a) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨s,hs,hz⟩
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds hz) (fun _ h => ⟨s,hs,h⟩)

lemma in_region (a : Fin n → ℂ) (s : ℝ) (hs : 1 ≤ s) :
    closedBall ((s : ℂ) • a) (1 * s) ⊆ region a := by
  rw [Complex.coe_smul]
  exact fun _ hz => ⟨s,hs,closedBall_subset_ball (by linarith) hz⟩

lemma region_nonempty (a : Fin n → ℂ) : (region a).Nonempty :=
  ⟨_,in_region a 1 le_rfl (mem_closedBall_self (by norm_num))⟩

lemma region_convex (a : Fin n → ℂ) : Convex ℝ (region a) := by
  rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ u v hu hv huv
  refine ⟨u * s + v * t, ?_, ?_⟩
  · nlinarith
  rw [mem_ball, add_smul, mul_smul, mul_smul]
  refine lt_of_le_of_lt (dist_add_add_le _ _ _ _) ?_
  rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
  rw [mem_ball] at hx hy
  rcases hu.eq_or_lt with hu' | hu'
  · rw [← hu', zero_add] at huv
    rw [← hu', huv]
    linarith
  nlinarith [mul_lt_mul_of_pos_left hx hu', mul_le_mul_of_nonneg_left hy.le hv]

lemma good_scale {ε : ℝ} (hε : 0 < ε) {b : Fin n → ℂ} (hb : b ≠ 0) :
    ∃ m : ℕ, 1 ≤ (m : ℝ) ∧ 1 ≤ ‖(m : ℝ) • b‖ ∧ 2 < (m : ℝ) * ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1 : ℝ) (max (1 / ‖b‖) (2 / ε)))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ (norm_pos_iff.mpr hb), div_lt_iff₀ hε] at hm
  refine ⟨m, hm.1.le, ?_, hm.2.2⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact hm.2.1.le

lemma near_direction {ε : ℝ} (b : Fin n → ℂ) {M : ℝ}
    (hM : 1 ≤ M) (hm : 2 < M * ε) {s : ℝ} (hs : 1 ≤ s)
    {z : Fin n → ℂ} (hz : z ∈ ball (s • M • b) (2*s)) :
    dist (((s * M)⁻¹, (s * M)⁻¹ • z) : ℝ × (Fin n → ℂ)) (0,b) < ε := by
  have hs' : 0 < s := by linarith
  have ht : 0 < s * M := by positivity
  rw [Prod.dist_eq, max_lt_iff]
  constructor
  · change dist ((s*M)⁻¹) 0 < ε
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity), inv_lt_iff_one_lt_mul₀ ht]
    nlinarith [mul_lt_mul_of_pos_left hm hs']
  · change dist ((s * M)⁻¹ • z) b < ε
    rw [mem_ball, ← mul_smul] at hz
    have he := dist_smul₀ ((s * M)⁻¹) z ((s*M) • b)
    rw [inv_smul_smul₀ ht.ne', Real.norm_of_nonneg (by positivity)] at he
    rw [he, inv_mul_lt_iff₀ ht]
    nlinarith [mul_lt_mul_of_pos_left hm hs']

lemma region_bounds [NeZero n] (S : Finset (MvPolynomial (Fin n) ℂ))
    (hS : ∀ p ∈ S, p ≠ 0) :
    ∃ (a : Fin n → ℂ) (Q : ℝ) (N : ℕ), (∀ i, ∃ t : ℤ, a i = t * (2 * Real.pi * Complex.I)) ∧
      1 ≤ ‖a‖ ∧ 1 ≤ Q ∧ ∀ s : ℝ, 1 ≤ s → ∀ z ∈ ball (s • a) (2*s), ∀ p ∈ S,
        1 ≤ Q * ‖eval z p‖ ∧ ‖eval z p‖ ≤ Q * s^N := by
  obtain ⟨b,hb,hl,hp⟩ := lattice_direction S hS
  obtain ⟨C,hC,ε,hε,he⟩ := radial_neighbourhood S b hp
  obtain ⟨m,hm,ha,hmε⟩ := good_scale hε hb
  let M := (m : ℝ)
  let N := S.sup totalDegree
  have hM : 1 ≤ M := hm
  have hQ : C ≤ C * M ^ N := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hM)
  refine ⟨M • b, C * M ^ N, N, ?_, ha, hC.trans hQ, ?_⟩
  · intro i
    obtain ⟨u,hu⟩ := hl i
    refine ⟨(m : ℤ) * u,?_⟩
    simp only [Pi.smul_apply, Complex.real_smul, M, hu, Complex.ofReal_natCast, Int.cast_mul,
      Int.cast_natCast, mul_assoc]
  intro s hs z hz p hps
  have hclose := near_direction b hM hmε hs hz
  obtain ⟨hlo,hhi⟩ := he _ hclose p hps
  have ht : 1 ≤ s * M := one_le_mul_of_one_le_of_one_le hs hM
  have ht' : 0 < s * M := by linarith
  have heq := eval_radial p ht' ((s*M)⁻¹ • z)
  rw [smul_inv_smul₀ ht'.ne'] at heq
  rw [heq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht'.le]
  constructor
  · refine hlo.trans (mul_le_mul hQ ?_ (norm_nonneg _) (by linarith))
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ht)
  · calc
      _ ≤ (s * M)^N * C := mul_le_mul (pow_le_pow_right₀ ht (Finset.le_sup hps)) hhi
        (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow]; ring

end Eac3.Cone

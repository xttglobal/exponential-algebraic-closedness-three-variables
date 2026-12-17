/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetBalls

/-!
# A logarithmic rate for a sheet at its central direction

The perturbation of the rescaled equation is at most a constant times
the inverse radius. Factoring the limiting polynomial at its isolated
root bounds a fixed power of the distance by that same order.
-/

open MvPolynomial Filter Topology Metric

namespace Eac3.Sheet

lemma log_rate {f : ℝ → ℝ} (h : ∀ R, 0 ≤ f R)
    {k : ℕ} {C : ℝ} (he : ∀ᶠ R in atTop, f R ^ k ≤ C * R⁻¹) :
    Tendsto (fun R => f R * Real.log R) atTop (𝓝 0) := by
  have ht : Tendsto (fun R => C * (Real.log R ^ k / R)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one,mul_zero] using
      (((isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1) one_pos).tendsto_div_nhds_zero).const_mul C)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he,ht.eventually_lt_const (pow_pos hε k),eventually_ge_atTop 1] with R hR ht hR'
  have hl := Real.log_nonneg hR'
  rw [dist_zero_right,Real.norm_of_nonneg (mul_nonneg (h _) hl)]
  by_contra! h'
  apply ht.not_ge
  calc
    ε ^ k ≤ (f R * Real.log R)^k := pow_le_pow_left₀ hε.le h' _
    _ ≤ (C * R⁻¹) * Real.log R ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hR (pow_nonneg hl _)
    _ = _ := by rw [div_eq_mul_inv]; ring

variable {n : ℕ} {F : MvPolynomial (Fin (n+1)) ℂ}
  {a : Fin n → ℂ} {w : ℂ} {x : ℝ → ℂ}

set_option maxHeartbeats 550000 in
lemma perturb_bound (hx : Tendsto x atTop (𝓝 w))
    (he : ∀ᶠ R : ℝ in atTop, eval ((R:ℂ) • (Fin.cons (x R) a : Fin (n+1) → ℂ)) F = 0) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ‖eval (Fin.cons (x R) a) (topForm F)‖ ≤ C * R⁻¹ := by
  let y := fun R => (Fin.cons (x R) a : Fin (n+1) → ℂ)
  have hy : Tendsto y atTop (𝓝 (Fin.cons w a : Fin (n+1) → ℂ)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => simp [y]
  obtain ⟨K,S,hS,hK⟩ :=
    (analytic_scaled F (0,Fin.cons w a)).hasStrictFDerivAt.exists_lipschitzOnWith
  refine ⟨K,?_⟩
  have ht := (inv_scale.prodMk_nhds hy).eventually hS
  have ht' := ((tendsto_const_nhds (x := (0:ℂ))).prodMk_nhds hy).eventually hS
  filter_upwards [ht,ht',he,eventually_gt_atTop 0] with R hR hR' hr hr'
  have hn : (R:ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hr'.ne')
  have hz : scaled F (R:ℂ)⁻¹ (y R) = 0 := by
    rw [scaled_eq _ hn,inv_inv]
    exact mul_eq_zero_of_right _ hr
  have hb := hK.dist_le_mul _ hR' _ hR
  change dist (scaled F 0 (y R)) (scaled F (R:ℂ)⁻¹ (y R)) ≤
    (K:ℝ) * dist ((0:ℂ),y R) ((R:ℂ)⁻¹,y R) at hb
  simpa [hz,scaled_zero,Prod.dist_eq,Complex.norm_real,Real.norm_of_nonneg hr'.le,max_eq_left (inv_nonneg.mpr hr'.le),y] using hb

set_option maxHeartbeats 550000 in
lemma isolated_rate
    (hi : ∀ᶠ z in 𝓝 w, eval (Fin.cons z a) (topForm F) = 0 → w = z)
    (hx : Tendsto x atTop (𝓝 w))
    (he : ∀ᶠ R : ℝ in atTop, eval ((R:ℂ) • (Fin.cons (x R) a : Fin (n+1) → ℂ)) F = 0)
    (hw : w.re = 0) :
    Tendsto (fun R => |(x R).re| * Real.log R) atTop (𝓝 0) := by
  let P := (finSuccEquiv ℂ n (topForm F)).map (eval a)
  have hP : P ≠ 0 := by
    intro hp
    obtain ⟨z,hz,hz'⟩ := ((hi.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ z in 𝓝[≠] w, z ≠ w from self_mem_nhdsWithin)).exists
    apply hz'
    apply Eq.symm
    apply hz
    rw [← eval_first]
    change P.eval z = 0
    rw [hp,Polynomial.eval_zero]
  obtain ⟨Q,hPQ,hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP w
  have hQ0 : 0 < ‖Q.eval w‖ := norm_pos_iff.mpr (mt Polynomial.dvd_iff_isRoot.mpr hQ)
  obtain ⟨C,hC⟩ := perturb_bound hx he
  let k := P.rootMultiplicity w
  let d := ‖Q.eval w‖ / 2
  have hd : 0 < d := half_pos hQ0
  have hq : ∀ᶠ R in atTop, d < ‖Q.eval (x R)‖ :=
    ((Q.continuous.tendsto _).comp hx).norm.eventually (lt_mem_nhds (half_lt_self hQ0))
  apply log_rate (fun _ => abs_nonneg _) (k := k) (C := C/d)
  filter_upwards [hC,hq] with R h1 h2
  have hn : |(x R).re| ≤ ‖x R - w‖ := by
    simpa [hw] using Complex.abs_re_le_norm (x R-w)
  have hb : ‖x R-w‖^k * ‖Q.eval (x R)‖ ≤ C * R⁻¹ := by
    rw [← eval_first] at h1
    change ‖P.eval (x R)‖ ≤ _ at h1
    rw [hPQ,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,norm_mul,norm_pow] at h1
    exact h1
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hn k) h2.le hd.le (by positivity)).trans hb

end Eac3.Sheet

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegEncode

/-!
# Choosing a strip of arguments uniformly away from finitely many rays
-/

namespace Eac3.RealCase
noncomputable section
open Metric

def phase (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma phase_norm {z : ℂ} (hz : z ≠ 0) : ‖phase z‖ = 1 := by
  rw [phase,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

lemma phase_norm_le (z : ℂ) : ‖phase z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [phase,hz]
  · exact (phase_norm hz).le

lemma phase_mul (z : ℂ) : (‖z‖ : ℂ) * phase z = z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [phase,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

lemma phase_dist (z w : ℂ) : ‖z‖ * dist (phase z) (phase w) ≤ 2 * ‖z-w‖ := by
  calc
    _ = ‖(‖z‖ : ℂ) * (phase z - phase w)‖ := by
      rw [dist_eq_norm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    _ = ‖z - w + ((‖w‖ : ℂ) - (‖z‖ : ℂ)) * phase w‖ := by
      rw [mul_sub,phase_mul,sub_mul,phase_mul]
      congr 1
      ring
    _ ≤ ‖z-w‖ + ‖((‖w‖ : ℂ) - (‖z‖ : ℂ)) * phase w‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,two_mul]
      exact add_le_add_right (le_trans (mul_le_of_le_one_right (abs_nonneg _) (phase_norm_le w))
        (abs_norm_sub_norm_le z w)) _

def samples (i : ℕ) := phase (1 + (i:ℂ)*Complex.I)

lemma samples_unit (i : ℕ) : ‖samples i‖ = 1 := by
  apply phase_norm
  intro h
  have := congrArg Complex.re h
  simp at this

lemma samples_injective : Function.Injective samples := by
  intro i j h
  let x := (1 + (i:ℂ)*Complex.I)
  let y := (1 + (j:ℂ)*Complex.I)
  have hx : x ≠ 0 := by intro h; have := congrArg Complex.re h; simp [x] at this
  have hy : y ≠ 0 := by intro h; have := congrArg Complex.re h; simp [y] at this
  have hn := norm_ne_zero_iff.mpr hx
  change x / (‖x‖ : ℂ) = y / (‖y‖ : ℂ) at h
  rw [div_eq_div_iff (by exact_mod_cast hn)
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hy))] at h
  have he := congrArg Complex.re h
  simp [x,y,Complex.mul_re] at he
  have he' := congrArg Complex.im h
  simp [x,y,Complex.mul_im] at he'
  change ‖y‖ = ‖x‖ at he
  change (i:ℝ) * ‖y‖ = (j:ℝ) * ‖x‖ at he'
  rw [he] at he'
  exact_mod_cast mul_right_cancel₀ hn he'

lemma ray_separation (N : ℕ) : ∃ d : ℝ, 0 < d ∧
    ∀ S : Finset ℂ, S.card ≤ N → ∃ β : ℂ, ‖β‖ = 1 ∧ ∀ z ∈ S, 2*d ≤ dist β (phase z) := by
  classical
  let I := Finset.range (N+1)
  obtain ⟨ε,hε,hgap⟩ := Leg.finite_gap (I ×ˢ I) (fun p => dist (samples p.1) (samples p.2))
  refine ⟨ε / 4,by positivity,fun S hS => ?_⟩
  by_contra! h
  choose a ha hd using fun i => h (samples i) (samples_unit i)
  have hcard : S.card < I.card := by simp [I]; omega
  obtain ⟨i,hi,j,hj,hij,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := a)
    hcard (fun i _ => ha i)
  have hlt : dist (samples i) (samples j) < ε := by
    have h1 := hd i
    rw [he] at h1
    linarith [dist_triangle_right (samples i) (samples j) (phase (a j)),hd j]
  exact hij (samples_injective (dist_eq_zero.mp (hgap (i,j)
    (Finset.mem_product.mpr ⟨hi,hj⟩) (by simpa only [abs_of_nonneg dist_nonneg] using hlt))))

def param (β u : ℂ) : ℂ := β * Complex.exp u

lemma param_norm {β : ℂ} (hβ : ‖β‖ = 1) (u : ℂ) : ‖param β u‖ = Real.exp u.re := by
  rw [param,norm_mul,hβ,one_mul,Complex.norm_exp]

lemma param_phase {β : ℂ} (hβ : ‖β‖ = 1) (u : ℂ) :
    phase (param β u) = β * Complex.exp ((u.im:ℂ) * Complex.I) := by
  rw [phase,param_norm hβ,Complex.ofReal_exp,div_eq_iff (Complex.exp_ne_zero _),mul_assoc,
    ← Complex.exp_add,add_comm,Complex.re_add_im]
  rfl

lemma sector (N : ℕ) : ∃ d δ : ℝ, 0 < d ∧ 0 < δ ∧
    ∀ S : Finset ℂ, S.card ≤ N → ∃ β : ℂ, ‖β‖ = 1 ∧
      ∀ u : ℂ, |u.im| < δ → ∀ z ∈ S, d * (‖param β u‖ + ‖z‖) ≤ ‖param β u - z‖ := by
  obtain ⟨d,hd,hsep⟩ := ray_separation N
  have hc : ContinuousAt (fun t : ℝ => Complex.exp ((t:ℂ)*Complex.I)) 0 := by fun_prop
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp hc d hd
  refine ⟨d/4,δ,by positivity,hδ,fun S hS => ?_⟩
  obtain ⟨β,hβ,h⟩ := hsep S hS
  refine ⟨β,hβ,fun u hu z hz => ?_⟩
  have hd' : dist (phase (param β u)) β < d := by
    rw [param_phase hβ,dist_eq_norm,← mul_sub_one,norm_mul,hβ,one_mul]
    simpa [dist_eq_norm] using hnear (show dist u.im 0 < δ by simpa using hu)
  have hg : d ≤ dist (phase (param β u)) (phase z) := by
    linarith [dist_triangle_left β (phase z) (phase (param β u)),h z hz]
  have h1 := (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans (phase_dist (param β u) z)
  rw [dist_comm] at hg
  have h2 := (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans (phase_dist z (param β u))
  rw [norm_sub_rev] at h2
  linarith

end
end Eac3.RealCase

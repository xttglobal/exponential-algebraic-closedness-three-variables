/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegFixed
import Eac3.LegShear

/-!
# Exponential points on large sheared balls

For a prescribed pair of slopes it suffices to find a sheet on which
the real part of the first coordinate and the radius both dominate the
logarithm of the scale. Every polynomial test needs only two-sided
power bounds.
-/

namespace Eac3.Leg

open Metric Filter MvPolynomial

variable {V : Set (Pt 3)} {F : AddPoly} {b c : ℚ} {a : Plane} {f : Plane → ℂ}

lemma log_small {m c : ℝ} (hm : 0 < m) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, m * Real.log R ≤ c * R := by
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.isLittleO_log_id_atTop.bound
    (div_pos hc hm)] with R hR h
  have hR0 : 0 < R := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hR),id_eq,Real.norm_of_nonneg hR0.le] at h
  calc
    _ ≤ m * (c / m * R) := mul_le_mul_of_nonneg_left h hm.le
    _ = _ := by rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']

lemma analytic_shift {U : Set Plane} (hf : AnalyticOnNhd ℂ f U) (b c : ℚ) :
    ∀ i, AnalyticOnNhd ℂ (fun z => shift b c (Fin.cons (f z) z) i) U := by
  intro i
  have h (j : Fin 2) : AnalyticOnNhd ℂ (fun z : Plane => z j) U :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).analyticOnNhd _
  fin_cases i
  · exact hf
  · exact (h 0).add ((analyticOnNhd_const (v := (b : ℂ))).mul hf)
  · exact (h 1).add ((analyticOnNhd_const (v := (c : ℂ))).mul hf)

lemma large_sheet (hc : IsClosedG V) {P Q : Equation} {k l : ℕ} {H : Finset AddPoly}
    {N : ℕ} {K B : ℝ} (hK : 0 < K) (hB : 0 < B)
    (hj : ∀ᶠ R : ℝ in atTop, ∀ z : Fin 3 → ℂ, eval z F = 0 →
      (∀ G ∈ H, (R ^ N)⁻¹ ≤ ‖eval z G‖ ∧ ‖eval z G‖ ≤ R ^ N) →
      B * Real.log R ≤ (z 0).re →
      Joint V P Q k l b c (expBase z) (z 0).re (K * Real.log R))
    {δ d : ℝ} (hδ : 0 < δ) (hd : 0 < d)
    (hs : ∀ᶠ R : ℝ in atTop, ∃ (a : Plane) (f : Plane → ℂ), (∀ i, (a i).re = 0) ∧
      AnalyticOnNhd ℂ f (ball a (δ * R)) ∧
      ∀ v ∈ ball a (δ * R), d * R ≤ (f v).re ∧ eval (shift b c (Fin.cons (f v) v)) F = 0 ∧
      ∀ G ∈ H, (R ^ N)⁻¹ ≤ ‖eval (shift b c (Fin.cons (f v) v)) G‖ ∧
        ‖eval (shift b c (Fin.cons (f v) v)) G‖ ≤ R ^ N) : InfExp V := by
  classical
  intro hfin
  obtain ⟨T,hT⟩ := (hfin.image (fun z => (z 0).re)).bddAbove
  have ht : ∀ᶠ R : ℝ in atTop, T < d * R := by
    filter_upwards [eventually_gt_atTop (T / d)] with R h
    rwa [← div_lt_iff₀' hd]
  have hw := log_small (m := 16 * (K + Real.pi + 1)) (by positivity) hδ
  obtain ⟨R,hR,hg,hR',hB',hT',a,f,ha,hf,hf'⟩ := (hj.and (hw.and
    ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)).and
    ((log_small hB hd).and (ht.and hs))))).exists
  have hL : 0 < K * Real.log R := mul_pos hK (by linarith)
  have hr : 8 * (K * Real.log R + Real.pi + 1) ≤ δ * R / 2 := by
    nlinarith [Real.pi_pos]
  let Z := fun v : Plane => shift b c (Fin.cons (f v) v)
  have hr' : 2 * (δ * R / 2) = δ * R := by ring
  rw [← hr'] at hf hf'
  have hJ (v) (hv : v ∈ ball a (2 * (δ * R / 2))) :
      Joint V P Q k l b c (expBase (Z v)) (Z v 0).re (K * Real.log R) := by
    obtain ⟨h1,h2,h3⟩ := hf' v hv
    exact hR _ h2 h3 (hB'.trans h1)
  obtain ⟨v,hv,he⟩ := fixed (Z := Z) hc ha hL hr (analytic_shift hf b c)
    (fun _ _ => ⟨rfl,rfl⟩) hJ
  exact (hT'.trans_le (hf' v hv).1).not_ge (hT ⟨Z v,he,rfl⟩)

end Eac3.Leg

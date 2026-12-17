/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetData

/-!
# Sheets on relative balls at infinity

The first coordinate is normalized by the same scale as the other
coordinates. For each large positive real scale, the analytic lift stays
in the selected disk. The lifts tend uniformly to the limiting graph.
-/

open MvPolynomial Set Metric Filter Topology

namespace Eac3

namespace Sheet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} {W : Set E} {F : MvPolynomial (Fin (n+1)) ℂ}
  {D : MvPolynomial (Fin n) ℂ} {w : ℂ} {r : ℝ}

/-- This version also applies to the logarithmic cover of a punctured
disk times a ball of auxiliary parameters. -/
lemma lift_scaled (hD : Simple (MvPolynomial.finSuccEquiv ℂ n F) {y | eval y D ≠ 0})
    (ho : IsOpen W) (hc : Convex ℝ W) (hne : W.Nonempty)
    {t : E → ℂ} {v : E → Fin n → ℂ} (ht : AnalyticOnNhd ℂ t W) (hv : AnalyticOnNhd ℂ v W)
    (h : ∀ p ∈ W, t p ≠ 0 ∧ eval ((t p)⁻¹ • v p) D ≠ 0 ∧
      (∃ x ∈ ball w r, slice F (t p,v p) x = 0) ∧
      ∀ x, dist x w = r → slice F (t p,v p) x ≠ 0) :
    ∃ f : E → ℂ, AnalyticOnNhd ℂ f W ∧ ∀ p ∈ W, f p ∈ ball w r ∧ slice F (t p,v p) (f p) = 0 := by
  obtain ⟨a,ha⟩ := hne
  obtain ⟨x,hx,he⟩ := (h a ha).2.2.1
  let φ := fun p => (t p)⁻¹ • v p
  let P := MvPolynomial.finSuccEquiv ℂ n F
  have hu : IsOpen {y | eval y D ≠ 0} := isOpen_ne_fun (MvPolynomial.continuous_eval D)
    continuous_const
  have hφ : AnalyticOnNhd ℂ φ W :=
    fun p hp => ((ht p hp).inv (h p hp).1).smul (hv p hp)
  have hm : MapsTo φ W {y | eval y D ≠ 0} := fun p hp => (h p hp).2.1
  have he' : (P.map (eval (φ a))).eval ((t a)⁻¹ * x) = 0 := by
    rw [eval_first]
    rw [slice_eval (h a ha).1,smul_cons] at he
    exact he
  obtain ⟨g,hg,hga,hg'⟩ := lift_root hu hD ho hc hm hφ ha he'
  let f := fun p => t p * g p
  have hf : AnalyticOnNhd ℂ f W := ht.mul hg
  have hfa : f a ∈ ball w r := by
    rwa [show f a = t a * g a from rfl,hga,mul_inv_cancel_left₀ (h a ha).1]
  have hr (p) (hp : p ∈ W) : slice F (t p,v p) (f p) = 0 := by
    rw [slice_eval (h p hp).1,smul_cons,show f p = t p * g p from rfl,
      inv_mul_cancel_left₀ (h p hp).1,← eval_first]
    exact hg' p hp
  have htrap := trapped hc.isPreconnected hf.continuousOn ha hfa
    (fun p hp he => (h p hp).2.2.2 _ he (hr p hp))
  exact ⟨f,hf,fun p hp => ⟨htrap p hp,hr p hp⟩⟩

lemma inv_scale : Tendsto (fun R : ℝ => (R : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))

end Sheet

set_option maxHeartbeats 650000 in
theorem sheet_on_balls {n : ℕ} {F q : MvPolynomial (Fin (n+1)) ℂ}
    (hf : Irreducible F) (hq : Irreducible q) (hd : q ∣ topForm F) (hdeg : 0 < degreeOf 0 q)
    (H : Finset (MvPolynomial (Fin (n+1)) ℂ)) (hh : ∀ G ∈ H, ¬F ∣ G) :
    ∃ B : MvPolynomial (Fin (n+1)) ℂ, ¬ q ∣ B ∧ B.IsHomogeneous B.totalDegree ∧
      ∀ w : ℂ, ∀ b : Fin n → ℂ, eval (Fin.cons w b) q = 0 → eval (Fin.cons w b) B ≠ 0 →
      ∃ (δ : ℝ) (N : ℕ) (l : (Fin n → ℂ) → ℂ) (L : ℝ → (Fin n → ℂ) → ℂ),
        0 < δ ∧ l b = w ∧ AnalyticOnNhd ℂ l (ball b δ) ∧
        (∀ v ∈ ball b δ, eval (Fin.cons (l v) v) q = 0) ∧
        (∀ᶠ R : ℝ in atTop, AnalyticOnNhd ℂ (L R) (ball b δ) ∧ ∀ v ∈ ball b δ,
          let y := (R : ℂ) • (Fin.cons (L R v) v : Fin (n+1) → ℂ)
          eval y F = 0 ∧ ∀ G ∈ H, (R^N)⁻¹ ≤ ‖eval y G‖ ∧ ‖eval y G‖ ≤ R^N) ∧
        TendstoUniformlyOn L l atTop (ball b δ) := by
  classical
  obtain ⟨B,D,N,hB,hBh,hD,h⟩ := Sheet.full_test hf hq hd hdeg H hh
  refine ⟨B,hB,hBh,fun w b hw hb => ?_⟩
  obtain ⟨hDb,⟨l,hl,ha,hr,hu⟩,hp⟩ := h w b hw hb
  obtain ⟨δ,r,hδ,_,hl',hi,hh'⟩ := Sheet.disk_data hd hDb hw hl ha hr hu hp
  have hg (t : ℂ) (ht : ‖t‖ < δ) (hn : t ≠ 0) :
      ∃ f : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ f (ball b δ) ∧
        ∀ y ∈ ball b δ, f y ∈ ball w r ∧ Sheet.slice F (t,y) (f y) = 0 := by
    apply Sheet.lift_scaled hD isOpen_ball (convex_ball _ _) ⟨b,mem_ball_self hδ⟩
      (t := fun _ => t) (v := id) analyticOnNhd_const analyticOnNhd_id
    intro y hy
    obtain ⟨h1,h2,h3,_⟩ := hh' t ht hn y hy
    exact ⟨hn,h1,h2,h3⟩
  choose! f hfs using hg
  let L := fun R : ℝ => f (R : ℂ)⁻¹
  have ht : ∀ᶠ R : ℝ in atTop, ‖(R : ℂ)⁻¹‖ < δ ∧ 0 < R :=
    (Sheet.inv_scale.norm.eventually_lt_const (by simpa using hδ)).and (eventually_gt_atTop _)
  refine ⟨δ,N,l,L,hδ,hl,fun v hv => (hl' v (ball_subset_closedBall hv)).1,
    fun v hv => (hl' v (ball_subset_closedBall hv)).2,?_,?_⟩
  · filter_upwards [ht] with R hR
    have hn : (R : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hR.2.ne')
    obtain ⟨hreg,hsol⟩ := hfs _ hR.1 hn
    refine ⟨hreg,fun v hv => ?_⟩
    obtain ⟨hmem,hzero⟩ := hsol v hv
    have he := (Sheet.slice_eval hn _ _).mp hzero
    have hbds := (hh' _ hR.1 hn v hv).2.2.2 _ hmem hn he
    simp only [inv_inv,Complex.norm_real,Real.norm_of_nonneg hR.2.le] at he hbds
    exact ⟨he,hbds⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hlim := Sheet.uniform_roots (fun y hy => (hl' y hy).1.continuousAt) hi hε
    filter_upwards [ht,Sheet.inv_scale.eventually hlim] with R hR hr' v hv
    have hn : (R : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hR.2.ne')
    obtain ⟨hmem,hzero⟩ := (hfs _ hR.1 hn).2 v hv
    exact hr' v (ball_subset_closedBall hv) _ (ball_subset_closedBall hmem) hzero

end Eac3

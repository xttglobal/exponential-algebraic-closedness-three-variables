/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetRamify
import Eac3.SheetRemovable

/-!
# Analytic charts through the divisor at infinity

Restrict the direction to an analytic curve and fill the puncture.
The unique limiting root in the selected disk gives the value on
the entire central fiber.
-/

open Set MvPolynomial Filter Topology Metric

namespace Eac3.Sheet

variable {n e : ℕ} {δ r : ℝ} {w v : ℂ} {b : Fin n → ℂ}
  {F : MvPolynomial (Fin (n+1)) ℂ} {D : MvPolynomial (Fin n) ℂ}

set_option maxHeartbeats 500000 in
lemma slice_limit {G : ℂ × ℂ → ℂ} (he : 0 < e) (hG : ContinuousAt G (0,v))
    (h : ∀ᶠ s : ℂ in 𝓝[≠] 0, G (s,v) ∈ ball w r ∧ slice F (s^e,b) (G (s,v)) = 0) :
    G (0,v) ∈ closedBall w r ∧ eval (Fin.cons (G (0,v)) b) (topForm F) = 0 := by
  have ht : Tendsto (fun s : ℂ => (s,v)) (𝓝[≠] 0) (𝓝 (0,v)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hu : Tendsto (fun s : ℂ => G (s,v)) (𝓝[≠] 0) (𝓝 (G (0,v))) := hG.tendsto.comp ht
  have h1 : Tendsto (fun s : ℂ => s) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h2 := h1.pow e
  rw [zero_pow he.ne'] at h2
  have hpair := (h2.prodMk_nhds (tendsto_const_nhds (x := b))).prodMk_nhds hu
  have hh : IsClosed {x : (ℂ × (Fin n → ℂ)) × ℂ | x.2 ∈ closedBall w r ∧
      slice F x.1 x.2 = 0} :=
    (isClosed_closedBall.preimage continuous_snd).inter
      (isClosed_eq (continuous_slice F) continuous_const)
  have heq := hh.mem_of_tendsto hpair (by
    filter_upwards [h] with z hz
    exact ⟨ball_subset_closedBall hz.1,hz.2⟩)
  obtain ⟨hb,h0⟩ := heq
  refine ⟨hb,?_⟩
  simpa [slice,scaled_zero] using h0

set_option maxHeartbeats 650000 in
theorem extend_ramification {d : ℂ → Fin n → ℂ} {l : (Fin n → ℂ) → ℂ}
    (hd : AnalyticAt ℂ d v) (hD : Simple (finSuccEquiv ℂ n F) {y | eval y D ≠ 0}) (hδ : 0 < δ)
    (hi : ∀ y ∈ closedBall (d v) δ, ∀ x ∈ closedBall w r,
      eval (Fin.cons x y) (topForm F) = 0 → l y = x)
    (h : ∀ t : ℂ, ‖t‖ < δ → t ≠ 0 → ∀ y ∈ ball (d v) δ,
      eval (t⁻¹ • y) D ≠ 0 ∧ (∃ x ∈ ball w r, slice F (t,y) x = 0) ∧
      ∀ x, dist x w = r → slice F (t,y) x ≠ 0) :
    ∃ (e : ℕ) (G : ℂ × ℂ → ℂ), 0 < e ∧ AnalyticAt ℂ G (0,v) ∧
      (∀ᶠ z in 𝓝 v, G (0,z) = l (d z)) ∧
      ∀ᶠ p : ℂ × ℂ in 𝓝 (0,v), p.1 ≠ 0 →
        eval ((p.1^e)⁻¹ • (Fin.cons (G p) (d p.2) : Fin (n+1) → ℂ)) F = 0 := by
  obtain ⟨e,H,he,hH⟩ := ramify hD hδ h
  let J := fun p : ℂ × ℂ => (p.1,d p.2)
  have hJ : AnalyticAt ℂ J (0,v) := analyticAt_fst.prod (hd.comp analyticAt_snd)
  have hb : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,v), p.1 ≠ 0 →
      AnalyticAt ℂ (H ∘ J) p ∧ ‖(H ∘ J) p‖ ≤ r + ‖w‖ := by
    filter_upwards [hJ.eventually_analyticAt,hJ.continuousAt.eventually hH] with p ha hp hp0
    refine ⟨(hp hp0).1.comp ha,?_⟩
    have hr := (mem_ball.mp (hp hp0).2.1).le
    rw [dist_eq_norm] at hr
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left hr _)
  obtain ⟨G,hG,hEq⟩ := removable_parameter hb
  have hs : ∀ᶠ p : ℂ × ℂ in 𝓝 (0,v), p.1 ≠ 0 →
      G p ∈ ball w r ∧ slice F (p.1^e,d p.2) (G p) = 0 := by
    filter_upwards [hEq,hJ.continuousAt.eventually hH] with p hp hp' hp0
    rw [hp hp0]
    exact (hp' hp0).2
  refine ⟨e,G,he,hG,?_,?_⟩
  · have hz : Tendsto (fun z : ℂ => ((0:ℂ),z)) (𝓝 v) (𝓝 (0,v)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hd.continuousAt.eventually (ball_mem_nhds _ hδ),
      hz.eventually hG.eventually_analyticAt,hz.eventually hs.eventually_nhds] with z hy ha hs'
    have ht : Tendsto (fun s : ℂ => (s,z)) (𝓝[≠] 0) (𝓝 (0,z)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
    obtain ⟨hb,hx⟩ := slice_limit he ha.continuousAt (w := w) (r := r) (F := F) (b := d z) (by
      filter_upwards [ht.eventually hs',self_mem_nhdsWithin] with s h h'
      exact h h')
    exact (hi _ (ball_subset_closedBall hy) _ hb hx).symm
  · filter_upwards [hs] with p hp hp0
    exact (slice_eval (pow_ne_zero e hp0) _ _).mp (hp hp0).2

end Eac3.Sheet

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetFactor

/-!
# A uniform disk about one limiting root

On shrinking both the parameter ball and the root disk, the limiting
graph gives the only zero in the closed disk. No perturbed equation
has a zero on the boundary, and its central fiber has a zero inside.
Consequently a continuous lift starting inside cannot leave the disk.
-/

open MvPolynomial Set Metric Filter Topology

namespace Eac3.Sheet

variable {n : ℕ} {F : MvPolynomial (Fin (n + 1)) ℂ} {w : ℂ} {b : Fin n → ℂ}
  {r δ : ℝ} {l : (Fin n → ℂ) → ℂ}

lemma root_in_ball {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hr : 0 < r)
    (hs : ∀ x ∈ sphere w r, ‖f w‖ < ‖f x‖) :
    ∃ x ∈ ball w r, f x = 0 := by
  have hd : Differentiable ℂ (fun x => f (x + w)) := hf.comp (differentiable_id.add_const _)
  obtain ⟨x,hx,he⟩ := root_in_disk hd hr (by
    intro x hx
    rw [zero_add]
    apply hs
    simpa [mem_sphere,dist_eq_norm] using mem_sphere_zero_iff_norm.mp hx)
  exact ⟨x+w,by simpa [mem_ball,dist_eq_norm] using hx,he⟩

lemma slice_ne_boundary (hr : 0 < r)
    (hw : eval (Fin.cons w b) (topForm F) = 0)
    (hi : ∀ x ∈ closedBall w r, eval (Fin.cons x b) (topForm F) = 0 → w = x) :
    ∀ᶠ p : ℂ × (Fin n → ℂ) in 𝓝 (0,b),
      (∃ x ∈ ball w r, slice F p x = 0) ∧
      ∀ x : ℂ, dist x w = r → slice F p x ≠ 0 := by
  have he : ∀ᶠ p : ℂ × (Fin n → ℂ) in 𝓝 (0,b),
      ∀ x ∈ sphere w r, ‖slice F p w‖ < ‖slice F p x‖ := by
    apply (isCompact_sphere w r).eventually_forall_of_forall_eventually
    intro x hx
    have hn : slice F (0,b) x ≠ 0 := by
      intro h
      have hz := hi x (sphere_subset_closedBall hx) (by simpa [slice,scaled_zero] using h)
      exact hr.ne' (by rw [← mem_sphere.mp hx,hz,dist_self])
    apply (isOpen_lt ((continuous_slice F).comp (continuous_fst.prodMk
      (continuous_const (y := w)))).norm (continuous_slice F).norm).mem_nhds
    change ‖slice F (0,b) w‖ < ‖slice F (0,b) x‖
    rw [show slice F (0,b) w = 0 by simpa [slice,scaled_zero] using hw,norm_zero]
    exact norm_pos_iff.mpr hn
  filter_upwards [he] with p hp
  exact ⟨root_in_ball (differentiable_slice F p) hr hp, fun x hx =>
    norm_pos_iff.mp ((norm_nonneg _).trans_lt (hp x hx))⟩

lemma slice_eval {t : ℂ} (ht : t ≠ 0) (x : ℂ) (y : Fin n → ℂ) :
    slice F (t,y) x = 0 ↔ eval (t⁻¹ • Fin.cons x y) F = 0 := by
  rw [slice,scaled_eq F ht,mul_eq_zero_iff_left (pow_ne_zero _ ht)]

lemma trapped {E : Type} [TopologicalSpace E] {W : Set E}
    (hc : IsPreconnected W) {f : E → ℂ} (hf : ContinuousOn f W)
    {p : E} (hp : p ∈ W) (h0 : f p ∈ ball w r)
    (hne : ∀ y ∈ W, dist (f y) w ≠ r) : ∀ y ∈ W, f y ∈ ball w r := by
  intro y hy
  by_contra h
  have hcont : ContinuousOn (fun z => dist (f z) w) W := fun z hz =>
    (hf z hz).tendsto.dist tendsto_const_nhds
  obtain ⟨z,hz,he⟩ := hc.intermediate_value hp hy hcont
    (show r ∈ Icc (dist (f p) w) (dist (f y) w) from
      ⟨(mem_ball.mp h0).le,le_of_not_gt (mt mem_ball.mpr h)⟩)
  exact hne z hz he

/-- Every root in this disk converges to the same graph, uniformly in
the parameters. No single-valued choice has to be made yet. -/
lemma uniform_roots (hl : ∀ y ∈ closedBall b δ, ContinuousAt l y)
    (hi : ∀ y ∈ closedBall b δ, ∀ x ∈ closedBall w r,
      eval (Fin.cons x y) (topForm F) = 0 → l y = x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℂ in 𝓝 0, ∀ y ∈ closedBall b δ, ∀ x ∈ closedBall w r,
      slice F (t,y) x = 0 → dist (l y) x < ε := by
  let K := (closedBall b δ) ×ˢ (closedBall w r)
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have he : ∀ᶠ t : ℂ in 𝓝 0, ∀ a ∈ K, slice F (t,a.1) a.2 = 0 → dist (l a.1) a.2 < ε := by
    apply hk.eventually_forall_of_forall_eventually
    intro a ha
    by_cases hx : slice F (0,a.1) a.2 = 0
    · have h := hi a.1 ha.1 a.2 ha.2 (by simpa [slice,scaled_zero] using hx)
      have hc : ContinuousAt (fun z : ℂ × ((Fin n → ℂ) × ℂ) =>
          dist (l z.2.1) z.2.2) (0,a) :=
        ((hl a.1 ha.1).tendsto.comp (f := fun z : ℂ × ((Fin n → ℂ) × ℂ) => z.2.1)
          (continuous_snd.fst.tendsto ((0 : ℂ),a))).dist
          (continuous_snd.snd.tendsto ((0 : ℂ),a))
      filter_upwards [hc.eventually (gt_mem_nhds (by simpa [h] using hε))] with z hz _
      exact hz
    · have hc : Continuous (fun z : ℂ × ((Fin n → ℂ) × ℂ) => slice F (z.1,z.2.1) z.2.2) := by
        simpa only [Function.comp_def] using
          (continuous_slice F).comp ((continuous_fst.prodMk continuous_snd.fst).prodMk
            continuous_snd.snd)
      filter_upwards [(hc.continuousAt (x := (0,a))).eventually_ne hx] with z hz h
      exact (hz h).elim
  filter_upwards [he] with t ht y hy x hx
  exact ht (y,x) ⟨hy,hx⟩

end Eac3.Sheet

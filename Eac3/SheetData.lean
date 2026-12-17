/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetBounds
import Eac3.SheetDisk

/-!
# Combining the algebraic exclusions on a factor

A homogeneous test on the direction suffices for the projection,
the prescribed polynomial bounds and isolation of a limiting graph.
-/

open MvPolynomial Filter Topology Metric

namespace Eac3.Sheet

variable {n : ℕ} {F q : MvPolynomial (Fin (n + 1)) ℂ}

lemma full_test (hf : Irreducible F) (hq : Irreducible q) (hd : q ∣ topForm F)
    (hdeg : 0 < degreeOf 0 q) (H : Finset (MvPolynomial (Fin (n+1)) ℂ))
    (hh : ∀ G ∈ H, ¬F ∣ G) :
    ∃ (B : MvPolynomial (Fin (n+1)) ℂ) (D : MvPolynomial (Fin n) ℂ) (N : ℕ),
      ¬q ∣ B ∧ B.IsHomogeneous B.totalDegree ∧
      Simple (MvPolynomial.finSuccEquiv ℂ n F) {y | eval y D ≠ 0} ∧
      ∀ w : ℂ, ∀ b : Fin n → ℂ, eval (Fin.cons w b) q = 0 → eval (Fin.cons w b) B ≠ 0 →
        eval b (topForm D) ≠ 0 ∧
        (∃ l : (Fin n → ℂ) → ℂ, l b = w ∧ AnalyticAt ℂ l b ∧
          (∀ᶠ y in 𝓝 b, eval (Fin.cons (l y) y) q = 0) ∧
          ∀ᶠ z : (Fin n → ℂ) × ℂ in 𝓝 (b,w),
            eval (Fin.cons z.2 z.1) (topForm F) = 0 → l z.1 = z.2) ∧
        ∀ᶠ z : ℂ × ((Fin n → ℂ) × ℂ) in 𝓝 (0,b,w), z.1 ≠ 0 →
          let y := z.1⁻¹ • (Fin.cons z.2.2 z.2.1 : Fin (n+1) → ℂ)
          eval y F = 0 → ∀ G ∈ H,
            (‖z.1⁻¹‖^N)⁻¹ ≤ ‖eval y G‖ ∧ ‖eval y G‖ ≤ ‖z.1⁻¹‖^N := by
  have hfd := degree_of_factor hf.ne_zero hd hdeg
  obtain ⟨D,hD,hps⟩ := proj_simple hf hfd
  obtain ⟨B,N,hb,hbh,hbn⟩ := combine_bounds hf hfd hq hdeg H hh
  obtain ⟨S,he,hs⟩ := (FiniteMultiplicity.of_not_isUnit hq.not_isUnit
    (topForm_ne_zero hf.ne_zero)).exists_eq_pow_mul_and_not_dvd
  have hsh := Surface.homogeneous_divisor (homogeneousComponent_isHomogeneous _ F)
    (topForm_ne_zero hf.ne_zero) (show S ∣ topForm F from he ▸ dvd_mul_left S _)
  have hne := bad_product hq (bad_product hq hb (not_dvd_tail hdeg (topForm_ne_zero hD)))
    (bad_product hq hs (not_dvd_pderiv hdeg))
  have hhom := (hbh.mul ((homogeneousComponent_isHomogeneous D.totalDegree D).rename_isHomogeneous
    (f := Fin.succ))).mul (hsh.mul ((Surface.homogeneous_factor hf hd).pderiv (i := 0)))
  refine ⟨_,D,N,hne,self_homogeneous hhom (fun h => hne (by rw [h]; exact dvd_zero _)),
    hps,fun w b hw h => ?_⟩
  simp only [map_mul,mul_ne_zero_iff,tail_eval] at h
  exact ⟨h.1.2,limiting_graph he h.2.1 hw h.2.2,hbn w b h.1.1⟩

/-- All radii and all directions in the indicated balls use the same
root disk. This allows lifting along any simply connected parameter set. -/
lemma disk_data {D : MvPolynomial (Fin n) ℂ} {w : ℂ} {b : Fin n → ℂ}
    {l : (Fin n → ℂ) → ℂ} (hd : q ∣ topForm F)
    (hb : eval b (topForm D) ≠ 0) (hw : eval (Fin.cons w b) q = 0)
    (hl : l b = w) (ha : AnalyticAt ℂ l b)
    (hr : ∀ᶠ y in 𝓝 b, eval (Fin.cons (l y) y) q = 0)
    (hu : ∀ᶠ z : (Fin n → ℂ) × ℂ in 𝓝 (b,w),
      eval (Fin.cons z.2 z.1) (topForm F) = 0 → l z.1 = z.2)
    {P : ℂ × ((Fin n → ℂ) × ℂ) → Prop}
    (hp : ∀ᶠ z : ℂ × ((Fin n → ℂ) × ℂ) in 𝓝 (0,b,w), P z) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧
      (∀ y ∈ closedBall b δ, AnalyticAt ℂ l y ∧ eval (Fin.cons (l y) y) q = 0) ∧
      (∀ y ∈ closedBall b δ, ∀ x ∈ closedBall w r,
        eval (Fin.cons x y) (topForm F) = 0 → l y = x) ∧
      ∀ t : ℂ, ‖t‖ < δ → t ≠ 0 → ∀ y ∈ ball b δ,
        eval (t⁻¹ • y) D ≠ 0 ∧ (∃ x ∈ ball w r, slice F (t,y) x = 0) ∧
        (∀ x, dist x w = r → slice F (t,y) x ≠ 0) ∧
        ∀ x ∈ ball w r, P (t,y,x) := by
  have hu' : ∀ᶠ z : ℂ × ((Fin n → ℂ) × ℂ) in 𝓝 (0,b,w),
      eval (Fin.cons z.2.2 z.2.1) (topForm F) = 0 → l z.2.1 = z.2.2 :=
    (continuous_snd.tendsto ((0 : ℂ),b,w)).eventually hu
  obtain ⟨ρ,hρ,hρ'⟩ := Metric.eventually_nhds_iff.mp (hu'.and hp)
  let r := ρ / 2
  have hrad : 0 < r := half_pos hρ
  have hu'' (y) (hy : dist y b < ρ) (x) (hx : x ∈ closedBall w r) :
      eval (Fin.cons x y) (topForm F) = 0 → l y = x :=
    (hρ' (y := (0,y,x)) (by
      rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_lt_iff,max_lt_iff]
      exact ⟨hρ,hy,(mem_closedBall.mp hx).trans_lt (half_lt_self hρ)⟩)).1
  have h0 : eval (Fin.cons w b) (topForm F) = 0 := by
    obtain ⟨R,hR⟩ := hd
    rw [hR,map_mul,hw,zero_mul]
  have hbs := slice_ne_boundary hrad h0 (fun x hx h =>
    hl.symm.trans (hu'' b (by simpa using hρ) x hx h))
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp (hbs.and (off_discriminant hb))
  obtain ⟨η,hη,hη'⟩ := Metric.eventually_nhds_iff.mp (ha.eventually_analyticAt.and hr)
  let δ := min ρ (min ε η) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : δ < min ρ (min ε η) := half_lt_self (by positivity)
  rw [lt_min_iff,lt_min_iff] at hsmall
  refine ⟨δ,r,hδ,hrad,fun _ hy => hη' ((mem_closedBall.mp hy).trans_lt hsmall.2.2),
    fun y hy => hu'' y ((mem_closedBall.mp hy).trans_lt hsmall.1),?_⟩
  intro t ht ht0 y hy
  obtain ⟨h1,h2⟩ := hε' (y := (t,y)) (by
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right]
    exact ⟨ht.trans hsmall.2.1,(mem_ball.mp hy).trans hsmall.2.1⟩)
  refine ⟨h2 ht0,h1.1,h1.2,fun x hx => ?_⟩
  exact (hρ' (y := (t,y,x)) (by
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_zero_right]
    exact ⟨ht.trans hsmall.1,(mem_ball.mp hy).trans hsmall.1,
      (mem_ball.mp hx).trans (half_lt_self hρ)⟩)).2

end Eac3.Sheet

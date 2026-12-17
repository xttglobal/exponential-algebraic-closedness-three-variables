/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealSection
import Eac3.LegChange

/-!
# Lifting the strip over an arbitrary primitive character

We change the three coordinate pairs by an integral unimodular matrix.
The additive tests are pulled back to the original coordinates. The
inverse matrix acts linearly on the logarithms, preserving the uniform
oscillation bound up to a fixed factor.
-/

namespace Eac3.RealCase
noncomputable section

open Eac3.Leg MvPolynomial Eac3.Normal

abbrev Row := Fin 3 → ℤ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℤ

def transform (A : Mat) (z : ZSpace) : ZSpace := fun i => dot (A i) z

variable {F : AddPoly} {V : Set (Pt 3)} {A B : Mat} {Y : YSpace → ZSpace}
  {U : Set YSpace} {W : ZSpace → ZSpace} {δ M K : ℝ}

lemma inverse (hBA : B * A = 1) (z : ZSpace) : transform B (transform A z) = z := by
  funext i
  unfold transform
  rw [dot_mul,hBA,dot_one]

lemma analytic_transform (A : Mat) (hY : ∀ i, AnalyticOnNhd ℂ (fun y => Y y i) U) :
    ∀ i, AnalyticOnNhd ℂ (fun y => transform A (Y y) i) U := by
  intro i
  exact Finset.univ.analyticOnNhd_fun_sum fun j _ => analyticOnNhd_const.mul (hY j)

lemma differentiable_transform (A : Mat) {x : ZSpace} (hW : DifferentiableAt ℂ W x) :
    DifferentiableAt ℂ (fun w => transform A (W w)) x := by
  apply differentiableAt_pi.mpr
  intro i
  unfold transform dot
  simp only [Fin.sum_univ_three]
  exact (((differentiableAt_pi.mp hW 0).const_mul _).add
    ((differentiableAt_pi.mp hW 1).const_mul _)).add ((differentiableAt_pi.mp hW 2).const_mul _)

def rowSize (p : Row) := ∑ i, |(p i : ℝ)|

lemma dot_re (p : Row) (x : ZSpace) : (dot p x).re = ∑ i, (p i : ℝ) * (x i).re := by
  simp [dot,Complex.re_sum,Complex.mul_re]

lemma dot_bound (p : Row) {x : ZSpace} (h : ∀ i, |(x i).re| ≤ M) :
    |(dot p x).re| ≤ rowSize p * M := by
  rw [dot_re,rowSize,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma dot_bound_sub (p : Row) {x y : ZSpace} (h : ∀ i, |(x i).re - (y i).re| ≤ M) :
    |(dot p x).re - (dot p y).re| ≤ rowSize p * M := by
  rw [dot_re,dot_re,← Finset.sum_sub_distrib,rowSize,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

lemma bounds_dot {D : Set ZSpace} (p : Row) (h : ∀ i, Bounds D (fun w => W w i) M K) :
    Bounds D (fun w => dot p (W w)) (rowSize p*M) (rowSize p*K) :=
  ⟨fun u hu h0 => dot_bound p (fun i => (h i).1 u hu h0),
    fun u hu v hv hd => dot_bound_sub p (fun i => (h i).2 u hu v hv hd)⟩

lemma transport_section (hBA : B*A = 1) (ht : V ⊆ torus 3)
    (h : Section (act A '' V) (Pi.single 0 1) (fun y => transform A (Y y)) U δ (K*M) K W)
    {J : ℝ} (hJ : ∀ i, rowSize (B i) ≤ J) (hK : 1 ≤ K) (hM : 1 ≤ M) :
    Section V (A 0) Y U δ (J*K*M) (J*K) (fun w => transform B (W w)) := by
  refine ⟨fun w hw => differentiable_transform _ (h.1 w hw),?_,?_⟩
  · intro w hw
    obtain ⟨⟨x,hx,he⟩,h0⟩ := h.2.1 w hw
    have hmem := congrArg (act B) he
    rw [act_act B A x (ht hx),hBA,act_one] at hmem
    have he' (z u : ZSpace) :
        act B (mk z (cexp u)) = mk (transform B z) (cexp (transform B u)) := by
      unfold act
      congr 1
      funext i
      exact wpow_cexp _ _
    rw [he',inverse hBA] at hmem
    refine ⟨hmem ▸ hx,?_⟩
    unfold transform
    rw [dot_mul,mul_eq_one_comm.mp hBA,dot_one]
    simpa [dot,Pi.single_apply] using h0
  intro i
  have h1 := mul_le_mul_of_nonneg_right (hJ i) (zero_le_one.trans hK)
  exact (bounds_dot (B i) h.2.2).mono (by rw [← mul_assoc]; gcongr) h1

lemma transport_patch (hBA : B*A = 1) {H : Finset AddPoly} {a : YSpace} {ε : ℝ}
    [DecidableEq AddPoly] (hp : Patch F (H.image (pull A)) Y a U M ε) :
    Patch (pull B F) H (fun y => transform A (Y y)) a U M ε := by
  refine ⟨hp.1,fun y hy => ?_,fun G hG => ?_⟩
  · rw [eval_pull]
    change eval (transform B (transform A (Y y))) F = 0
    rw [inverse hBA]
    exact hp.2.1 y hy
  · have h := hp.2.2 _ (Finset.mem_image_of_mem (pull A) hG)
    simp only [eval_pull] at h
    exact h

theorem character_section (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) {m : Row} (hp : Primitive m) (hm : m ∉ Mv V hi) :
    ∃ (H : Finset AddPoly) (δ ε K : ℝ), (∀ G ∈ H, ¬ F ∣ G) ∧ 0 < δ ∧ 0 < ε ∧ 1 ≤ K ∧
      ∀ (Y : YSpace → ZSpace) (a : YSpace) (U : Set YSpace) (M : ℝ),
        IsOpen U → Convex ℝ U → 1 ≤ M → Patch F H Y a U M ε →
        (∀ i, AnalyticOnNhd ℂ (fun y => Y y i) U) →
        ∃ W, Section V m Y U δ (K*M) K W := by
  classical
  obtain ⟨A,B,hBA,hA⟩ := row_of_primitive m hp
  have hj := irred_act A hi hc.1
  have hm' : Pi.single 0 1 ∉ Mv (act A '' V) hj := by rwa [MV_single_act hBA hi hc.1 hj,hA]
  obtain ⟨H,δ,ε,K,hH,hδ,hε,hK,hsec⟩ := first_section (closed_act hBA hc) hj
    ((dim_act hBA hi hc.1).trans hd) (denseIn_act hBA hF) hm'
  obtain ⟨J,hJ,hJ'⟩ := finite_upper (fun i => rowSize (B i)) (fun _ => 0)
  refine ⟨H.image (pull A),δ,ε,J*K,?_,hδ,hε,one_le_mul_of_one_le_of_one_le hJ hK,?_⟩
  · intro G hG
    obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp hG
    intro hdvd
    have he := map_dvd (pull B) hdvd
    rw [pull_inv (mul_eq_one_comm.mp hBA)] at he
    exact hH _ hD he
  intro Y a U M ho hv hM hpatch hY
  obtain ⟨W,hW⟩ := hsec _ a U M ho hv hM (transport_patch hBA hpatch) (analytic_transform A hY)
  rw [← hA]
  exact ⟨_,transport_section hBA hc.1 hW (fun i => (hJ' i).1) hK hM⟩

end
end Eac3.RealCase

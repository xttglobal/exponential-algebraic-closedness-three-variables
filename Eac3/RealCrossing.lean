/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealWidth

/-!
# A zero followed by a uniformly large value

Suppose a scalar function follows finitely many decreasing affine
functions, up to bounded error and a small common Lipschitz drift.
It changes sign between two fixed multiples of the main scale. It
cannot stay in a fixed bounded interval for long, even if it switches
between the affine functions arbitrarily often.
-/

namespace Eac3.RealCase

open Set

private lemma same_interval {x y s b C p : ℝ} {d : ℝ → ℝ} (hp : 0 < p) (hs : 2*p ≤ s)
    (hd : |d x-d y| ≤ p*|x-y|) (hx : |d x - (s*x+b)| ≤ C) (hy : |d y - (s*y+b)| ≤ C) :
    |x-y| ≤ 2*C/p := by
  have hs0 : 0 ≤ s := by linarith
  have hh : s * |x-y| ≤ p*|x-y| + 2*C := by
    rw [← abs_of_nonneg hs0,← abs_mul,abs_le]
    rw [abs_le] at hd hx hy
    constructor <;> linarith
  rw [le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (x-y))]

theorem crossing {ι : Type} (T : Finset ι) {p C : ℝ} (hp : 0 < p) (hC : 1 ≤ C) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (M : ℝ) (f d : ℝ → ℝ) (s b : ι → ℝ), 1 ≤ M →
      let I := Icc (-(A*M)) (A*M+B)
      ContinuousOn f I → |d 0| ≤ C*M →
      (∀ x ∈ I, ∀ y ∈ I, |d x - d y| ≤ p*|x-y|) →
      (∀ x ∈ I, ∃ i ∈ T, 2*p ≤ s i ∧ |b i| ≤ C*M ∧
        |f x - (d x - (s i*x+b i))| ≤ C) →
      ∃ x : ℝ, |x| ≤ A*M ∧ f x = 0 ∧ ∃ y ∈ Icc 0 B, 2 ≤ |f (x+y)| := by
  let A := (3*C+1)/p
  let L := 2*(C+2)/p
  let B := (T.card:ℝ)*(L+1)+1
  have hC0 : 0 < C := by linarith
  have hA : 0 < A := by unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨A,B,hA,hB,?_⟩
  intro M f d s b hM I hf hd0 hd h
  have hM0 : 0 < M := by linarith
  have ha : 0 < A*M := by positivity
  have ha' : p*(A*M) = (3*C+1)*M := by rw [← mul_assoc]; unfold A; field_simp
  have hc' := mul_le_mul_of_nonneg_left hM hC0.le
  have h0 : (0:ℝ) ∈ I := ⟨by linarith,by linarith⟩
  have hs : Icc (-(A*M)) (A*M) ⊆ I := Icc_subset_Icc_right (by linarith)
  have hu : -(A*M) ∈ I := hs (left_mem_Icc.mpr (by linarith))
  have hv : A*M ∈ I := hs (right_mem_Icc.mpr (by linarith))
  rw [abs_le] at hd0
  have hleft : 0 ≤ f (-(A*M)) := by
    obtain ⟨i,_,h1,h2,h3⟩ := h _ hu
    have h4 := hd _ hu _ h0
    rw [sub_zero,abs_neg,abs_of_pos ha] at h4
    rw [abs_le] at h2 h3 h4
    linarith [mul_le_mul_of_nonneg_right h1 ha.le]
  have hright : f (A*M) ≤ 0 := by
    obtain ⟨i,_,h1,h2,h3⟩ := h _ hv
    have h4 := hd _ hv _ h0
    rw [sub_zero,abs_of_pos ha] at h4
    rw [abs_le] at h2 h3 h4
    linarith [mul_le_mul_of_nonneg_right h1 ha.le]
  obtain ⟨x,hx,hfx⟩ := isPreconnected_Icc.intermediate_value
    (right_mem_Icc.mpr (by linarith : -(A*M) ≤ A*M))
    (left_mem_Icc.mpr (by linarith : -(A*M) ≤ A*M)) (hf.mono hs)
    (show (0:ℝ) ∈ Icc (f (A*M)) (f (-(A*M))) from ⟨hright,hleft⟩)
  refine ⟨x,abs_le.mpr hx,hfx,?_⟩
  by_contra! hbad
  let P := fun (v : ℝ) (i : ι) => 2*p ≤ s i ∧ |d v - (s i*v+b i)| ≤ C+2
  have hsub : Icc x (x+B) ⊆ I := Icc_subset_Icc hx.1 (by linarith [hx.2])
  have hc (v) (hv : v ∈ Icc x (x+B)) : ∃ i ∈ T, P v i := by
    obtain ⟨i,hi,h1,_,h2⟩ := h v (hsub hv)
    have hh := hbad (v-x) ⟨by linarith [hv.1],by linarith [hv.2]⟩
    rw [add_sub_cancel] at hh
    refine ⟨i,hi,h1,?_⟩
    rw [abs_le] at h2 ⊢
    rw [abs_lt] at hh
    constructor <;> linarith
  have hwidth := finite_width_le isPreconnected_Icc (f := id) continuousOn_id T P hL.le hc
    (fun v hv w hw i _ h1 h2 => same_interval hp h1.1 (hd _ (hsub hv) _ (hsub hw)) h1.2 h2.2)
    (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  simp only [id_eq,add_sub_cancel_left] at hwidth
  unfold B at hwidth
  linarith

end Eac3.RealCase

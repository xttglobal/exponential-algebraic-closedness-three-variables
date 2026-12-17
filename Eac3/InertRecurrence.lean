/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertSpan

/-!
# Propagation on a geometric progression

A linear error in the radius and a constant factor in the previous
bound cost only a polynomial in the radius. This contradicts a uniform
exponential lower bound on any fixed power of the quantity estimated.
-/

open Filter Set MvPolynomial
namespace Eac3.Inert

set_option maxHeartbeats 600000

theorem polynomial_subsequence (P : ℝ → ℝ → Prop)
    (hm : ∀ R D E, D ≤ E → P R D → P R E)
    (hstart : ∀ᶠ R in atTop, ∃ D, P R D)
    {L : ℝ} (hstep : ∀ᶠ R in atTop, ∀ D, P R D → P (17/16*R) (6*D + L*R)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ N : ℕ, ∃ᶠ R in atTop, P R (A*R^N) := by
  obtain ⟨R₀,h₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1:ℝ)).and (hstart.and hstep))
  obtain ⟨hR,⟨D,hD⟩,_⟩ := h₀ R₀ le_rfl
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (7:ℝ) (show (1:ℝ) < 17/16 by norm_num)
  have hn : N ≠ 0 := by intro hh; rw [hh,pow_zero] at hN; norm_num at hN
  let A := max 1 (max D L)
  have hA : 1 ≤ A := le_max_left _ _
  have hD' : D ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hL : L ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  let r := fun n : ℕ => (17/16:ℝ)^n * R₀
  have hr (n : ℕ) : R₀ ≤ r n :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hh (n : ℕ) : P (r n) (A*(r n)^N) := by
    induction n with
    | zero =>
      have he : r 0 = R₀ := by simp [r]
      rw [he]
      exact hm _ _ _ (hD'.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hR))) hD
    | succ n ih =>
      have h1 := hR.trans (hr n)
      have ha : 0 ≤ A := by linarith
      have h2 : L*r n ≤ A*(r n)^N :=
        mul_le_mul hL (le_self_pow₀ h1 hn) (by linarith) ha
      have he : r (n+1) = 17/16*r n := by simp only [r,pow_succ']; ring
      rw [he]
      refine hm _ _ _ ?_ ((h₀ _ (hr n)).2.2 _ ih)
      rw [mul_pow (17/16 : ℝ) (r n) N]
      nlinarith [mul_le_mul_of_nonneg_right hN.le (mul_nonneg ha (pow_nonneg
        (by linarith : 0 ≤ r n) N))]
  have ht : Tendsto r atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 17/16)).atTop_mul_const
      (by linarith)
  refine ⟨A,hA,N,?_⟩
  intro he
  obtain ⟨n,hn'⟩ := (ht.eventually he).exists
  exact hn' (hh n)

lemma growth_impossible {P : ℝ → ℝ → Prop} {c L : ℝ} {m : ℕ}
    (hc : 0 < c) (h : ∀ᶠ R in atTop, ∀ D, 0 ≤ D → P R D → Real.exp (c*R) ≤ L*D^m)
    (hp : ∃ A : ℝ, 1 ≤ A ∧ ∃ N : ℕ, ∃ᶠ R in atTop, P R (A*R^N)) : False := by
  obtain ⟨A,hA,N,hp⟩ := hp
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop (N*m) hc).const_mul_left
    (L*A^m)).bound (by norm_num : (0:ℝ) < 1/2)
  apply hp
  filter_upwards [h,hsmall,eventually_ge_atTop (0:ℝ)] with R hR hs hR' hp'
  have h1 := hR _ (by positivity : 0 ≤ A*R^N) hp'
  rw [mul_pow,← mul_assoc,← pow_mul] at h1
  simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hs
  linarith [(le_abs_self _).trans hs,Real.exp_pos (c*R)]

lemma finite_differences {I : Type} [Fintype I] (e : I → Exponent)
    {F : Set BasePoint} (hF : F.Finite) : ∃ D, ∀ b ∈ F, Differences e b D := by
  let v := fun p : BasePoint × I × I =>
    ‖eval p.1 (phase (e p.2.1)) - eval p.1 (phase (e p.2.2))‖
  obtain ⟨D,hD⟩ := ((hF.prod (finite_univ (α := I × I))).image v).bddAbove
  exact ⟨D,fun b hb i j => hD ⟨(b,i,j),⟨hb,mem_univ _⟩,rfl⟩⟩

end Eac3.Inert

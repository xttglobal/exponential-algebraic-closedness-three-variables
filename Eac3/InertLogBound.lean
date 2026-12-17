/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertIsolate
import Eac3.InertHarnack

/-!
# Comparing every real phase with the logarithm of the sum

The supremum bound from elimination is used only on a very small disk.
The half-plane estimate for a logarithm then gives a pointwise bound.
The error is linear in the logarithm of the polynomial bound.
-/

open MvPolynomial Set Metric
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 700000

variable {I : Type} [Fintype I] {B : Set BasePoint} {e : I → Exponent} {a : I → Test}
    {x : ℂ → ℂ} {f : ℂ → BasePoint} {r M : ℝ} {c : ℂ}

lemma log_total_upper {b : BasePoint} {L : ℝ} (hm : 2 ≤ M) (hn : (Fintype.card I : ℝ) ≤ M)
    (hcoeff : ∀ i, ‖eval b (a i)‖ ≤ M)
    (hu : ∀ i, (eval b (phase (e i))).re ≤ L) (hz : total Finset.univ e a b ≠ 0) :
    Real.log ‖total Finset.univ e a b‖ ≤ 2 * Real.log M + L := by
  have hm' : 0 < M := by linarith
  apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr
  rw [Real.exp_add,two_mul,Real.exp_add,Real.exp_log hm']
  refine (norm_sum_le _ _).trans ?_
  have hh (i : I) (_ : i ∈ (Finset.univ : Finset I)) :
      ‖term (e i) (a i) b‖ ≤ M * Real.exp L := by
    rw [term,norm_mul,Complex.norm_exp]
    exact mul_le_mul (hcoeff i) (Real.exp_le_exp.mpr (hu i)) (Real.exp_pos _).le hm'.le
  refine (Finset.sum_le_card_nsmul _ _ _ hh).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  gcongr

lemma log_recovery {H : ℂ → ℂ} {K : ℕ} {y : ℝ} (hm : 2 ≤ M) (hy : -M ≤ y)
    (hh : AnalyticOnNhd ℂ H (ball c 1)) (hn : ∀ z ∈ ball c 1, H z ≠ 0)
    (hu : ∀ z ∈ ball c 1, Real.log ‖H z‖ ≤ 2 * Real.log M + M)
    (hsmall : ∀ A : ℝ, 0 ≤ A → (∀ z ∈ ball c (1/(8*M^3)), ‖H z‖ ≤ A) →
      Real.exp y ≤ (M^6)^K * A) :
    y ≤ Real.log ‖H c‖ + (12*(K:ℝ)+5)*(1+Real.log M) := by
  have hm' : 0 < M := by linarith
  have h₁ : 1 ≤ M := by linarith
  have hg := Real.log_nonneg h₁
  have hm3 : M ≤ M^3 := le_self_pow₀ h₁ (by decide)
  have hm4 : 4*M ≤ M^3 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ M^2 by nlinarith) hm'.le]
  have h := centre_bound (x := y) (M := M^3) (L := (K:ℝ)*(6*Real.log M))
    zero_lt_one (h₁.trans hm3) (by positivity) hh hn (fun z hz => by
      linarith [hu z hz,Real.log_le_self hm'.le]) (by linarith) (by
        intro A hA
        have hsub : ball c (1/(8*M^3)) ⊆ ball c 1 :=
          ball_subset_ball ((div_le_iff₀ (by positivity)).mpr (by linarith))
        have h' := hsmall (Real.exp A) (Real.exp_pos _).le fun z hz =>
          (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn z (hsub hz)))).mp (hA z hz)
        have hlog := Real.log_le_log (Real.exp_pos _) h'
        rw [Real.log_exp,Real.log_mul (by positivity) (by positivity),Real.log_pow,
          Real.log_pow,Real.log_exp] at hlog
        push_cast at hlog
        linarith)
  linarith [Nat.cast_nonneg (α := ℝ) K]

variable (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c)

include hp hd he ha ht in
theorem log_comparison (hinj : Function.Injective e) (hcoeff : ∀ i, a i ∉ vanishingIdeal ℂ B) :
    ∃ (T : Finset Test) (C : ℝ), 2 ≤ C ∧ ∀ {c : ℂ} {r M : ℝ} {x : ℂ → ℂ} {f : ℂ → BasePoint},
      Sheet B (ball c r) x f → 2 ≤ r → 2 ≤ M → (Fintype.card I : ℝ) ≤ M →
      (∀ z ∈ ball c r, Speed M x z) →
      (∀ z ∈ ball c r, ∀ p ∈ T, Controlled B M (f z) p) →
      (∀ z ∈ ball c r, total Finset.univ e a (f z) ≠ 0) →
      (∀ i, ‖eval (f c) (a i)‖ ≤ M) ∧
      ∀ z ∈ ball c (r/2), ∀ i, (eval (f z) (phase (e i))).re ≤
        Real.log ‖total Finset.univ e a (f z)‖ + C * (1 + Real.log M) := by
  classical
  obtain ⟨T,K,hK⟩ := isolate_all hp hd he ha ht hinj a hcoeff
  refine ⟨T ∪ Finset.univ.image a ∪ Finset.univ.image (phase ∘ e),12*(K:ℝ)+5,by linarith [Nat.cast_nonneg (α := ℝ) K],fun {c r M x f} hf hr hm hcard hx hctl hn => ?_⟩
  have ha' (z) (hz : z ∈ ball c r) (i : I) : ‖eval (f z) (a i)‖ ≤ M :=
    (hctl z hz _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))).1
  have hp' (z) (hz : z ∈ ball c r) (i : I) : ‖eval (f z) (phase (e i))‖ ≤ M :=
    (hctl z hz _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (phase ∘ e) (Finset.mem_univ i)))).1
  refine ⟨ha' c (mem_ball_self (by linarith)),fun z hz i => ?_⟩
  have hs : ball z 1 ⊆ ball c r := ball_subset_ball' (by linarith [mem_ball.mp hz])
  have hz' := hs (mem_ball_self zero_lt_one)
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hp' z hz' i))).1
  refine log_recovery (K := K) hm hl ((hf.analytic_total _ e a).mono hs)
    (fun w hw => hn w (hs hw)) (fun w hw => log_total_upper hm hcard
      (ha' w (hs hw)) (fun j => (Complex.re_le_norm _).trans (hp' w (hs hw) j))
        (hn w (hs hw))) ?_
  intro A hA hu
  have hm' : 0 < M := by linarith
  have h₁ : 1 ≤ M := by linarith
  have h₃ : 8 ≤ M^3 := le_trans (by norm_num : (8:ℝ) ≤ 2^3)
    (pow_le_pow_left₀ (by norm_num) hm 3)
  have h₆ : M ≤ M^6 := le_self_pow₀ h₁ (by decide)
  have hs' : ball z (1/(8*M^3)) ⊆ ball c r :=
    (ball_subset_ball ((div_le_iff₀ (by positivity)).mpr (by linarith))).trans hs
  have hr' : 1 ≤ M^6 * (1/(8*M^3)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ M^3)).trans (by
      rw [← pow_add])
  rw [← Complex.norm_exp]
  exact hK (hf.mono hs') (by positivity) (hm.trans h₆) hr' hA
    (fun w hw => (hx w (hs' hw)).mono h₆) (fun w hw q hq =>
      (hctl w (hs' hw) _ (Finset.mem_union_left _ (Finset.mem_union_left _ hq))).mono h₆)
    hu i

end Eac3.Inert

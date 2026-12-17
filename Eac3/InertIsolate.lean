/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertCauchy

/-!
# Recovering individual exponentials from a bound on the sum

Eliminate the terms in any order except for the one being estimated.
Each halving of the radius is paid for by replacing M by M squared.
All the polynomial tests are chosen before the disk or sheet.
-/

open MvPolynomial Metric Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 800000

variable {B : Set BasePoint} (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c)
    {I : Type} {e : I → Exponent} (hinj : Function.Injective e)

def Speed (M : ℝ) (x : ℂ → ℂ) (z : ℂ) : Prop :=
  1 ≤ M * ‖deriv x z‖ ∧ ‖deriv x z‖ ≤ M

lemma Speed.mono {M N : ℝ} {x : ℂ → ℂ} {z : ℂ} (h : Speed M x z) (hm : M ≤ N) : Speed N x z :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)),h.2.trans hm⟩

include hp hd he ha ht hinj in
theorem isolate (s : Finset I) (a : I → Test) (hcoeff : ∀ i ∈ s, a i ∉ vanishingIdeal ℂ B)
    {i : I} (hi : i ∈ s) :
    ∃ (T : Finset Test) (K : ℕ), ∀ {c : ℂ} {r M A : ℝ} {x : ℂ → ℂ} {f : ℂ → BasePoint},
      Sheet B (ball c r) x f → 0 < r → 2 ≤ M → 1 ≤ M*r → 0 ≤ A →
      (∀ z ∈ ball c r, Speed M x z) →
      (∀ z ∈ ball c r, ∀ p ∈ T, Controlled B M (f z) p) →
      (∀ z ∈ ball c r, ‖total s e a (f z)‖ ≤ A) →
      ‖Complex.exp (eval (f c) (phase (e i)))‖ ≤ M^K*A := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases h : ∀ j ∈ s, j = i
    · have hs := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi,h⟩
      refine ⟨{a i},1,fun {c r M A x f} _ hr hm _ _ _ hctl hu => ?_⟩
      have hc := mem_ball_self (x := c) hr
      have hl := (hctl c hc (a i) (by simp)).2 (hcoeff i hi)
      have hh := hu c hc
      simp only [hs,total,Finset.sum_singleton,term,norm_mul] at hh
      rw [pow_one]
      exact (le_mul_of_one_le_left (norm_nonneg _) hl).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh (by linarith))
    push Not at h
    obtain ⟨j,hj,hji⟩ := h
    obtain ⟨L,d,hL,hder⟩ := common_deriv hp hd he s e a
    have hn : ∀ k ∈ s.erase j, reduced a d j k ∉ vanishingIdeal ℂ B := by
      intro k hk
      obtain ⟨hkj,hk'⟩ := Finset.mem_erase.mp hk
      exact elimination_nonzero hp hd he ha ht (hinj.ne hkj) (hcoeff k hk') (hcoeff j hj)
        hL (hder k hk') (hder j hj)
    obtain ⟨T,K,hK⟩ := ih _ (Finset.erase_ssubset hj) (reduced a d j) hn
      (Finset.mem_erase.mpr ⟨hji.symm,hi⟩)
    refine ⟨T ∪ {a j,d j,L},2*K+7,fun {c r M A x f} hf hr hm hMr hA hx hctl hu => ?_⟩
    have hM : M ≤ M^2 := by nlinarith
    have hs : ball c (r/2) ⊆ ball c r := ball_subset_ball (by linarith)
    have hr' : 1 ≤ M^2 * (r/2) := by
      nlinarith [mul_le_mul_of_nonneg_right (show 2*M ≤ M^2 by nlinarith) hr.le]
    rw [pow_add,pow_mul,mul_assoc]
    exact hK (hf.mono hs) (half_pos hr) (hm.trans hM) hr' (by positivity)
      (fun z hz => (hx z (hs hz)).mono hM)
      (fun z hz p hpt => (hctl z (hs hz) p (Finset.mem_union_left _ hpt)).mono hM)
      (remove_bound hf hder hj hr hm hMr hA hu hx
        (fun z hz p hpt => hctl z hz p (Finset.mem_union_right _ hpt)))

include hp hd he ha ht hinj in
theorem isolate_all [Fintype I] (a : I → Test) (hcoeff : ∀ i, a i ∉ vanishingIdeal ℂ B) :
    ∃ (T : Finset Test) (K : ℕ), ∀ {c : ℂ} {r M A : ℝ} {x : ℂ → ℂ} {f : ℂ → BasePoint},
      Sheet B (ball c r) x f → 0 < r → 2 ≤ M → 1 ≤ M*r → 0 ≤ A →
      (∀ z ∈ ball c r, Speed M x z) →
      (∀ z ∈ ball c r, ∀ p ∈ T, Controlled B M (f z) p) →
      (∀ z ∈ ball c r, ‖total Finset.univ e a (f z)‖ ≤ A) →
      ∀ i, ‖Complex.exp (eval (f c) (phase (e i)))‖ ≤ M^K*A := by
  classical
  choose T K h using fun i => isolate hp hd he ha ht hinj Finset.univ a
    (fun i _ => hcoeff i) (Finset.mem_univ i)
  refine ⟨Finset.univ.biUnion T,Finset.univ.sup K,
    fun {_ _ _ _ _ _} hf hr hm hMr hA hx hctl hu i => ?_⟩
  refine (h i hf hr hm hMr hA hx ?_ hu).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith) (Finset.le_sup (f := K) (Finset.mem_univ i))) hA)
  exact fun z hz p hp' => hctl z hz p (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp'⟩)

end Eac3.Inert

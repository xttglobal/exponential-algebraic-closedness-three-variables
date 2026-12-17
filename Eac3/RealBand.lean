/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealAngle
import Eac3.RealProduct

/-!
# Uniform coefficient estimates over a horizontal strip
-/

namespace Eac3.RealCase
noncomputable section

open Polynomial

def band (δ : ℝ) : Set ℂ := {u | |u.im| < δ}

def logSize (t : ℂ) := Real.log ‖t‖

def stable (p : ℂ[X]) (β : ℂ) (δ A : ℝ) : Prop :=
  ∀ u ∈ band δ, p.eval (param β u) ≠ 0 ∧
    ∀ i, ‖p.coeff i‖ * ‖param β u‖ ^ i ≤ A * ‖p.eval (param β u)‖

variable {p q : ℂ[X]} {β : ℂ} {δ d A ε : ℝ} {N : ℕ}

lemma stable_of_sector (hβ : ‖β‖ = 1) (hp : p ≠ 0) (hd : 0 < d)
    (hN : p.natDegree ≤ N)
    (hs : ∀ u : ℂ, |u.im| < δ → ∀ z ∈ p.roots, d * (‖param β u‖ + ‖z‖) ≤ ‖param β u - z‖) :
    stable p β δ ((max 1 d⁻¹)^N) := by
  intro u hu
  have ht := hs u hu
  have hz (z) (h : p.IsRoot z) := ht z ((mem_roots hp).mpr h)
  refine ⟨fun he => ?_,fun i => ?_⟩
  · have hh := hz _ he
    rw [sub_self,norm_zero,param_norm hβ] at hh
    exact (not_lt_of_ge hh) (by positivity)
  · have ha := (pow_le_pow_left₀ (by positivity : 0 ≤ d⁻¹) (le_max_right 1 d⁻¹) p.natDegree).trans
      (pow_le_pow_right₀ (le_max_left 1 d⁻¹) hN)
    exact (term_lower hd hp hz i).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

lemma stable.near (h : stable p β δ A) (hβ : ‖β‖ = 1) (hA : 0 < A) (hN : p.natDegree ≤ N)
    {u v : ℂ} (hu : u ∈ band δ) (hv : v ∈ band δ) (huv : u.re ≤ v.re + 1) :
    logSize (p.eval (param β u)) ≤ Real.log ((N+1:ℝ) * ((Real.exp 1)^N * A)) +
      logSize (p.eval (param β v)) := by
  have ht : ‖param β u‖ ≤ Real.exp 1 * ‖param β v‖ := by
    rw [param_norm hβ,param_norm hβ,← Real.exp_add,Real.exp_le_exp]
    linarith
  have hb := eval_ratio hN hA (h v hv).2 ht
  have hg := Real.log_le_log (norm_pos_iff.mpr (h u hu).1) hb
  rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr (h v hv).1)] at hg
  exact hg

lemma stable.close (h : stable p β δ A) (hA : 0 < A) (hN : p.natDegree ≤ N)
    (hε : 0 < ε) (hs : (N+1:ℝ)*ε*A ≤ 1/2)
    {u : ℂ} (hu : u ∈ band δ) (hq : Relative p q ε) :
    q.eval (param β u) ≠ 0 ∧
      |logSize (q.eval (param β u)) - logSize (p.eval (param β u))| ≤ Real.log 2 :=
  log_close (h u hu).1 (close_eval hN hA hε hs (h u hu).2 hq)

lemma stable.at_zero (h : stable p β δ A) (hδ : 0 < δ) (hβ : ‖β‖ = 1)
    (hA : 0 < A) (hN : p.natDegree ≤ N) {M : ℝ}
    (hb : ∀ i ∈ p.support, |logSize (p.coeff i)| ≤ M) :
    |logSize (p.eval (param β 0))| ≤ M + Real.log (N+1) + |Real.log A| := by
  have hz : (0 : ℂ) ∈ band δ := by simpa [band] using hδ
  have h1 : ‖param β 0‖ = 1 := by rw [param_norm hβ]; simp
  have hp : p ≠ 0 := fun he => (h 0 hz).1 (by rw [he,eval_zero])
  obtain ⟨i,hi⟩ := support_nonempty.mpr hp
  have hterm := (h 0 hz).2 i
  rw [h1,one_pow,mul_one] at hterm
  have hl := Real.log_le_log (norm_pos_iff.mpr (mem_support_iff.mp hi)) hterm
  rw [Real.log_mul hA.ne' (norm_ne_zero_iff.mpr (h 0 hz).1)] at hl
  have htop : ‖p.eval (param β 0)‖ ≤ (N+1:ℝ) * Real.exp M := by
    refine eval_bound (by positivity) fun j hj =>
      ⟨(le_natDegree_of_mem_supp _ hj).trans hN,?_⟩
    rw [h1,one_pow,mul_one]
    exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (mem_support_iff.mp hj))).mp
      (abs_le.mp (hb j hj)).2
  have hu := Real.log_le_log (norm_pos_iff.mpr (h 0 hz).1) htop
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at hu
  have hn : 0 ≤ Real.log (N + 1 : ℝ) := Real.log_nonneg (by simp)
  have hbi := (abs_le.mp (hb i hi)).1
  unfold logSize at hbi ⊢
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Real.log A),abs_nonneg (Real.log A)]

/-- Uniform constants for all polynomials with a common finite set
containing their roots. -/
theorem band_estimates (N : ℕ) :
    ∃ δ ε C : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < C ∧
    ∀ S : Finset ℂ, S.card ≤ N → ∃ β : ℂ, ‖β‖ = 1 ∧
    ∀ p : ℂ[X], p ≠ 0 → p.natDegree ≤ N → (∀ z ∈ p.roots, z ∈ S) →
    (∀ u ∈ band δ, ∀ q, Relative p q ε → q.eval (param β u) ≠ 0) ∧
    (∀ M : ℝ, (∀ i ∈ p.support, |logSize (p.coeff i)| ≤ M) →
      ∀ q, Relative p q ε → |logSize (q.eval (param β 0))| ≤ M + C) ∧
    (∀ u ∈ band δ, ∀ v ∈ band δ, |u.re - v.re| ≤ 1 →
      ∀ q, Relative p q ε → ∀ r, Relative p r ε →
      |logSize (q.eval (param β u)) - logSize (r.eval (param β v))| ≤ C) := by
  obtain ⟨d,δ,hd,hδ,h⟩ := sector N
  let A := (max 1 d⁻¹)^N
  have hA : 0 < A := by unfold A; positivity
  let ε := 1 / (2 * (N+1:ℝ) * A)
  have hε : 0 < ε := by unfold ε; positivity
  have hs : (N+1:ℝ) * ε * A ≤ 1/2 := by unfold ε; field_simp; exact le_rfl
  let D := Real.log ((N+1:ℝ) * ((Real.exp 1)^N * A))
  let C := 2 * |Real.log 2| + |D| + |Real.log (N+1:ℝ)| + |Real.log A| + 1
  refine ⟨δ,ε,C,hδ,hε,by unfold C; positivity,fun S hS => ?_⟩
  obtain ⟨β,hβ,hβ'⟩ := h S hS
  refine ⟨β,hβ,fun p hp hn hr => ?_⟩
  have ha : stable p β δ A := stable_of_sector hβ hp hd hn
    (fun u hu z hz => hβ' u hu z (hr z hz))
  refine ⟨fun _ hu _ hq => (ha.close hA hn hε hs hu hq).1,?_,?_⟩
  · intro M hM q hq
    have hz : (0 : ℂ) ∈ band δ := by simpa [band] using hδ
    have hq' := (ha.close hA hn hε hs hz hq).2
    have hp' := ha.at_zero hδ hβ hA hn hM
    unfold C
    rw [abs_le] at hq' hp' ⊢
    constructor <;> linarith [le_abs_self (Real.log (N+1:ℝ)),le_abs_self (Real.log 2),
      abs_nonneg D,abs_nonneg (Real.log 2)]
  · intro u hu v hv huv q hq r hr
    have h1 := (ha.close hA hn hε hs hu hq).2
    have h2 := (ha.close hA hn hε hs hv hr).2
    rw [abs_le] at h1 h2 huv ⊢
    have h3 := ha.near hβ hA hn hu hv (by linarith)
    have h4 := ha.near hβ hA hn hv hu (by linarith)
    unfold C D
    constructor <;> linarith [le_abs_self (Real.log 2),show D ≤ |D| from le_abs_self _,
      abs_nonneg (Real.log (N+1:ℝ)),abs_nonneg (Real.log A)]

end
end Eac3.RealCase

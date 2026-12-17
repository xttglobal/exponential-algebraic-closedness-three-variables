/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealTests

/-!
# A uniform oscillation estimate for roots

Two terms compete at any nonzero polynomial root. When the same pair
competes at two parameters, bounds for the change in their coefficients
bound the change in the root modulus. A connected interval covered by
finitely many sets of bounded diameter has bounded length.
-/

namespace Eac3.RealCase

open Polynomial Set Eac3.Leg

lemma finite_width_le {E ι : Type} [TopologicalSpace E] {U : Set E} (hu : IsPreconnected U)
    {f : E → ℝ} (hf : ContinuousOn f U) (S : Finset ι) (P : E → ι → Prop)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ x ∈ U, ∃ i ∈ S, P x i)
    (hb : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ S, P x i → P y i → |f x - f y| ≤ L)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) : f y - f x ≤ S.card * (L+1) := by
  classical
  by_contra! hbad
  have ht (j : Fin (S.card + 1)) :
      ∃ z ∈ U, f z = f x + j.val * (L+1) := by
    apply hu.intermediate_value hx hy hf
    have hj : (j.val:ℝ) ≤ S.card := by exact_mod_cast (Nat.le_of_lt_succ j.isLt)
    exact ⟨le_add_of_nonneg_right (by positivity),by
      linarith [mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ L+1)]⟩
  choose z hz hval using ht
  choose i hi hP using fun j => h (z j) (hz j)
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j => (⟨i j,hi j⟩ : S)) (by simp)
  have he' : i a = i b := congrArg Subtype.val he
  have hw := hb _ (hz a) _ (hz b) _ (hi a) (hP a) (he'.symm ▸ hP b)
  rw [hval,hval,abs_le] at hw
  rcases (show a.val ≠ b.val from fun e => hab (Fin.ext e)).lt_or_gt with hlt | hlt
  · have hz' : (a.val:ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val + 1 ≤ b.val from hlt)
    nlinarith
  · have hz' : (b.val:ℝ) + 1 ≤ a.val := by exact_mod_cast (show b.val + 1 ≤ a.val from hlt)
    nlinarith

lemma finite_width {E ι : Type} [TopologicalSpace E] {U : Set E} (hu : IsPreconnected U)
    {f : E → ℝ} (hf : ContinuousOn f U) (S : Finset ι) (P : E → ι → Prop)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ x ∈ U, ∃ i ∈ S, P x i)
    (hb : ∀ x ∈ U, ∀ y ∈ U, ∀ i ∈ S, P x i → P y i → |f x - f y| ≤ L)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) : |f x - f y| ≤ S.card * (L+1) :=
  abs_sub_le_iff.mpr ⟨finite_width_le hu hf S P hL h hb hy hx,
    finite_width_le hu hf S P hL h hb hx hy⟩

def Balance (p : ℂ[X]) (x : ℝ) (i j : ℕ) (L : ℝ) : Prop :=
  i ≠ j ∧ |logSize (p.coeff i) - logSize (p.coeff j) + ((i:ℝ)-j) * x| ≤ L

lemma root_balance {p : ℂ[X]} (hp : p ≠ 0) {x : ℂ} (hx : x ≠ 0) (hr : p.IsRoot x) :
    ∃ i ∈ p.support, ∃ j ∈ p.support, Balance p (logSize x) i j (Real.log p.support.card) := by
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image p.support
    (fun i => Real.log ‖p.coeff i * x ^ i‖) (support_nonempty.mpr hp)
  obtain ⟨j,hj,hne,he⟩ := competing_term hr hx hi
  have he' := hmax j hj
  rw [log_term hi hx,log_term hj hx] at he he'
  refine ⟨i,hi,j,hj,hne.symm,?_⟩
  unfold logSize
  rw [abs_le]
  constructor <;> linarith [Real.log_natCast_nonneg p.support.card]

lemma gap_mul {i j : ℕ} (h : i ≠ j) (x : ℝ) : |x| ≤ |((i:ℝ)-j)*x| := by
  rw [abs_mul]
  apply le_mul_of_one_le_left (abs_nonneg _)
  rcases h.lt_or_gt with h | h
  · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j from h)
    linarith [neg_le_abs ((i:ℝ)-j)]
  · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast (show j+1 ≤ i from h)
    linarith [le_abs_self ((i:ℝ)-j)]

lemma balance_varies {p q : ℂ[X]} {x y C L : ℝ} {i j : ℕ}
    (hp : Balance p x i j L) (hq : Balance q y i j L)
    (hi : |logSize (p.coeff i) - logSize (q.coeff i)| ≤ C)
    (hj : |logSize (p.coeff j) - logSize (q.coeff j)| ≤ C) :
    |x-y| ≤ 2 * C + 2 * L := by
  apply (gap_mul hp.1 _).trans
  have hp' := hp.2
  have hq' := hq.2
  rw [abs_le] at hi hj hp' hq' ⊢
  constructor <;> linarith

lemma balance_zero {p : ℂ[X]} {x C L : ℝ} {i j : ℕ}
    (hp : Balance p x i j L) (hi : |logSize (p.coeff i)| ≤ C)
    (hj : |logSize (p.coeff j)| ≤ C) : |x| ≤ 2*C + L := by
  apply (gap_mul hp.1 _).trans
  have hp' := hp.2
  rw [abs_le] at hi hj hp' ⊢
  constructor <;> linarith

end Eac3.RealCase

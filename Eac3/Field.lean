/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Change

/-!
# Saturation and rank of the algebraic character lattice
-/

open MvPolynomial

namespace Eac3

variable {n : ℕ}

lemma eval_mem_of_mem_Iv {V : Set (Pt n)} {f : Poly n} (hf : f ∈ Iv V) {x : Pt n} (hx : x ∈ V) :
    eval x f = 0 := by
  have := (mem_vanishingIdeal_iff.mp hf) x hx
  simpa using this

section
variable (V : Set (Pt n)) [(Iv V).IsPrime]

omit [(Iv V).IsPrime] in
lemma wF_ne_zero (hne : V.Nonempty) (hT : V ⊆ torus n) (i : Fin n) : wF V i ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  intro h
  unfold wF at h
  have h1 := (map_eq_zero_iff _ (IsFractionRing.injective (Rg V) (FF V))).mp h
  have h2 := Ideal.Quotient.eq_zero_iff_mem.mp h1
  have h3 := eval_mem_of_mem_Iv h2 hx
  simp only [eval_X] at h3
  exact hT hx i h3

lemma prod_zpowF {ι : Type*} {E : Type*} [Field E] (s : Finset ι) (f : ι → E) (b : ℤ) :
    (∏ j ∈ s, f j) ^ b = ∏ j ∈ s, f j ^ b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => rw [Finset.prod_cons, Finset.prod_cons, mul_zpow, ih]

variable {V}

lemma wpowF_add (hne : V.Nonempty) (hT : V ⊆ torus n) (m m' : Fin n → ℤ) :
    wpowF V (m + m') = wpowF V m * wpowF V m' := by
  unfold wpowF
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, zpow_add₀ (wF_ne_zero V hne hT i)]

lemma wpowF_smul (k : ℤ) (m : Fin n → ℤ) : wpowF V (k • m) = wpowF V m ^ k := by
  unfold wpowF
  rw [prod_zpowF]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

lemma wpowF_zero : wpowF V (0 : Fin n → ℤ) = 1 := by simp [wpowF]

lemma zpow_mem_Lf {y : FF V} (hy : y ∈ Lf V) (k : ℤ) : y ^ k ∈ Lf V := by
  rcases Int.natAbs_eq k with hk | hk <;> rw [hk]
  · rw [zpow_natCast]; exact pow_mem hy _
  · rw [zpow_neg, zpow_natCast]; exact inv_mem (pow_mem hy _)

/-- `M_V` is a subgroup of `ℤⁿ`. -/
noncomputable def MVsub (hne : V.Nonempty) (hT : V ⊆ torus n) : Submodule ℤ (Fin n → ℤ) where
  carrier := MV V
  zero_mem' := by show wpowF V 0 ∈ Lf V; rw [wpowF_zero]; exact one_mem _
  add_mem' := by
    intro a b ha hb
    show wpowF V (a + b) ∈ Lf V
    rw [wpowF_add hne hT]; exact mul_mem ha hb
  smul_mem' := by
    intro k a ha
    show wpowF V (k • a) ∈ Lf V
    rw [wpowF_smul]; exact zpow_mem_Lf ha k

lemma span_MV (hne : V.Nonempty) (hT : V ⊆ torus n) : Submodule.span ℤ (MV V) = MVsub hne hT :=
  Submodule.span_eq (MVsub hne hT)

/-- `M_V` is saturated. -/
lemma MV_saturated {k : ℤ} (hk : k ≠ 0) {m : Fin n → ℤ} (h : k • m ∈ MV V) : m ∈ MV V := by
  show wpowF V m ∈ Lf V
  have h1 : wpowF V m ^ k ∈ Lf V := by rw [← wpowF_smul]; exact h
  have h2 : wpowF V m ^ k.natAbs ∈ Lf V := by
    rcases Int.natAbs_eq k with hk' | hk'
    · rw [hk', zpow_natCast] at h1; exact h1
    · rw [hk', zpow_neg, zpow_natCast] at h1; simpa using inv_mem h1
  have h3 : IsAlgebraic (Kf V) (wpowF V m ^ k.natAbs) := (mem_algebraicClosure_iff).mp h2
  exact (mem_algebraicClosure_iff).mpr (IsAlgebraic.of_pow (Int.natAbs_pos.mpr hk) h3)

/-- if not every `w_i` is algebraic over `K`, then `rank M_V < n`. -/
lemma finrank_MV_lt (hne : V.Nonempty) (hT : V ⊆ torus n)
    (hna : ¬ ∀ i, wpowF V (Pi.single i 1) ∈ Lf V) :
    Module.finrank ℤ (Submodule.span ℤ (MV V)) < n := by
  rw [span_MV hne hT]
  set N := MVsub hne hT
  have hle : Module.finrank ℤ N ≤ n := by
    have := Submodule.finrank_le N
    simpa using this
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hna
  intro i
  have hq := N.finrank_quotient_add_finrank
  rw [heq, Module.finrank_fin_fun] at hq
  have h0 := Nat.add_right_cancel (hq.trans (Nat.zero_add n).symm)
  obtain ⟨a, ha, hax⟩ := (Module.finrank_eq_zero_iff).mp h0 (Submodule.Quotient.mk (Pi.single i 1))
  have hmem : a • (Pi.single i 1 : Fin n → ℤ) ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hax
  exact MV_saturated ha hmem

/-- `h ∈ {1, 2, 3}` for `n = 3`, given that `ℂ(V)` is not algebraic over `ℂ(X)`. -/
lemma h_cases {V : Set (Pt 3)} [(Iv V).IsPrime] (hne : V.Nonempty) (hT : V ⊆ torus 3)
    (hna : ¬ ∀ i, wpowF V (Pi.single i 1) ∈ Lf V) : hV V = 1 ∨ hV V = 2 ∨ hV V = 3 := by
  have := finrank_MV_lt hne hT hna
  unfold hV
  omega

/-- `h = 3` implies `M_V = 0`. -/
lemma MV_eq_zero_of_h3 {V : Set (Pt 3)} [(Iv V).IsPrime] (hne : V.Nonempty) (hT : V ⊆ torus 3)
    (h3 : hV V = 3) : ∀ m ∈ MV V, m = 0 := by
  have h0 : Module.finrank ℤ (Submodule.span ℤ (MV V)) = 0 := by
    have := finrank_MV_lt (V := V) hne hT
    unfold hV at h3
    have hle : Module.finrank ℤ (Submodule.span ℤ (MV V)) ≤ 3 := by
      have := Submodule.finrank_le (Submodule.span ℤ (MV V)); simpa using this
    omega
  intro m hm
  have hfree : Module.finrank ℤ (Submodule.span ℤ (MV V)) = 0 := h0
  rw [Module.finrank_zero_iff] at hfree
  have : (⟨m, Submodule.subset_span hm⟩ : Submodule.span ℤ (MV V)) = 0 := Subsingleton.elim _ _
  simpa using congrArg Subtype.val this

end

/-- The additive surface avoids containment in rational affine hyperplanes. -/
lemma h2_of_free {V : Set (Pt n)} {F : MvPolynomial (Fin n) ℂ} (hF : DenseIn V F) (hfree : AddFree V) :
    ∀ m : Fin n → ℤ, m ≠ 0 → H2m F m := by
  intro m hm c hc
  apply hfree m hm c
  intro x hx
  apply hc
  have hmem : F ∈ vanishingIdeal ℂ (zc '' V) := by rw [hF.2]; exact Ideal.subset_span rfl
  have := (mem_vanishingIdeal_iff.mp hmem) (zc x) ⟨x, hx, rfl⟩
  simpa [Zer] using this

lemma eval_linForm {k : ℕ} (m : Fin k → ℤ) (z : Fin k → ℂ) : eval z (linForm m) = dot m z := by
  simp [linForm, dot]

lemma linForm_not_unit {k : ℕ} {m : Fin k → ℤ} (hm : m ≠ 0) : ¬ IsUnit (linForm m) := by
  intro hu
  obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced).mp hu
  have hconst : ∀ z, dot m z = r := by intro z; rw [← eval_linForm, hr, eval_C]
  have h0 : r = 0 := by rw [← hconst 0]; simp [dot]
  apply hm
  funext i
  have := hconst (Pi.single i 1)
  rw [h0] at this
  simpa [dot, Pi.single_apply] using this

end Eac3

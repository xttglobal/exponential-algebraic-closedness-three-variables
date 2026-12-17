/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegSlope

/-!
# Selecting a pair of slopes by one monomial

An integer N separates two finite slope lists under (a,b) ↦ N a + b.
Thus a root of a fixed slope for the monomial u^N v forces a fixed pair
of slopes for u and v as soon as the error is small relative to the scale.
-/

namespace Eac3.Leg

lemma finite_gap {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, |f i| < ε → f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨ε,hε,h⟩ := ih
    by_cases ha : f a = 0
    · refine ⟨ε,hε,?_⟩
      intro i hi hh
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha
      · exact h i hi hh
    · refine ⟨min ε |f a|,lt_min hε (abs_pos.mpr ha),?_⟩
      intro i hi hh
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (lt_irrefl _ (lt_min_iff.mp hh).2).elim
      · exact h i hi (lt_min_iff.mp hh).1

lemma separate_pairs (s : Finset (ℚ × ℚ)) :
    ∃ N : ℕ, Set.InjOn (fun t : ℚ × ℚ => (N : ℚ) * t.1 + t.2) s := by
  let bad := (s ×ˢ s).image (fun t => (t.2.2 - t.1.2) / (t.1.1 - t.2.1))
  obtain ⟨b,hb⟩ := bad.finite_toSet.bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt b
  refine ⟨N,?_⟩
  rintro x hx y hy h
  change (N : ℚ) * x.1 + x.2 = (N : ℚ) * y.1 + y.2 at h
  by_cases he : x.1 = y.1
  · rw [he] at h
    exact Prod.ext he (add_left_cancel h)
  have hh : (N : ℚ) = (y.2 - x.2) / (x.1 - y.1) := by
    rw [eq_div_iff (sub_ne_zero.mpr he)]
    linarith
  exact (not_le.mpr hN (hb (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,
    hh.symm⟩))).elim

lemma choose_pair (S T : Finset ℚ) :
    ∃ N : ℕ, ∀ a : ℚ, ∃ b c : ℚ, ∃ ε : ℝ, 0 < ε ∧
      ∀ i ∈ S, ∀ j ∈ T, |(N : ℝ) * i + j - a| < ε → i = b ∧ j = c := by
  let s := S ×ˢ T
  obtain ⟨N,hN⟩ := separate_pairs s
  refine ⟨N,fun a => ?_⟩
  let f := fun x : ℚ × ℚ => (N : ℝ) * x.1 + x.2 - a
  obtain ⟨ε,hε,he⟩ := finite_gap s f
  have he' (x : ℚ × ℚ) (hx : x ∈ s) (hf : |f x| < ε) : (N : ℚ) * x.1 + x.2 = a := by
    have hf' : (N : ℝ) * x.1 + x.2 = a := sub_eq_zero.mp (he x hx hf)
    exact_mod_cast hf'
  by_cases h : ∃ x ∈ s, |f x| < ε
  · obtain ⟨x,hx,hf⟩ := h
    refine ⟨x.1,x.2,ε,hε,?_⟩
    intro i hi j hj hij
    have hm : (i,j) ∈ s := Finset.mem_product.mpr ⟨hi,hj⟩
    have hEq : (i,j) = x := hN hm hx ((he' _ hm hij).trans (he' _ hx hf).symm)
    exact ⟨congrArg Prod.fst hEq,congrArg Prod.snd hEq⟩
  · exact ⟨0,0,ε,hε,fun i hi j hj hij =>
      (h ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,hij⟩).elim⟩

theorem pair_estimates (S T : Finset ℚ) :
    ∃ N : ℕ, ∀ a : ℚ, ∃ b c : ℚ, ∃ ε : ℝ, 0 < ε ∧
      ∀ (u L v w : ℝ), 0 < u → ((N : ℝ) + 2) * L < ε * u →
      (∃ i ∈ S, |v - (i : ℝ) * u| ≤ L) → (∃ j ∈ T, |w - (j : ℝ) * u| ≤ L) →
      |(N : ℝ) * v + w - (a : ℝ) * u| ≤ L →
      |v - (b : ℝ) * u| ≤ L ∧ |w - (c : ℝ) * u| ≤ L := by
  obtain ⟨N,hN⟩ := choose_pair S T
  refine ⟨N, fun a => ?_⟩
  obtain ⟨b,c,ε,hε,hpick⟩ := hN a
  refine ⟨b,c,ε,hε,?_⟩
  rintro u L v w hu hsmall ⟨i,hi,hv⟩ ⟨j,hj,hw⟩ h
  have he : |(N : ℝ) * i + j - a| < ε := by
    apply (mul_lt_mul_iff_left₀ hu).mp
    rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu]
    apply lt_of_le_of_lt _ hsmall
    have hv' := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) N)
    rw [← Nat.abs_cast (R := ℝ) N, ← abs_mul, Nat.abs_cast] at hv'
    obtain ⟨h1,h2⟩ := abs_le.mp h
    obtain ⟨h3,h4⟩ := abs_le.mp hv'
    obtain ⟨h5,h6⟩ := abs_le.mp hw
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨rfl,rfl⟩ := hpick i hi j hj he
  exact ⟨hv,hw⟩

end Eac3.Leg

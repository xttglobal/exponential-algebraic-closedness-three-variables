/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceSplit

/-!
# A factor outside the character lattice

A rational linear factor is inert when its character is algebraic over
the additive function field.  A trivial character lattice rules out all
inert factors.  For a cyclic lattice it suffices to avoid the line of a
generator.  The rank bound is essential when no freeness assumption is
imposed on the torus coordinates.
-/

namespace Eac3

open MvPolynomial

/-- A factor outside the lattice gives infinitely many points.
The inequality on h says that the character lattice has rank at most one. -/
def NonInertFactor : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hi : IsIrred V),
    IsClosedG V → dim V = 3 → DenseIn V F → (∀ m, m ≠ 0 → H2m F m) →
    2 ≤ hv V hi → ∀ q : MvPolynomial (Fin 3) ℂ, Irreducible q → q ∣ topForm F →
    (∀ m ∈ Mv V hi, m ≠ 0 → ¬ Associated q (linForm m)) → InfExp V

namespace Surface

variable {n : ℕ}

lemma degree_pos {F : MvPolynomial (Fin n) ℂ} (hi : Irreducible F) : 0 < F.totalDegree := by
  by_contra! h
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  have hc : F.coeff 0 ≠ 0 := by
    intro h0
    apply hi.ne_zero
    rw [he, h0, map_zero]
  exact hi.not_isUnit (isUnit_iff_eq_C_of_isReduced.mpr ⟨_, isUnit_iff_ne_zero.mpr hc, he⟩)

lemma irreducible_top_factor {F : MvPolynomial (Fin n) ℂ} (hi : Irreducible F) :
    ∃ q, Irreducible q ∧ q ∣ topForm F := by
  refine WfDvdMonoid.exists_irreducible_factor ?_ (topForm_ne_zero hi.ne_zero)
  intro hu
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  have hd : (topForm F).totalDegree = F.totalDegree :=
    (homogeneousComponent_isHomogeneous _ F).totalDegree (topForm_ne_zero hi.ne_zero)
  rw [hc, totalDegree_C] at hd
  exact (degree_pos hi).ne hd

lemma linForm_smul (m : Fin n → ℤ) (t : ℤ) :
    linForm (t • m) = C (t : ℂ) * linForm m := by
  simp only [linForm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Int.cast_mul, map_mul, mul_assoc]

lemma associated_linForm_smul (m : Fin n → ℤ) {t : ℤ} (ht : t ≠ 0) :
    Associated (linForm (t • m)) (linForm m) := by
  have hu : IsUnit (C (t : ℂ) : MvPolynomial (Fin n) ℂ) :=
    (isUnit_iff_ne_zero.mpr (by exact_mod_cast ht : (t : ℂ) ≠ 0)).map C
  apply Associated.symm
  exact ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm, linForm_smul]⟩

variable {V : Set (Pt 3)} {hi : IsIrred V} {m : Fin 3 → ℤ}

lemma hv_ge_of_cyclic (h : ∀ x ∈ Mv V hi, ∃ t : ℤ, x = t • m) : 2 ≤ hv V hi := by
  let f := LinearMap.toSpanSingleton ℤ (Fin 3 → ℤ) m
  have hle : Submodule.span ℤ (Mv V hi) ≤ LinearMap.range f := by
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨t,ht⟩ := h x hx
    exact ⟨t,ht.symm⟩
  have hr := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le f)
  rw [Module.finrank_self] at hr
  change 2 ≤ 3 - Module.finrank ℤ (Submodule.span ℤ (Mv V hi))
  omega

lemma nonInert_of_other {q : MvPolynomial (Fin 3) ℂ}
    (h : ∀ x ∈ Mv V hi, ∃ t : ℤ, x = t • m) (hq : ¬ Associated q (linForm m)) :
    ∀ x ∈ Mv V hi, x ≠ 0 → ¬ Associated q (linForm x) := by
  intro x hx hx0 ha
  obtain ⟨t,rfl⟩ := h x hx
  have ht : t ≠ 0 := fun he => hx0 (by rw [he, zero_smul])
  exact hq (ha.trans (associated_linForm_smul _ ht))

end Surface

theorem trivialLatticeCase_of_nonInert (h : NonInertFactor) : TrivialLatticeCase := by
  intro V F hi hc _ _ hd hF h2 h0
  obtain ⟨q,hq,hq'⟩ := Surface.irreducible_top_factor hF.1
  have hh : 2 ≤ hv V hi := Surface.hv_ge_of_cyclic (m := 0)
    (fun x hx => ⟨0,by rw [zero_smul]; exact h0 x hx⟩)
  exact h V F hi hc hd hF h2 hh q hq hq' (fun x hx hx0 => (hx0 (h0 x hx)).elim)

theorem otherFactorCase_of_nonInert (h : NonInertFactor) : OtherFactorCase := by
  intro V F hi m hc _ _ hd hF h2 _ hm hq
  obtain ⟨q,hq,hq',hna⟩ := hq
  have hcyc := fun x hx => (hm x).mp hx
  exact h V F hi hc hd hF h2 (Surface.hv_ge_of_cyclic hcyc) q hq hq'
    (Surface.nonInert_of_other hcyc hna)

end Eac3

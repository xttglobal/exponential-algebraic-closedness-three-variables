/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CutGeneric

/-!
# A parameter preserving countably many lower-dimensional images

The elementary avoidance lemma uses only uncountability. At each step one
moves along a line to avoid countably many subspaces which miss its direction.
Taking the subspaces of elements algebraic over the coordinate rings of the
images produces a parameter transcendental over every smaller image at once.
-/

open Cardinal Algebra

noncomputable section

namespace Eac3.Cut

variable {Ω : Type} [Field Ω] [Algebra ℂ Ω]
variable {ι : Type} [Countable ι]

lemma avoid_submodules (P : ι → Submodule ℂ Ω) (s : Finset Ω) :
    ∃ v : Ω, ∀ i, v ∈ P i → ∀ x ∈ s, x ∈ P i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s _ ih =>
    obtain ⟨u,hu⟩ := ih
    let bad (i : ι) : Set ℂ := {c | a ∉ P i ∧ u + c • a ∈ P i}
    have hbad (i : ι) : (bad i).Subsingleton := by
      intro b hb c hc
      by_contra hne
      apply hb.1
      apply ((P i).smul_mem_iff (sub_ne_zero.mpr hne)).mp
      rw [sub_smul]
      simpa only [add_sub_add_left_eq_sub] using (P i).sub_mem hb.2 hc.2
    have hcnt := Set.countable_iUnion fun i => (hbad i).countable
    have hunc : Uncountable ℂ :=
      Cardinal.aleph0_lt_mk_iff.mp (by rw [mk_complex]; exact aleph0_lt_continuum)
    obtain ⟨c,hc⟩ : ∃ c, c ∉ ⋃ i, bad i := by
      by_contra! h
      exact (Set.not_countable_univ (α := ℂ)) (hcnt.mono fun x _ => h x)
    refine ⟨u + c • a, fun i hi => ?_⟩
    have ha : a ∈ P i := by
      by_contra h
      exact hc (Set.mem_iUnion.mpr ⟨i,h,hi⟩)
    have hu' : u ∈ P i := by
      simpa using (P i).sub_mem hi ((P i).smul_mem c ha)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact hu i hu' x hx

lemma trdeg_mono {A B : Subalgebra ℂ Ω} (h : A ≤ B) :
    trdeg ℂ A ≤ trdeg ℂ B :=
  trdeg_le_of_injective (Subalgebra.inclusion h) (Subalgebra.inclusion_injective h)

lemma trdeg_alg_closure (A : Subalgebra ℂ Ω) :
    trdeg ℂ ((Subalgebra.algebraicClosure A Ω).restrictScalars ℂ) = trdeg ℂ A := by
  change trdeg ℂ (Subalgebra.algebraicClosure A Ω) = _
  have : FaithfulSMul ℂ A := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap ℂ A).injective
  have : FaithfulSMul A (Subalgebra.algebraicClosure A Ω) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    exact fun x y h => Subtype.ext (congrArg (fun z : Subalgebra.algebraicClosure A Ω => (z : Ω)) h)
  rw [← trdeg_add_eq ℂ A (A := Subalgebra.algebraicClosure A Ω),
    trdeg_eq_zero (R := A), add_zero]

lemma exists_parameter {α : Type} [Finite α] (p : α → Ω) (S : ι → Subalgebra ℂ Ω) :
    ∃ v : Ω, ∀ i, trdeg ℂ (S i) < trdeg ℂ (adjoin ℂ (Set.range p)) →
      Transcendental (S i) v := by
  classical
  let P i := (Subalgebra.algebraicClosure (S i) Ω).restrictScalars ℂ
  obtain ⟨v,hv⟩ := avoid_submodules (fun i => (P i).toSubmodule) (Set.finite_range p).toFinset
  refine ⟨v,fun i hi h => ?_⟩
  have hin : adjoin ℂ (Set.range p) ≤ P i := by
    apply Algebra.adjoin_le
    intro x hx
    exact hv i h x (Set.Finite.mem_toFinset _ |>.mpr hx)
  exact hi.not_ge ((trdeg_mono hin).trans_eq (trdeg_alg_closure (S i)))

end Eac3.Cut

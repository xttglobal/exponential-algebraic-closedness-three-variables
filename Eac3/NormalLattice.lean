/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Field
import Eac3.ProjectionStatements

/-!
# Completing the lattice of algebraic characters to a change of coordinates

A saturated subgroup of the integer lattice is a direct summand.  For rank two
we can choose two rows in the subgroup.  For rank one we prescribe the first
row by specifying a generator.
-/

namespace Eac3.Normal

open Matrix Module
open scoped Matrix

private abbrev Row := Fin 3 → ℤ

private theorem complement (N : Submodule ℤ Row)
    (hs : ∀ a : ℤ, a ≠ 0 → ∀ x, a • x ∈ N → x ∈ N) :
    ∃ Q : Submodule ℤ Row, IsCompl N Q := by
  let : Module.IsTorsionFree ℤ (Row ⧸ N) := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a y hy
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hs a ha x hy
  obtain ⟨s, hs'⟩ := N.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr N.mkQ_surjective)
  have hs'' (x : Row ⧸ N) : N.mkQ (s x) = x := LinearMap.congr_fun hs' x
  let f : Row →ₗ[ℤ] N := (LinearMap.id - s.comp N.mkQ).codRestrict N (by
    intro x
    change x - s (N.mkQ x) ∈ N
    rw [← Submodule.Quotient.mk_eq_zero]
    change N.mkQ (x - s (N.mkQ x)) = 0
    rw [map_sub, hs'', sub_self])
  refine ⟨LinearMap.ker f, LinearMap.isCompl_of_proj (f := f) ?_⟩
  intro x
  apply Subtype.ext
  change (x : Row) - s (N.mkQ x) = x
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr x.property, map_zero, sub_zero]

private theorem completeRows (N : Submodule ℤ Row)
    (hs : ∀ a : ℤ, a ≠ 0 → ∀ x, a • x ∈ N → x ∈ N)
    {k l : ℕ} (hkl : k + l = 3) (b : Basis (Fin k) ℤ N) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧
      ∀ i : Fin k, A (Fin.cast hkl (Fin.castAdd l i)) = (b i : Row) := by
  obtain ⟨Q, hc⟩ := complement N hs
  have hQ : finrank ℤ Q = l := by
    have h := N.finrank_quotient_add_finrank
    rw [(N.quotientEquivOfIsCompl Q hc).finrank_eq, finrank_eq_card_basis b] at h
    have h' : finrank ℤ Q + k = 3 := by simpa [Row] using h
    exact Nat.add_right_cancel (h'.trans (by rw [Nat.add_comm, hkl]))
  let c := finBasisOfFinrankEq ℤ Q hQ
  let e : Fin k ⊕ Fin l ≃ Fin 3 := finSumFinEquiv.trans (finCongr hkl)
  let d := ((b.prod c).map (N.prodEquivOfIsCompl Q hc)).reindex e
  let u := Pi.basisFun ℤ (Fin 3)
  refine ⟨(u.toMatrix d)ᵀ, (d.toMatrix u)ᵀ, ?_, ?_⟩
  · rw [← transpose_mul, Basis.toMatrix_mul_toMatrix_flip, transpose_one]
  intro i
  have he : Fin.cast hkl (Fin.castAdd l i) = e (Sum.inl i) := by
    simp [e]
  rw [he]
  have hd : d (e (Sum.inl i)) = (b i : Row) := by
    unfold d
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply,
      Submodule.coe_prodEquivOfIsCompl']
    simp
  funext j
  rw [transpose_apply, Basis.toMatrix_apply, hd]
  exact Pi.basisFun_repr ℤ (Fin 3) (b i : Row) j

variable {V : Set (Pt 3)}

theorem rows_of_h_one (hI : IsIrred V) (hT : V ⊆ torus 3) (h : hv V hI = 1) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧
      A 0 ∈ Mv V hI ∧ A 1 ∈ Mv V hI := by
  let := hI.2
  let N := MVsub hI.1 hT
  have hr : finrank ℤ N = 2 := by
    unfold hv hV at h
    rw [span_MV hI.1 hT] at h
    unfold N
    omega
  let b := finBasisOfFinrankEq ℤ N hr
  obtain ⟨A, B, hBA, hrow⟩ := completeRows N
    (fun _ ha _ hx => MV_saturated (V := V) ha hx) (l := 1) rfl b
  have h0 : A 0 = (b 0 : Row) := hrow 0
  have h1 : A 1 = (b 1 : Row) := hrow 1
  refine ⟨A, B, hBA, ?_, ?_⟩
  · rw [h0]
    exact (b 0).property
  · rw [h1]
    exact (b 1).property

private theorem row_of_cyclic (N : Submodule ℤ Row) (m : Row)
    (hm : Primitive m) (h : ∀ x, x ∈ N ↔ ∃ t : ℤ, x = t • m)
    (hs : ∀ a : ℤ, a ≠ 0 → ∀ x, a • x ∈ N → x ∈ N) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧ A 0 = m := by
  let y : N := ⟨m, (h m).mpr ⟨1, by simp⟩⟩
  have hy : y ≠ 0 := by
    intro he
    have h0 : m = 0 := congrArg Subtype.val he
    exact (hm 0 (by simp [h0])).ne_zero rfl
  let f := LinearMap.toSpanSingleton ℤ N y
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      change a • y = b • y at hab
      exact smul_left_injective ℤ hy hab
    · intro x
      obtain ⟨t, ht⟩ := (h x).mp x.property
      exact ⟨t, Subtype.ext ht.symm⟩
  let b := (Basis.singleton (Fin 1) ℤ).map (LinearEquiv.ofBijective f hf)
  have hb : b 0 = y := by
    unfold b
    rw [Basis.map_apply, Basis.singleton_apply]
    change (1 : ℤ) • y = y
    rw [one_smul]
  obtain ⟨A, B, hBA, hrow⟩ := completeRows N hs (l := 2) rfl b
  have h0 : A 0 = (b 0 : Row) := hrow 0
  rw [hb] at h0
  exact ⟨A, B, hBA, h0⟩

theorem row_of_generator (hI : IsIrred V) (hT : V ⊆ torus 3) (m : Fin 3 → ℤ)
    (hm : Primitive m) (h : ∀ x, x ∈ Mv V hI ↔ ∃ t : ℤ, x = t • m) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧ A 0 = m := by
  let := hI.2
  exact row_of_cyclic (MVsub hI.1 hT) m hm h (fun _ ha _ hx => MV_saturated (V := V) ha hx)

/-- A primitive integral linear form can be used as the first coordinate. -/
theorem row_of_primitive (m : Fin 3 → ℤ) (hm : Primitive m) :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧ A 0 = m := by
  have hu : IsUnimodular ℤ m := by
    apply (Basis.isUnimodular_iff_span_repr_eq_top (b := Pi.basisFun ℤ (Fin 3))).mpr
    let I := Ideal.span (Set.range m)
    have hI : I = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      rw [Submodule.IsPrincipal.mem_iff_generator_dvd]
      apply IsUnit.dvd
      apply hm
      intro i
      rw [← Submodule.IsPrincipal.mem_iff_generator_dvd]
      exact Ideal.subset_span (Set.mem_range_self i)
    have he : ⇑((Pi.basisFun ℤ (Fin 3)).repr m) = m :=
      funext (Pi.basisFun_repr ℤ _ m)
    rw [he]
    exact hI
  obtain ⟨f,hf⟩ := hu
  refine row_of_cyclic (Submodule.span ℤ {m}) m hm ?_ ?_
  · intro x
    rw [Submodule.mem_span_singleton]
    exact exists_congr (fun _ => eq_comm)
  intro a ha x hx
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hx
  have hv := congrArg f ht
  rw [map_smul, map_smul, hf, smul_eq_mul, mul_one, smul_eq_mul] at hv
  apply Submodule.mem_span_singleton.mpr
  refine ⟨f x,smul_right_injective Row ha ?_⟩
  change a • f x • m = a • x
  rw [← mul_smul, ← hv, ht]

end Eac3.Normal

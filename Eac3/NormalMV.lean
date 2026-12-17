/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.NormalField

/-!
# Transport of the lattice of algebraic characters

The map induced by a matrix A carries the additive field into the additive
field.  The pullback of a character with exponent m has exponent m A.
Applying this twice gives the exact formula for a unimodular matrix.
-/

namespace Eac3.Normal

open Cut
open scoped Matrix

variable {n : ℕ} {V W : Set (Pt n)} {A B : Matrix (Fin n) (Fin n) ℤ}

/-- Transport an algebraic element along an embedding carrying one coefficient
field into the other. -/
lemma map_algebraic {F E D : Type} [Field F] [Field E] [Field D] [Algebra F E] [Algebra F D]
    (f : E →ₐ[F] D) {K : IntermediateField F E} {L : IntermediateField F D}
    (hk : K ≤ L.comap f) {x : E} (hx : IsAlgebraic K x) : IsAlgebraic L (f x) := by
  let g : K →+* L := (f.toRingHom.comp (algebraMap K E)).codRestrict L
    (fun y => hk y.property)
  obtain ⟨p, hp, hx⟩ := hx
  refine ⟨p.map g, Polynomial.map_ne_zero hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hx
  have he : (algebraMap L D).comp g = f.toRingHom.comp (algebraMap K E) := by
    ext y
    rfl
  rw [he]
  change Polynomial.eval₂ _ (f.toRingHom x) p = 0
  rw [← Polynomial.hom_eval₂, hx, map_zero]

private lemma prod_zpow_sum_field {ι E : Type} [Field E] (a : E) (ha : a ≠ 0)
    (s : Finset ι) (e : ι → ℤ) :
    ∏ k ∈ s, a ^ e k = a ^ ∑ k ∈ s, e k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ ha]

lemma wpowF_vecMul [(Iv V).IsPrime] (hne : V.Nonempty) (hT : V ⊆ torus n)
    (A : Matrix (Fin n) (Fin n) ℤ) (m : Fin n → ℤ) :
    (∏ i, wpowF V (A i) ^ m i) = wpowF V (m ᵥ* A) := by
  simp only [wpowF, Matrix.vecMul, dotProduct]
  simp_rw [prod_zpowF, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [prod_zpow_sum_field _ (wF_ne_zero V hne hT j)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma map_Kf [(Iv V).IsPrime] [(Iv W).IsPrime] (f : FF W →ₐ[ℂ] FF V)
    (hf : ∀ i, f (genericTuple W i) = matrixAct A (genericTuple V) i) :
    Kf W ≤ (Kf V).comap f := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  change f (genericTuple W (.inl i)) ∈ Kf V
  rw [hf]
  change (∑ j, (A i j : FF V) * zF V j) ∈ Kf V
  apply sum_mem
  intro j _
  exact mul_mem (intCast_mem _ _) (IntermediateField.subset_adjoin ℂ (Set.range (zF V))
    (Set.mem_range_self j))

lemma MV_pullback (A : Matrix (Fin n) (Fin n) ℤ) (hI : IsIrred V) (hT : V ⊆ torus n)
    (hJ : IsIrred W) (he : act A '' V = W) (m : Fin n → ℤ)
    (hm : m ∈ Mv W hJ) : m ᵥ* A ∈ Mv V hI := by
  let _ := hI.2
  let _ := hJ.2
  have hp := generic_act A hI.1 hT
  rw [he] at hp
  obtain ⟨f, hf⟩ := fieldEmbedding hp
  have hw (i : Fin n) : f (wF W i) = wpowF V (A i) := hf (.inr i)
  have hw' : f (wpowF W m) = wpowF V (m ᵥ* A) := by
    unfold wpowF
    rw [map_prod]
    simp only [map_zpow₀, hw]
    exact wpowF_vecMul hI.1 hT A m
  have ha : IsAlgebraic (Kf W) (wpowF W m) := mem_algebraicClosure_iff.mp hm
  change wpowF V (m ᵥ* A) ∈ Lf V
  rw [← hw']
  exact mem_algebraicClosure_iff.mpr (map_algebraic f (map_Kf f hf) ha)

lemma MV_act (hBA : B * A = 1) (hI : IsIrred V) (hT : V ⊆ torus n)
    (hJ : IsIrred (act A '' V)) (m : Fin n → ℤ) :
    m ∈ Mv (act A '' V) hJ ↔ m ᵥ* A ∈ Mv V hI := by
  refine ⟨MV_pullback A hI hT hJ rfl m, fun hm => ?_⟩
  have h := MV_pullback B hJ (act_torus A hT) hI (act_image_inv hBA hT) _ hm
  rwa [Matrix.vecMul_vecMul, mul_eq_one_comm.mp hBA, Matrix.vecMul_one] at h

lemma MV_single_act (hBA : B * A = 1) (hI : IsIrred V) (hT : V ⊆ torus n)
    (hJ : IsIrred (act A '' V)) (i : Fin n) :
    Pi.single i 1 ∈ Mv (act A '' V) hJ ↔ A i ∈ Mv V hI := by
  rw [MV_act hBA hI hT hJ, Matrix.single_vecMul, one_smul]
  rfl

lemma MV_generator_act (hBA : B * A = 1) (hI : IsIrred V) (hT : V ⊆ torus n)
    (hJ : IsIrred (act A '' V)) (i : Fin n)
    (h : ∀ m, m ∈ Mv V hI ↔ ∃ t : ℤ, m = t • A i) (m : Fin n → ℤ) :
    m ∈ Mv (act A '' V) hJ ↔ ∃ t : ℤ, m = t • (Pi.single i 1 : Fin n → ℤ) := by
  rw [MV_act hBA hI hT hJ, h]
  have hrow : (Pi.single i 1 : Fin n → ℤ) ᵥ* A = A i := by
    rw [Matrix.single_vecMul, one_smul]
    rfl
  apply exists_congr
  intro t
  rw [← hrow, ← Matrix.smul_vecMul]
  constructor
  · intro he
    have he' := congrArg (fun x => x ᵥ* B) he
    simpa only [Matrix.vecMul_vecMul, mul_eq_one_comm.mp hBA, Matrix.vecMul_one] using he'
  · exact fun he => congrArg (fun x => x ᵥ* A) he

end Eac3.Normal

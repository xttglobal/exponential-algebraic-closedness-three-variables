/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceSeparate

/-!
# Specializing every root of a least-degree equation

For an element algebraic over a domain choose a polynomial relation of
least degree.  When its leading coefficient stays nonzero, all the other
relations vanish at every specialized root.  The proof eliminates the
highest term without dividing in the coefficient domain.  A nonvanishing
condition is preserved by excluding the constant coefficient of a second
relation.
-/

namespace Eac3.Leg

open Polynomial

variable {A K : Type} [CommRing A] [IsDomain A] [Field K]
    {f : A →+* K} {x : K}

omit [IsDomain A] in
lemma least_relation (hf : Function.Injective f)
    (ha : ∃ p : A[X], p ≠ 0 ∧ p.eval₂ f x = 0) :
    ∃ p : A[X], p ≠ 0 ∧ 0 < p.natDegree ∧ p.eval₂ f x = 0 ∧
      ∀ q : A[X], q ≠ 0 → q.eval₂ f x = 0 → p.natDegree ≤ q.natDegree := by
  obtain ⟨p,⟨hp,he⟩,hmin⟩ :=
    (measure (fun q : A[X] => q.natDegree)).wf.has_min {q | q ≠ 0 ∧ q.eval₂ f x = 0} ha
  refine ⟨p,hp,?_,he,fun q hq hr => le_of_not_gt (hmin q ⟨hq,hr⟩)⟩
  by_contra! h
  have hc := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  rw [hc, eval₂_C] at he
  exact hp (hc.trans (by rw [(map_eq_zero_iff _ hf).mp he, map_zero]))

lemma specialize_all {p : A[X]} (hp : p ≠ 0) (he : p.eval₂ f x = 0)
    (hmin : ∀ q : A[X], q ≠ 0 → q.eval₂ f x = 0 → p.natDegree ≤ q.natDegree)
    (g : A →+* ℂ) (hg : g p.leadingCoeff ≠ 0) {u : ℂ} (hu : p.eval₂ g u = 0)
    (q : A[X]) (hq : q.eval₂ f x = 0) : q.eval₂ g u = 0 := by
  induction q using (measure (fun q : A[X] => q.natDegree)).wf.induction with
  | h q ih =>
    by_cases h0 : q = 0
    · rw [h0,eval₂_zero]
    let k := q.natDegree - p.natDegree
    let a := C p.leadingCoeff * q
    let b := C q.leadingCoeff * (X ^ k * p)
    have ha : a ≠ 0 := mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)) h0
    have hb : b ≠ 0 := mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr h0))
      (mul_ne_zero (pow_ne_zero _ X_ne_zero) hp)
    have hda : a.natDegree = q.natDegree := natDegree_C_mul (leadingCoeff_ne_zero.mpr hp)
    have hdb : b.natDegree = q.natDegree := by
      rw [show b = _ from rfl, natDegree_C_mul (leadingCoeff_ne_zero.mpr h0),
        natDegree_mul (pow_ne_zero _ X_ne_zero) hp, natDegree_X_pow]
      exact Nat.sub_add_cancel (hmin q h0 hq)
    have hd : a.degree = b.degree := by
      rw [degree_eq_natDegree ha, degree_eq_natDegree hb,hda,hdb]
    have hl : a.leadingCoeff = b.leadingCoeff := by simp [a,b,mul_comm]
    have hre : (a - b).eval₂ f x = 0 := by simp [a,b,eval₂_sub,eval₂_mul,hq,he]
    have hzero : (a - b).eval₂ g u = 0 := by
      by_cases hz : a - b = 0
      · rw [hz,eval₂_zero]
      apply ih _ _ hre
      change (a - b).natDegree < q.natDegree
      rw [← hda]
      exact natDegree_lt_natDegree hz (degree_sub_lt_left hd ha hl)
    simpa only [a,b,eval₂_sub,eval₂_mul,eval₂_C,hu,mul_zero,sub_zero,
      mul_eq_zero_iff_left hg] using hzero

/-- The nonzero auxiliary value D(x) remains nonzero on every specialized
root away from one hypersurface in the base. -/
lemma all_roots_open (hf : Function.Injective f)
    (ha : ∀ y : K, ∃ p : A[X], p ≠ 0 ∧ p.eval₂ f y = 0)
    (D : A[X]) (hD : D.eval₂ f x ≠ 0) :
    ∃ (p : A[X]) (d : A), d ≠ 0 ∧ 0 < p.natDegree ∧ p.eval₂ f x = 0 ∧
      ∀ g : A →+* ℂ, g d ≠ 0 → (p.map g).natDegree = p.natDegree ∧
      ∀ u : ℂ, p.eval₂ g u = 0 → D.eval₂ g u ≠ 0 ∧
      ∀ q : A[X], q.eval₂ f x = 0 → q.eval₂ g u = 0 := by
  obtain ⟨p,hp,hpd,he,hmin⟩ := least_relation hf (ha x)
  let y := D.eval₂ f x
  let _ : Algebra A K := f.toAlgebra
  have hy : IsAlgebraic A y := ha y
  obtain ⟨Q,hQ,hQ'⟩ := hy.exists_coeff_ne_zero_and_aeval_eq_zero
    (mem_nonZeroDivisors_iff_ne_zero.mpr hD)
  have hrel : (Q.comp D).eval₂ f x = 0 := by
    rw [eval₂_comp]
    exact hQ'
  refine ⟨p,p.leadingCoeff * Q.coeff 0,mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hQ,hpd,he,?_⟩
  intro g hg
  rw [map_mul,mul_ne_zero_iff] at hg
  refine ⟨natDegree_map_of_leadingCoeff_ne_zero g hg.1,fun u hu => ?_⟩
  have hall := specialize_all hp he hmin g hg.1 hu
  refine ⟨?_,hall⟩
  intro hz
  have h := hall _ hrel
  rw [eval₂_comp,hz,eval₂_at_zero] at h
  exact hg.2 h

end Eac3.Leg

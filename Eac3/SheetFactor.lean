/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetRoot
import Eac3.SheetLift
import Eac3.SurfaceHomogeneous

/-!
# A generic smooth point of a factor at infinity

The bad directions are detected by homogeneous equations. They exclude
the other factors, the critical points of the selected projection and
the directions where the affine discriminant can vanish at large radius.
-/

open MvPolynomial Set Filter Topology Metric

noncomputable section

namespace Eac3.Sheet

variable {n : ℕ} {F q : MvPolynomial (Fin (n + 1)) ℂ}

lemma degree_of_factor (hF : F ≠ 0) (hd : q ∣ topForm F) (h : 0 < degreeOf 0 q) :
    0 < degreeOf 0 F := by
  have hle : degreeOf 0 (topForm F) ≤ degreeOf 0 F := by
    rw [degreeOf_eq_sup, degreeOf_eq_sup, topForm, support_homogeneousComponent]
    exact Finset.sup_mono (Finset.filter_subset _ _)
  obtain ⟨S,hS⟩ := hd
  have hh : q * S ≠ 0 := hS ▸ topForm_ne_zero hF
  rw [hS,degreeOf_mul_eq (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at hle
  omega

lemma first_derivative (q : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial.finSuccEquiv ℂ n (pderiv 0 q) =
    (MvPolynomial.finSuccEquiv ℂ n q).derivative := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.finSuccEquiv_apply]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,Polynomial.derivative_add]
  | mul_X a i ha =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,ha,Polynomial.derivative_mul]
    cases i using Fin.cases
    · simp [finSuccEquiv_X_zero]
    · simp [finSuccEquiv_X_succ]

lemma not_dvd_pderiv (h : 0 < degreeOf 0 q) : ¬ q ∣ pderiv 0 q := by
  intro hd
  have hp : (MvPolynomial.finSuccEquiv ℂ n q).natDegree ≠ 0 := by
    rwa [natDegree_finSuccEquiv, ← Nat.pos_iff_ne_zero]
  have hh := (map_dvd_iff (MvPolynomial.finSuccEquiv ℂ n)).mpr hd
  rw [first_derivative] at hh
  exact (Polynomial.natDegree_derivative_lt hp).not_ge
    (Polynomial.natDegree_le_of_dvd hh (Polynomial.derivative_ne_zero.mpr hp))

lemma not_dvd_tail (h : 0 < degreeOf 0 q) {D : MvPolynomial (Fin n) ℂ} (hD : D ≠ 0) :
    ¬q ∣ rename Fin.succ D := by
  have hn : rename Fin.succ D ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.succ (Fin.succ_injective n))).mpr hD
  have h0 : degreeOf 0 (rename Fin.succ D) = 0 := by
    by_contra h'
    obtain ⟨i,_,hi⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h')
    exact i.succ_ne_zero hi
  rintro ⟨p,hp⟩
  have hl : q * p ≠ 0 := hp ▸ hn
  rw [hp, degreeOf_mul_eq (left_ne_zero_of_mul hl) (right_ne_zero_of_mul hl)] at h0
  omega

lemma tail_eval (D : MvPolynomial (Fin n) ℂ) (w : ℂ) (b : Fin n → ℂ) :
    eval (Fin.cons w b) (rename Fin.succ D) = eval b D := by
  rw [eval_rename]
  congr 1

lemma self_homogeneous {B : MvPolynomial (Fin n) ℂ} {k : ℕ}
    (h : B.IsHomogeneous k) (hn : B ≠ 0) : B.IsHomogeneous B.totalDegree := by
  rwa [h.totalDegree hn]

lemma bad_product {B C : MvPolynomial (Fin (n + 1)) ℂ} (hq : Irreducible q)
    (hb : ¬ q ∣ B) (hc : ¬ q ∣ C) : ¬ q ∣ B * C := fun h =>
  (hq.prime.dvd_or_dvd h).elim hb hc

lemma proj_simple (hf : Irreducible F) (hd : 0 < degreeOf 0 F) :
    ∃ D : MvPolynomial (Fin n) ℂ, D ≠ 0 ∧
      Simple (MvPolynomial.finSuccEquiv ℂ n F) {y | eval y D ≠ 0} := by
  let e := MvPolynomial.finSuccEquiv ℂ n
  have hp : Irreducible (e F) := (MulEquiv.irreducible_iff e).mpr hf
  have hn : (e F).natDegree ≠ 0 := by
    rw [show e = _ from rfl,natDegree_finSuccEquiv]
    exact hd.ne'
  obtain ⟨D,hD,h⟩ := avoid_resultant (e F) 1 hp hn (fun h => hp.not_isUnit (isUnit_of_dvd_one h))
  refine ⟨D,hD,fun y hy => ?_⟩
  obtain ⟨he,hn',hr⟩ := h (eval y) hy
  exact ⟨he,hn',fun x hx => (hr x hx).1⟩

/-- On this neighbourhood the limiting equation has exactly the roots
given by the selected smooth graph, regardless of the multiplicity. -/
lemma limiting_graph {w : ℂ} {b : Fin n → ℂ}
    {S : MvPolynomial (Fin (n + 1)) ℂ} {k : ℕ} (he : topForm F = q ^ k * S)
    (hs : eval (Fin.cons w b) S ≠ 0) (hw : eval (Fin.cons w b) q = 0)
    (hp : eval (Fin.cons w b) (pderiv 0 q) ≠ 0) :
    ∃ l : (Fin n → ℂ) → ℂ, l b = w ∧ AnalyticAt ℂ l b ∧
      (∀ᶠ y in 𝓝 b, eval (Fin.cons (l y) y) q = 0) ∧
      ∀ᶠ z : (Fin n → ℂ) × ℂ in 𝓝 (b,w),
        eval (Fin.cons z.2 z.1) (topForm F) = 0 → l z.1 = z.2 := by
  let P := MvPolynomial.finSuccEquiv ℂ n q
  have h0 : (P.map (eval b)).eval w = 0 := by rw [eval_first]; exact hw
  have h1 : (P.map (eval b)).derivative.eval w ≠ 0 := by
    rw [Polynomial.derivative_map,show P = _ from rfl,← first_derivative,eval_first]
    exact hp
  obtain ⟨l,hl,ha,hr,hu⟩ := Branches.local_root P b w h0 h1
  refine ⟨l,hl,ha,?_,?_⟩
  · filter_upwards [hr] with y hy
    rwa [← eval_first]
  have hn : Branches.value (MvPolynomial.finSuccEquiv ℂ n S) (b,w) ≠ 0 := by
    rwa [Branches.value,eval_first]
  filter_upwards [hu,(Branches.analytic_value _ (b,w)).continuousAt.eventually_ne hn] with z hz hz' h
  rw [Branches.value, eval_first] at hz'
  rw [he,map_mul,map_pow,mul_eq_zero_iff_right hz'] at h
  apply hz
  rw [Branches.value, show P = _ from rfl,eval_first]
  exact eq_zero_of_pow_eq_zero h

end Eac3.Sheet

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CurveImage
import Eac3.Field

/-!
# Choosing one analytic graph on a connected open set

A dominant additive projection contains the complement of a hypersurface.
Given finite analytic lists of possible torus coordinates on a convex open
part of that complement, a single choice from each list works throughout.
The proof uses the identity theorem for analytic functions of several
variables.
-/

namespace Eac3

open MvPolynomial Filter
open scoped Topology

variable {n : ℕ} {V : Set (Pt n)} {U : Set (Fin n → ℂ)}

theorem proj_generic_surj (hc : IsClosedG V) (hi : IsIrred V)
    (hd : vanishingIdeal ℂ (zc '' V) = ⊥) :
    ∃ D : MvPolynomial (Fin n) ℂ, D ≠ 0 ∧ ∀ z, eval z D ≠ 0 → ∃ w, mk z w ∈ V := by
  let d : Poly n := ∏ i : Fin n, X (.inr i)
  have ht (x : Pt n) : eval x d ≠ 0 ↔ x ∈ torus n := by
    simp [d, Finset.prod_ne_zero_iff, torus, wc]
  have hd' : d ∉ Iv V := by
    obtain ⟨x,hx⟩ := hi.1
    exact fun h => (ht x).mpr (hc.1 hx) (eval_mem_of_mem_Iv h hx)
  let p : Fin n → Poly n := fun i => X (.inl i)
  have ho := dense_open_image hi.2 p d hd'
  have he : (fun x : Pt n => fun i => eval x (p i)) = zc := by
    funext x i
    simp [p, zc]
  dsimp only at ho
  rw [he, hd, zeroLocus_bot] at ho
  obtain ⟨D,hD,ho⟩ := ho
  refine ⟨D,fun h => hD (Ideal.mem_bot.mpr h), fun z hz => ?_⟩
  obtain ⟨x,hx,hx',he'⟩ := ho z (Set.mem_univ _) hz
  have hez : zc x = z := (congrFun he x).symm.trans he'
  refine ⟨wc x, ?_⟩
  rw [← hez, mk_zc_wc]
  refine hc.2 x ((ht x).mp hx') ?_
  intro q hq
  simpa only [aeval_eq_eval] using (mem_zeroLocus_iff.mp hx) q hq

/-- In a finite cover by analytic zero loci, one equation vanishes everywhere. -/
lemma analytic_finite_cover {ι : Type} (ho : IsOpen U) (hconn : IsPreconnected U)
    (hne : U.Nonempty) (f : ι → (Fin n → ℂ) → ℂ) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (s : Finset ι) (hcov : ∀ z ∈ U, ∃ i ∈ s, f i z = 0) :
    ∃ i ∈ s, ∀ z ∈ U, f i z = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨z,hz⟩ := hne
    simpa using hcov z hz
  | @insert a s _ ih =>
    by_cases hs : ∀ z ∈ U, ∃ i ∈ s, f i z = 0
    · obtain ⟨i,hi,he⟩ := ih hs
      exact ⟨i,Finset.mem_insert_of_mem hi,he⟩
    push Not at hs
    obtain ⟨z,hz,hz'⟩ := hs
    have hnon : ∀ᶠ y in 𝓝 z, ∀ i ∈ s, f i y ≠ 0 :=
      (eventually_all_finset s).mpr fun i hi => (hf i z hz).continuousAt.eventually_ne (hz' i hi)
    have hev : f a =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hz, hnon] with y hy hy'
      obtain ⟨i,hi,he⟩ := hcov y hy
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact he
      · exact (hy' i hi he).elim
    have he := (hf a).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn hz hev
    exact ⟨a,Finset.mem_insert_self _ _,fun _ hy => he hy⟩

lemma analytic_eval_graph {w : Fin n → (Fin n → ℂ) → ℂ}
    (hw : ∀ i, AnalyticOnNhd ℂ (w i) U) (p : Poly n) :
    AnalyticOnNhd ℂ (fun z => eval (mk z (fun i => w i z)) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticOnNhd_const (𝕜 := ℂ) (s := U) (v := c))
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    apply hp.mul
    cases i with
    | inl j => exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).analyticOnNhd U
    | inr j => exact hw j

theorem select_analytic_branch {d : Fin n → ℕ}
    (hc : IsClosedG V) (ho : IsOpen U) (hconv : Convex ℝ U) (hne : U.Nonempty)
    (r : ∀ i, Fin (d i) → (Fin n → ℂ) → ℂ) (hr : ∀ i j, AnalyticOnNhd ℂ (r i j) U)
    (hcov : ∀ z ∈ U, ∃ b : ∀ i, Fin (d i), mk z (fun i => r i (b i) z) ∈ V)
    (hnz : ∀ z ∈ U, ∀ i j, r i j z ≠ 0) :
    ∃ b : ∀ i, Fin (d i), ∀ z ∈ U, mk z (fun i => r i (b i) z) ∈ V := by
  classical
  let x := fun (b : ∀ i, Fin (d i)) (z : Fin n → ℂ) => mk z (fun i => r i (b i) z)
  by_contra h
  push Not at h
  have bad (b : ∀ i, Fin (d i)) :
      ∃ p ∈ Iv V, ∃ z ∈ U, eval (x b z) p ≠ 0 := by
    obtain ⟨z,hz,hbad⟩ := h b
    by_contra! hh
    exact hbad (hc.2 (x b z) (fun i => hnz z hz i (b i)) (fun q hq => hh q hq z hz))
  choose p hp he using bad
  let f := fun b z => eval (x b z) (p b)
  have hf (b) : AnalyticOnNhd ℂ (f b) U :=
    analytic_eval_graph (w := fun i => r i (b i)) (fun i => hr i (b i)) (p b)
  have hcover (z) (hz : z ∈ U) : ∃ b ∈ Finset.univ, f b z = 0 := by
    obtain ⟨b,hb⟩ := hcov z hz
    exact ⟨b,Finset.mem_univ _,eval_mem_of_mem_Iv (hp b) hb⟩
  obtain ⟨b,_,hb⟩ := analytic_finite_cover ho hconv.isPreconnected hne f hf _ hcover
  obtain ⟨z,hz,hne'⟩ := he b
  exact hne' (hb z hz)

end Eac3

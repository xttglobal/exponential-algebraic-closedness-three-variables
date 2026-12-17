/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealCharacter

/-!
# Pairwise algebraic relations on the torus curve

At least one coordinate of each pair is transcendental over the additive
field. Put that coordinate first, use a separable equation for the other,
and expand in both variables. Keep only the coefficients that do not
vanish identically on the additive surface.
-/

namespace Eac3.RealCase
noncomputable section

open Eac3.Leg MvPolynomial Eac3.Normal Surface

abbrev Exps := Σ _ : ℕ, ℕ

def powers (F : AddPoly) (P : Equation) : Finset Exps :=
  P.support.sigma (fun j => active F (P.coeff j))

def scalar (P : Equation) (e : Exps) : AddPoly := (Leg.expand (P.coeff e.1)).coeff e.2

lemma eval_powers {F : AddPoly} {z : ZSpace} (hz : eval z F = 0)
    (t u : ℂ) (P : Equation) :
    (P.map (eval (base z t))).eval u =
      ∑ e ∈ powers F P, eval z (scalar P e) * t^e.2 * u^e.1 := by
  classical
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum,Polynomial.sum_def,powers,Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_expand,Polynomial.eval_map,Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro j _ hj
  simp only [scalar]
  rw [eval_inactive hz (show j ∉ active F (P.coeff i) from hj),zero_mul,zero_mul]

variable {F : AddPoly} {V : Set (Pt 3)}

lemma additive_zero (hd : DenseIn V F) {x : Pt 3} (hx : x ∈ V) : eval (zc x) F = 0 := by
  have hm : F ∈ vanishingIdeal ℂ (zc '' V) := hd.2.symm ▸ Ideal.subset_span (by simp)
  simpa only [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hm _ (Set.mem_image_of_mem _ hx)

set_option maxHeartbeats 700000 in
lemma coordinate_relation (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi) (i : Fin 3) :
    ∃ (s : Finset Exps) (G : Exps → AddPoly), s.Nonempty ∧
      (∀ e ∈ s, ¬ F ∣ G e) ∧ ∀ x ∈ V,
      ∑ e ∈ s, eval (zc x) (G e) * wc x 0 ^ e.2 * wc x i ^ e.1 = 0 := by
  obtain ⟨P,D,k,hD,hrel,hreg⟩ := sep_coord hc hi hd hF hm i
  have hx : ∃ x ∈ V, eval (surfaceProj x) D ≠ 0 := by
    by_contra! h
    apply hD
    simpa [mem_vanishingIdeal_iff,Set.forall_mem_image,aeval_eq_eval] using h
  obtain ⟨x,hx,hx'⟩ := hx
  have h0 := (hreg _ (proj_locus hi hF hm (b := surfaceProj x) (additive_zero hF hx)) hx').2.2.2
  rw [Polynomial.coeff_map] at h0
  have hD0 : P.coeff 0 ∉ vanishingIdeal ℂ (surfaceProj '' V) := by
    intro h
    apply h0
    simpa only [aeval_eq_eval] using mem_vanishingIdeal_iff.mp h _ (Set.mem_image_of_mem _ hx)
  obtain ⟨j,hj⟩ := active_nonempty hF hD0
  have hp0 : 0 ∈ P.support := Polynomial.mem_support_iff.mpr fun he => h0 (by rw [he,map_zero])
  refine ⟨powers F P,scalar P,⟨⟨0,j⟩,Finset.mem_sigma.mpr ⟨hp0,hj⟩⟩,?_,?_⟩
  · intro e he
    exact mem_active.mp (Finset.mem_sigma.mp he).2
  · intro y hy
    rw [← eval_powers (additive_zero hF hy)]
    exact hrel y hy

lemma perm_row (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    σ.permMatrix ℤ i = Pi.single (σ i) 1 := by
  funext j
  simp [Pi.single_apply,eq_comm]

lemma perm_torus (σ : Equiv.Perm (Fin 3)) (x : Pt 3) (i : Fin 3) :
    wc (act (σ.permMatrix ℤ) x) i = wc x (σ i) := by
  change wpow (σ.permMatrix ℤ i) (wc x) = _
  rw [perm_row]
  simp [wpow,Pi.single_apply]

lemma ordered_pair (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (i j : Fin 3) (hm : Pi.single i 1 ∉ Mv V hi) :
    ∃ (s : Finset Exps) (G : Exps → AddPoly), s.Nonempty ∧
      (∀ e ∈ s, ¬ F ∣ G e) ∧ ∀ x ∈ V,
      ∑ e ∈ s, eval (zc x) (G e) * wc x i ^ e.2 * wc x j ^ e.1 = 0 := by
  let σ := Equiv.swap 0 i
  let A := σ.permMatrix ℤ
  have hAA : A*A = 1 := by rw [show A*A = _ from (Matrix.permMatrix_mul σ σ).symm]; simp [σ]
  have hj := irred_act A hi hc.1
  have hm' : Pi.single 0 1 ∉ Mv (act A '' V) hj := by
    rw [MV_single_act hAA hi hc.1 hj,show A 0 = _ from perm_row σ 0,show σ 0 = i by simp [σ]]
    exact hm
  obtain ⟨s,G,hs,hG,hr⟩ := coordinate_relation (closed_act hAA hc) hj
    ((dim_act hAA hi hc.1).trans hd) (denseIn_act hAA hF) hm' (σ.symm j)
  refine ⟨s,fun e => pull A (G e),hs,?_,?_⟩
  · intro e he he'
    have hg := map_dvd (pull A) he'
    rw [pull_inv hAA] at hg
    exact hG _ he hg
  intro x hx
  have hh := hr (act A x) (Set.mem_image_of_mem _ hx)
  simp only [A,perm_torus,Equiv.apply_symm_apply,show σ 0 = i by simp [σ]] at hh
  simp only [eval_pull]
  exact hh

lemma free_of_pair (hi : IsIrred V) (ht : V ⊆ torus 3) (hh : 2 ≤ hv V hi)
    {i j : Fin 3} (hij : i ≠ j) : Pi.single i 1 ∉ Mv V hi ∨ Pi.single j 1 ∉ Mv V hi := by
  let _ := hi.2
  by_contra! h
  rcases hh.eq_or_lt with he|he
  · obtain ⟨m,_,hm⟩ := MV_rank_one hi ht he.symm
    obtain ⟨a,ha⟩ := (hm _).mp h.1
    obtain ⟨b,hb⟩ := (hm _).mp h.2
    have h1 := congrFun ha i
    have h2 := congrFun hb i
    have h3 := congrFun hb j
    simp only [Pi.single_eq_same,Pi.single_eq_of_ne hij,Pi.smul_apply,smul_eq_mul] at h1 h2 h3
    rcases mul_eq_zero.mp h2.symm with hz|hz
    · simp [hz] at h3
    · simp [hz] at h1
  · have h3 : hv V hi = 3 := by
      have hle : hv V hi ≤ 3 := Nat.sub_le _ _
      omega
    have hz := congrFun (MV_eq_zero_of_h3 hi.1 ht h3 _ h.1) i
    simp at hz

end
end Eac3.RealCase

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealWidth

/-!
# Logarithmic oscillation on a strip of simple roots
-/

namespace Eac3.RealCase
noncomputable section

open Set Eac3.Leg

def Bounds (U : Set ZSpace) (g : ZSpace → ℂ) (M K : ℝ) : Prop :=
  (∀ u ∈ U, u 0 = 0 → |(g u).re| ≤ M) ∧
  ∀ u ∈ U, ∀ v ∈ U, |(u 0).re - (v 0).re| ≤ 1 → |(g u).re - (g v).re| ≤ K

lemma Bounds.mono {U : Set ZSpace} {g : ZSpace → ℂ} {M K M' K' : ℝ} (h : Bounds U g M K)
    (hm : M ≤ M') (hk : K ≤ K') : Bounds U g M' K' :=
  ⟨fun u hu h0 => (h.1 u hu h0).trans hm, fun u hu v hv ht => (h.2 u hu v hv ht).trans hk⟩

lemma subinterval {U : Set ZSpace} (hU : Convex ℝ U) {u v : ZSpace}
    (hu : u ∈ U) (hv : v ∈ U) (hd : |(u 0).re - (v 0).re| ≤ 1) :
    ∃ W ⊆ U, IsPreconnected W ∧ u ∈ W ∧ v ∈ W ∧
      ∀ x ∈ W, ∀ y ∈ W, |(x 0).re - (y 0).re| ≤ 1 := by
  let L : ZSpace →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp (LinearMap.proj 0)
  let I := Set.uIcc (u 0).re (v 0).re
  refine ⟨U ∩ L ⁻¹' I,Set.inter_subset_left, (hU.inter
    ((convex_uIcc _ _).linear_preimage L)).isPreconnected,⟨hu,left_mem_uIcc⟩,⟨hv,right_mem_uIcc⟩,?_⟩
  rintro x ⟨_,hx⟩ y ⟨_,hy⟩
  change (x 0).re ∈ Set.uIcc _ _ at hx
  change (y 0).re ∈ Set.uIcc _ _ at hy
  rw [abs_le] at hd ⊢
  rcases mem_uIcc.mp hx with hx | hx <;> rcases mem_uIcc.mp hy with hy | hy <;>
    constructor <;> linarith

def oscillation (s : Finset ℕ) (C : ℝ) :=
  ((s ×ˢ s).card:ℝ) * (2*C + 2*Real.log s.card + 1)

lemma root_bounds {U : Set ZSpace} (hU : Convex ℝ U) {g : ZSpace → ℂ} (hg : ContinuousOn g U)
    {p : ZSpace → Polynomial ℂ} {s : Finset ℕ} {M C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ u ∈ U, (p u).support = s)
    (hr : ∀ u ∈ U, p u ≠ 0 ∧ (p u).IsRoot (Complex.exp (g u)))
    (h0 : ∀ u ∈ U, u 0 = 0 → ∀ i ∈ s, |logSize ((p u).coeff i)| ≤ M)
    (hc : ∀ u ∈ U, ∀ v ∈ U, |(u 0).re - (v 0).re| ≤ 1 → ∀ i ∈ s,
      |logSize ((p u).coeff i) - logSize ((p v).coeff i)| ≤ C) :
    Bounds U g (2*M + Real.log s.card) (oscillation s C) := by
  let T := s ×ˢ s
  let P := fun (u : ZSpace) (t : ℕ × ℕ) =>
    Balance (p u) (g u).re t.1 t.2 (Real.log s.card)
  have h (u) (hu : u ∈ U) : ∃ t ∈ T, P u t := by
    have hb := root_balance (hr u hu).1 (Complex.exp_ne_zero _) (hr u hu).2
    rw [hs u hu,logSize,Complex.norm_exp,Real.log_exp] at hb
    obtain ⟨i,hi,j,hj,he⟩ := hb
    exact ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,he⟩
  constructor
  · intro u hu hu0
    obtain ⟨⟨i,j⟩,hij,hp⟩ := h u hu
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    exact balance_zero hp (h0 u hu hu0 i hi) (h0 u hu hu0 j hj)
  intro u hu v hv hd
  obtain ⟨W,hw,hconn,hu',hv',hww⟩ := subinterval hU hu hv hd
  have hcont : ContinuousOn (fun u => (g u).re) W :=
    Complex.continuous_re.comp_continuousOn (hg.mono hw)
  have hL : 0 ≤ 2*C + 2*Real.log s.card := by linarith [Real.log_natCast_nonneg s.card]
  refine finite_width hconn hcont T P hL (fun x hx => h x (hw hx)) ?_ hu' hv'
  rintro x hx y hy ⟨i,j⟩ hij hp hq
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have hb := hc x (hw hx) y (hw hy) (hww x hx y hy)
  exact balance_varies hp hq (hb i hi) (hb j hj)

open MvPolynomial

lemma test_bounds {U : Set ZSpace} (hU : Convex ℝ U) {g : ZSpace → ℂ} (hg : ContinuousOn g U)
    {F : AddPoly} {S : Finset BasePoly} {P : Equation} {Z : ZSpace → ZSpace}
    {β : ℂ} {M C : ℝ} (hC : 0 ≤ C) (hS : ∀ i ∈ P.support, P.coeff i ∈ S)
    (hc : Conditions F S Z β U M C)
    (hr : ∀ u ∈ U, let p := P.map (eval (base (Z u) (param β (u 0))));
      p ≠ 0 ∧ p.IsRoot (Complex.exp (g u))) :
    Bounds U g (2*(M+C) + Real.log (terms F P).card) (oscillation (terms F P) C) := by
  classical
  refine root_bounds (p := fun u => P.map (eval (base (Z u) (param β (u 0)))))
    hU hg hC ?_ hr ?_ ?_
  · intro u hu
    ext i
    rw [Polynomial.mem_support_iff,Polynomial.coeff_map,terms,Finset.mem_filter]
    by_cases hi : i ∈ P.support
    · rw [and_iff_right hi]
      exact (hc _ (hS i hi)).1 u hu
    · have hz := not_not.mp (mt Polynomial.mem_support_iff.mpr hi)
      simp [hi,hz]
  · intro u hu h0 i hi
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hi
    rw [Polynomial.coeff_map]
    exact ((hc _ (hS i hi)).2 ha).1 u hu h0
  · intro u hu v hv hd i hi
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hi
    rw [Polynomial.coeff_map,Polynomial.coeff_map]
    exact ((hc _ (hS i hi)).2 ha).2 u hu v hv hd

end
end Eac3.RealCase

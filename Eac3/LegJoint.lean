/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegUniform
import Eac3.LegEncode

/-!
# A joint pair of slopes on a family of full fibres

The pair depends only on the variety. It is selected before the direction
at infinity is chosen. The outer separable equations also give a gap for
all roots which do not have the selected slope.
-/

namespace Eac3.Leg
noncomputable section

open MvPolynomial Filter

def ErrorAt (a : ℚ) (u : ℝ) (v : ℂ) : ℝ := |Real.log ‖v‖ - (a : ℝ) * u|

def Controlled (p : Polynomial ℂ) (k : ℕ) (a : ℚ) (u L : ℝ) : Prop :=
  p.natDegree = k ∧ p.Separable ∧ ∀ v, p.IsRoot v → v ≠ 0 ∧
    (ErrorAt a u v ≤ L ∨ 2 * L < ErrorAt a u v)

def Joint (V : Set (Pt 3)) (P Q : Equation) (k l : ℕ) (b c : ℚ)
    (y : SurfaceIndex → ℂ) (u L : ℝ) : Prop :=
  Controlled (P.map (eval y)) k b u L ∧ Controlled (Q.map (eval y)) l c u L ∧
    ∃ x ∈ V, surfaceProj x = y ∧ (P.map (eval y)).IsRoot (wc x 1) ∧
      (Q.map (eval y)).IsRoot (wc x 2) ∧ ErrorAt b u (wc x 1) ≤ L ∧ ErrorAt c u (wc x 2) ≤ L

lemma root_gap (S : Finset ℚ) (b : ℚ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (p : Polynomial ℂ) (k : ℕ) (u L : ℝ), 0 < u → 3 * L < δ * u →
      RegularRoots p k S u L → Controlled p k b u L := by
  obtain ⟨δ,hδ,h⟩ := finite_gap S (fun i => (i : ℝ) - b)
  refine ⟨δ,hδ,?_⟩
  intro p k u L hu hL hp
  refine ⟨hp.1,hp.2.1,fun x hx => ?_⟩
  obtain ⟨hn,i,hi,he⟩ := hp.2.2 x hx
  refine ⟨hn,or_iff_not_imp_right.mpr fun hh => ?_⟩
  have hh' := le_of_not_gt hh
  unfold ErrorAt at hh' ⊢
  have hsmall : |(i : ℝ) - b| < δ := by
    apply (mul_lt_mul_iff_left₀ hu).mp
    rw [← abs_of_pos hu,← abs_mul,abs_of_pos hu]
    apply lt_of_le_of_lt _ hL
    rw [abs_le]
    obtain ⟨h1,h2⟩ := abs_le.mp he
    obtain ⟨h3,h4⟩ := abs_le.mp hh'
    constructor <;> linarith
  rw [← sub_eq_zero.mp (h i hi hsmall)]
  exact he

variable {V : Set (Pt 3)} {F : AddPoly}

def code (N : ℕ) : Poly 3 := X (.inr 1) ^ N * X (.inr 2)

lemma code_ne_zero {x : Pt 3} (hx : x ∈ torus 3) (N : ℕ) : eval x (code N) ≠ 0 := by
  rw [code,map_mul,map_pow,eval_X,eval_X]
  exact mul_ne_zero (pow_ne_zero _ (hx 1)) (hx 2)

lemma code_log {x : Pt 3} (hx : x ∈ torus 3) (N : ℕ) :
    Real.log ‖eval x (code N)‖ = N * Real.log ‖wc x 1‖ + Real.log ‖wc x 2‖ := by
  rw [code,map_mul,map_pow,eval_X,eval_X,norm_mul,norm_pow]
  change Real.log (‖wc x 1‖ ^ N * ‖wc x 2‖) = _
  rw [Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (hx 1))) (norm_ne_zero_iff.mpr (hx 2)),
    Real.log_pow]

set_option maxHeartbeats 800000

theorem joint_estimates (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi) :
    ∃ (P Q : Equation) (k l : ℕ) (b c : ℚ) (S : Finset BasePoly) (C M ε : ℝ),
      0 ≤ C ∧ 0 < M ∧ 0 < ε ∧
      ∀ (y : SurfaceIndex → ℂ) (u L E : ℝ), eval (fun j => y (.inl j)) F = 0 →
        0 < u → 0 ≤ L → 2 * L + C ≤ E → M * E < ε * u →
        Estimates F S y u L → Joint V P Q k l b c y u E := by
  classical
  obtain ⟨P,k,A,S,C,hC,hP,hr⟩ := coordinate_roots hc hi hd hF hm 1
  obtain ⟨Q,l,B,T,D,hD,hQ,hs⟩ := coordinate_roots hc hi hd hF hm 2
  obtain ⟨N,hN⟩ := pair_estimates A B
  obtain ⟨a,U,H,hH,hY⟩ := auxiliary_root hc hi hd hF hm (code N)
    (fun x hx => code_ne_zero (hc.1 hx) N)
  obtain ⟨b,c,ε,hε,hpick⟩ := hN a
  obtain ⟨δ,hδ,hb⟩ := root_gap A b
  obtain ⟨η,hη,hc'⟩ := root_gap B c
  refine ⟨P,Q,k,l,b,c,S ∪ T ∪ U,C+D+H,N+3,min ε (min δ η),by positivity,by positivity,
    lt_min hε (lt_min hδ hη),?_⟩
  intro y u L E hy hu hL hE hsmall he
  have hE0 : 0 ≤ E := by linarith
  have hε' := hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le)
  have hδη := hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le)
  have hδ' := hδη.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le)
  have hη' := hδη.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le)
  have hNE : 0 ≤ (N : ℝ) * E := by positivity
  have hA := (hr y u L hy (he.mono (Finset.subset_union_left.trans
    Finset.subset_union_left))).mono (show 2 * L + C ≤ E by linarith)
  have hB := (hs y u L hy (he.mono (Finset.subset_union_right.trans
    Finset.subset_union_left))).mono (show 2 * L + D ≤ E by linarith)
  refine ⟨hb _ k u E hu (by linarith) hA,hc' _ l u E hu (by linarith) hB,?_⟩
  obtain ⟨x,hx,hxy,he'⟩ := hY y u L hy hu.le hL (he.mono Finset.subset_union_right)
  rw [code_log (hc.1 hx)] at he'
  have hPx := hP x hx
  have hQx := hQ x hx
  rw [hxy] at hPx hQx
  refine ⟨x,hx,hxy,hPx,hQx,?_⟩
  exact hpick u E _ _ hu (by linarith) (hA.2.2 _ hPx).2 (hB.2.2 _ hQx).2
    (he'.trans (by linarith))

def expBase (z : Fin 3 → ℂ) : SurfaceIndex → ℂ := base z (Complex.exp (z 0))

theorem joint_slopes (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi) :
    ∃ (P Q : Equation) (k l : ℕ) (b c : ℚ) (H : Finset AddPoly), (∀ G ∈ H, ¬ F ∣ G) ∧
      ∀ N : ℕ, ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ᶠ R : ℝ in atTop, ∀ z : Fin 3 → ℂ, eval z F = 0 →
        (∀ G ∈ H, (R ^ N)⁻¹ ≤ ‖eval z G‖ ∧ ‖eval z G‖ ≤ R ^ N) →
        B * Real.log R ≤ (z 0).re →
        Joint V P Q k l b c (expBase z) (z 0).re (K * Real.log R) := by
  obtain ⟨P,Q,k,l,b,c,S,C,M,ε,hC,hM,hε,hj⟩ := joint_estimates hc hi hd hF hm
  obtain ⟨H,hH,hp⟩ := profiles F S
  refine ⟨P,Q,k,l,b,c,H,hH,fun N => ?_⟩
  let K := 2 * (N + 1 : ℝ) + C
  let B := 2 * (N + 1 : ℝ) + M * K / ε
  have hK : 0 < K := by unfold K; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨K,B,hK,hB,?_⟩
  filter_upwards [hp,eventually_gt_atTop (0 : ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with R h hR hl z hz hg hu
  have hl' : 0 < Real.log R := by linarith
  have hu' : 0 < (z 0).re := lt_of_lt_of_le (by positivity) hu
  have ht : R ^ (2 * N + 2) ≤ ‖Complex.exp (z 0)‖ := by
    rw [Complex.norm_exp]
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_exp]
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hl'.le) hu
    unfold B
    linarith [show 0 ≤ M * K / ε by positivity]
  have he : Estimates F S (expBase z) (z 0).re ((N + 1 : ℝ) * Real.log R) := by
    have he' := h N z (Complex.exp (z 0)) hz hg ht
    rw [Complex.norm_exp,Real.log_exp] at he'
    exact he'
  refine hj _ _ _ _ hz hu' (by positivity) ?_ ?_ he
  · unfold K
    nlinarith
  · have hs : M * K < ε * B := by
      unfold B
      rw [mul_add ε,mul_div_cancel₀ _ hε.ne']
      linarith [show 0 < ε * (2 * (N + 1 : ℝ)) by positivity]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hu hε.le)
    rw [← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right hs hl'

end
end Eac3.Leg

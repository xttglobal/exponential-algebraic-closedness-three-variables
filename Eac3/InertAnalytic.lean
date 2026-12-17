/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertRelation
import Eac3.AnalyticFamily

/-!
# Analytic enumeration of the values of any one polynomial

Each root is attained in the surface, and every point of the fibre
has a value among the roots. In particular this applies to a linear
combination chosen to distinguish one point of a fibre from the others.
-/

open MvPolynomial Set Filter Topology
noncomputable section
namespace Eac3.Inert

variable {B : Set BasePoint} {U : Set ℂ}

lemma xt_analytic_values (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) (G : Test) :
    ∃ (d : ℕ) (D : XTPoly), D ≠ 0 ∧ 0 < d ∧
      ∀ (U : Set ℂ), IsOpen U → Convex ℝ U → U.Nonempty →
      ∀ g : ℂ → Fin 2 → ℂ, AnalyticOnNhd ℂ g U → (∀ u ∈ U, eval (g u) D ≠ 0) →
      ∃ r : Fin d → ℂ → ℂ, (∀ i, AnalyticOnNhd ℂ (r i) U) ∧
        ∀ u ∈ U, ∀ w : ℂ,
          (∃ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), xt b = g u ∧ eval b G = w) ↔
          ∃ i, r i u = w := by
  obtain ⟨P,D,hD,hp',hrel,hreg⟩ := xt_relation hp hd he G
  refine ⟨P.natDegree,D,hD,hp',fun U ho hc hne g hg h => ?_⟩
  have hi (i : Fin 2) : AnalyticOnNhd ℂ (fun u => g u i) U := fun u hu =>
    analyticAt_pi_iff.mp (hg u hu) i
  have hsc : IsSimplyConnected U := by
    have := hc.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace U)
  obtain ⟨r,hr,hr'⟩ := Family.roots (p := fun u => P.map (eval (g u)))
    ho hsc hne (fun _ hu => Family.analytic_value hi P hu)
    (fun u hu => (hreg _ (h u hu)).1) (fun u hu => (hreg _ (h u hu)).2.1)
  refine ⟨r,hr,fun u hu w => ?_⟩
  rw [← hr' u hu]
  refine ⟨?_,(hreg _ (h u hu)).2.2 w⟩
  rintro ⟨b,hb,hb',rfl⟩
  rw [← hb']
  exact hrel b hb

def xtAssemble (p : Fin 2 → ℂ) (y z : ℂ) : BasePoint :=
  Sum.elim ![p 0,y,z] (fun _ => p 1)

lemma xt_assemble (p : Fin 2 → ℂ) (y z : ℂ) : xt (xtAssemble p y z) = p := by
  funext i
  fin_cases i <;> rfl

lemma assemble_xt (b : BasePoint) : xtAssemble (xt b) (b (.inl 1)) (b (.inl 2)) = b := by
  funext i
  rcases i with i|⟨⟩
  · fin_cases i <;> rfl
  · rfl

lemma analytic_assemble {g : ℂ → Fin 2 → ℂ} {y z : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) (hy : AnalyticOnNhd ℂ y U) (hz : AnalyticOnNhd ℂ z U) :
    AnalyticOnNhd ℂ (fun u => xtAssemble (g u) (y u) (z u)) U := by
  intro u hu
  apply analyticAt_pi_iff.mpr
  rintro (i | ⟨⟩)
  · fin_cases i
    · exact analyticAt_pi_iff.mp (hg u hu) 0
    · exact hy u hu
    · exact hz u hu
  · exact analyticAt_pi_iff.mp (hg u hu) 1

def xtCode (n : ℕ) : Test := C (n:ℂ) * X (.inl 1) + X (.inl 2)

lemma choose_code {ι : Type} [Fintype ι] {p : Fin 2 → ℂ}
    (x : ι → BasePoint) (hx : ∀ i, xt (x i) = p) (b : BasePoint) (hb : xt b = p) :
    ∃ k : Fin (Fintype.card ι + 1), ∀ i, eval (x i) (xtCode k) = eval b (xtCode k) → x i = b := by
  by_contra! h
  choose f hf he using h
  obtain ⟨j,k,hjk,hf'⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have hj := hf j
  have hk := hf k
  rw [hf'] at hj
  simp only [xtCode,map_add,map_mul,eval_C,eval_X] at hj hk
  have hne : (j.val:ℂ) - (k.val:ℂ) ≠ 0 := sub_ne_zero.mpr fun e =>
    hjk (Fin.ext (Nat.cast_injective e))
  have hy : x (f k) (.inl 1) = b (.inl 1) := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((j.val:ℂ) - k.val) *
      (x (f k) (.inl 1) - b (.inl 1)) = 0 by linear_combination hj - hk)).resolve_left hne
  rw [hy,add_right_inj] at hk
  apply he k
  rw [← assemble_xt (x (f k)),hx,hy,hk,← hb,assemble_xt]

lemma select_xt {ι : Type} [Finite ι] (ho : IsOpen U) (hc : Convex ℝ U)
    {u : ℂ} (hu : u ∈ U) {x : ι → ℂ → BasePoint} (hx : ∀ i, AnalyticOnNhd ℂ (x i) U)
    (G : Test) {v : ℂ → ℂ} (hv : AnalyticOnNhd ℂ v U)
    (h : ∀ t ∈ U, ∃ i, x i t ∈ zeroLocus ℂ (vanishingIdeal ℂ B) ∧ eval (x i t) G = v t) :
    ∃ i, (∀ t ∈ U, x i t ∈ zeroLocus ℂ (vanishingIdeal ℂ B)) ∧ eval (x i u) G = v u := by
  have hf : ∃ᶠ t in 𝓝[≠] u, ∃ i,
      x i t ∈ zeroLocus ℂ (vanishingIdeal ℂ B) ∧ eval (x i t) G = v t :=
    ((ho.eventually_mem hu).filter_mono nhdsWithin_le_nhds).frequently.mono h
  obtain ⟨i,hi⟩ := frequently_exists.mp hf
  have ha (P : Test) : AnalyticOnNhd ℂ (fun t => eval (x i t) P) U :=
    Family.analytic_eval (fun j t ht => analyticAt_pi_iff.mp (hx i t ht) j) P
  refine ⟨i,fun t ht => ?_,(ha G).eqOn_of_preconnected_of_frequently_eq hv hc.isPreconnected
    hu (hi.mono fun _ h' => h'.2) hu⟩
  apply mem_zeroLocus_iff.mpr
  intro P hP
  rw [aeval_eq_eval]
  apply (ha P).eqOn_of_preconnected_of_frequently_eq (g := fun _ => 0)
    analyticOnNhd_const hc.isPreconnected hu _ ht
  exact hi.mono fun _ h' => by simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp h'.1 P hP

end Eac3.Inert

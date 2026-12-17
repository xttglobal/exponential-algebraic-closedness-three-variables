/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalGrowth

/-!
# Choosing a single rational slope

The angular perturbation can be rational, since the angular variable
is complex and the excluded zeros near the original rational slope are
isolated. A finite set of polynomials can be treated simultaneously.
-/

open MvPolynomial Filter Topology Metric
noncomputable section
namespace Eac3.RationalFactor

variable {A : ℂ} {e : ℕ} {q : ℚ}
variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ} {H : ℂ × ℂ → ℂ}

lemma rational_near {P : ℂ → Prop} (h : ∀ᶠ v in 𝓝[≠] (q:ℂ), P v) :
    ∃ v : ℚ, P (v:ℂ) := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (show (q:ℝ) < (q:ℝ) + r by linarith)
  refine ⟨v,hb ?_ ?_⟩
  · rw [← Complex.ofReal_ratCast,← Complex.ofReal_ratCast,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hv)]
    linarith
  · change (v:ℂ) ≠ (q:ℂ)
    exact_mod_cast (show v ≠ q by exact_mod_cast hv.ne')

lemma common_bound {ι : Type} (S : Finset ι) (f : ι → ℂ × ℂ → ℂ) {v : ℂ}
    (h : ∀ i ∈ S, ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ᶠ p in 𝓝 ((0:ℂ),v), p.1 ≠ 0 → bound C N p.1 (f i p)) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ᶠ p in 𝓝 ((0:ℂ),v), p.1 ≠ 0 →
      ∀ i ∈ S, bound C N p.1 (f i p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,0,le_rfl,Eventually.of_forall fun _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert i S _ ih =>
    obtain ⟨C,N,hC,hb⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨D,M,hD,hd⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨max C D,max N M,hC.trans (le_max_left _ _),?_⟩
    have hsmall : ∀ᶠ p in 𝓝 ((0:ℂ),v), ‖p.1‖ < 1 :=
      continuousAt_fst.norm.eventually_lt_const (by simp)
    filter_upwards [hsmall,hb,hd] with p hs hp hp' hn j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact bound_mono hn hs.le hC (le_max_left _ _) (le_max_left _ _) (hp hn)
    · exact bound_mono hn hs.le hD (le_max_right _ _) (le_max_right _ _) (hp' hn j hj')

theorem choose_slope (hi : IsIrred V) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∉ Mv V hi) (h2 : H2m F (Pi.single 0 1))
    (hA : A ≠ 0) (he : 0 < e) (h : onSheet F A e q H)
    {S : Finset (MvPolynomial SurfaceIndex ℂ)}
    (hs : ∀ P ∈ S, P ∉ vanishingIdeal ℂ (surfaceProj '' V)) :
    ∃ (v : ℚ) (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ᶠ p in 𝓝 ((0:ℂ),(v:ℂ)), p.1 ≠ 0 → AnalyticAt ℂ H p ∧
      eval (Fin.cons (H p) (coords A e p)) F = 0 ∧ ‖p.1‖ ≤ 1 ∧
      ∀ P ∈ S, bound C N p.1 (eval (lifted A e H p) P) := by
  refine rational_near (q := q) (P := fun v =>
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ᶠ p in 𝓝 ((0:ℂ),v), p.1 ≠ 0 → AnalyticAt ℂ H p ∧
      eval (Fin.cons (H p) (coords A e p)) F = 0 ∧ ‖p.1‖ ≤ 1 ∧
      ∀ P ∈ S, bound C N p.1 (eval (lifted A e H p) P)) ?_
  have ht : Tendsto (fun v : ℂ => ((0:ℂ),v)) (𝓝[≠] (q:ℂ)) (𝓝 ((0:ℂ),(q:ℂ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hall := (eventually_all_finset S).mpr fun P hp => slope_bound hi hF hm h2 hA he h (hs P hp)
  filter_upwards [hall,ht.eventually h.1.eventually_analyticAt.eventually_nhds,
    ht.eventually h.2.eventually_nhds] with v hv ha hf
  obtain ⟨C,N,hC,hb⟩ := common_bound S (fun P p => eval (lifted A e H p) P) hv
  refine ⟨C,N,hC,?_⟩
  have hsmall : ∀ᶠ p in 𝓝 ((0:ℂ),v), ‖p.1‖ < 1 :=
    continuousAt_fst.norm.eventually_lt_const (by simp)
  filter_upwards [ha,hf,hsmall,hb] with p hp hp' hl hu hn
  exact ⟨hp,hp' hn,hl.le,hu hn⟩

end Eac3.RationalFactor

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalPullback
import Eac3.AnalyticOrder

/-!
# Polynomial growth and separation from zero on a bounded chart

Clear powers of the radial parameter, then extract the first nonzero
coefficient. The isolated zeros theorem in the angular variable allows
a small change of slope. Near the new slope each exceptional polynomial
and its reciprocal are bounded by a common power of the inverse radius.
-/

open MvPolynomial Filter Topology Metric
noncomputable section
namespace Eac3.RationalFactor

variable {A : ℂ} {e : ℕ} {q : ℚ}
variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ} {H : ℂ × ℂ → ℂ}

lemma clear_polynomial {σ : Type} {b : ℂ × ℂ} {u : ℂ × ℂ → σ → ℂ}
    (hu : ∀ i, ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g b ∧ ∀ p : ℂ × ℂ, p.1 ≠ 0 →
      g p = p.1 ^ e * u p i) (P : MvPolynomial σ ℂ) :
    ∃ (k : ℕ) (f : ℂ × ℂ → ℂ), AnalyticAt ℂ f b ∧ ∀ p : ℂ × ℂ, p.1 ≠ 0 →
      f p = p.1 ^ k * eval (u p) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ => c,analyticAt_const,fun p _ => by simp⟩
  | add P Q hp hq =>
    obtain ⟨k,f,hf,hf'⟩ := hp
    obtain ⟨l,g,hg,hg'⟩ := hq
    refine ⟨k+l,fun p => p.1^l*f p + p.1^k*g p,
      ((analyticAt_fst.pow _).mul hf).add ((analyticAt_fst.pow _).mul hg),?_⟩
    intro p hp
    dsimp only
    rw [hf' p hp,hg' p hp,map_add,pow_add]
    ring
  | mul_X P i hp =>
    obtain ⟨k,f,hf,hf'⟩ := hp
    obtain ⟨g,hg,hg'⟩ := hu i
    refine ⟨k+e,fun p => f p * g p,hf.mul hg,?_⟩
    intro p hp
    dsimp only
    rw [hf' p hp,hg' p hp,map_mul,eval_X,pow_add]
    ring

lemma cleared (A : ℂ) (e : ℕ) (hH : AnalyticAt ℂ H (0,(q:ℂ))) (P : MvPolynomial SurfaceIndex ℂ) :
    ∃ (k : ℕ) (f : ℂ × ℂ → ℂ), AnalyticAt ℂ f (0,(q:ℂ)) ∧ ∀ p : ℂ × ℂ, p.1 ≠ 0 →
      f p = p.1 ^ k * eval (lifted A e H p) P := by
  apply clear_polynomial (e := e) _ P
  rintro (i | ⟨⟩)
  · fin_cases i
    · exact ⟨_,(analyticAt_fst.pow e).mul hH,fun _ _ => rfl⟩
    · refine ⟨fun _ => A,analyticAt_const,?_⟩
      intro p hp
      exact (mul_div_cancel₀ _ (pow_ne_zero e hp)).symm
    · refine ⟨fun p => A*p.2,analyticAt_const.mul analyticAt_snd,?_⟩
      intro p hp
      exact (mul_div_cancel₀ _ (pow_ne_zero e hp)).symm
  · exact ⟨_,(analyticAt_fst.pow e).mul hH.cexp,fun _ _ => rfl⟩

def bound (C : ℝ) (N : ℕ) (s w : ℂ) : Prop :=
  1 ≤ C * (‖s‖⁻¹)^N * ‖w‖ ∧ ‖w‖ ≤ C * (‖s‖⁻¹)^N

lemma bound_mono {C D : ℝ} {N M : ℕ} {s w : ℂ} (hs : s ≠ 0) (hs' : ‖s‖ ≤ 1)
    (hc : 1 ≤ C) (hcd : C ≤ D) (hn : N ≤ M) (hb : bound C N s w) : bound D M s w := by
  have hr : 1 ≤ ‖s‖⁻¹ := one_le_inv₀ (norm_pos_iff.mpr hs) |>.mpr hs'
  have hl : C * (‖s‖⁻¹)^N ≤ D * (‖s‖⁻¹)^M :=
    mul_le_mul hcd (pow_le_pow_right₀ hr hn) (by positivity) (by linarith)
  exact ⟨hb.1.trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),hb.2.trans hl⟩

lemma bound_of_power {C : ℝ} (hc : 1 ≤ C) {k l : ℕ} {s w g : ℂ}
    (hs : s ≠ 0) (hs' : ‖s‖ ≤ 1) (hl : 1 ≤ C*‖g‖) (hu : ‖g‖ ≤ C)
    (h : s ^ k * w = s ^ l * g) : bound C (k+l) s w := by
  have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hr : 1 ≤ ‖s‖⁻¹ := (one_le_inv₀ hpos).mpr hs'
  have he := congrArg norm h
  simp only [norm_mul,norm_pow] at he
  have h1 : ‖s‖ ^ k * ‖w‖ ≤ C :=
    he.le.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hpos.le hs')).trans hu)
  have h2 : ‖s‖ ^ l ≤ C * ‖w‖ := by
    calc
      _ ≤ ‖s‖^l * (C * ‖g‖) := le_mul_of_one_le_right (by positivity) hl
      _ = C * (‖s‖^l * ‖g‖) := by ring
      _ = C * (‖s‖^k * ‖w‖) := by rw [he]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hpos.le hs')) (by linarith)
  constructor
  · have he' : 1 ≤ C * ‖s‖⁻¹ ^ l * ‖w‖ := by
      rw [inv_pow, mul_right_comm,← div_eq_mul_inv,one_le_div (by positivity)]
      exact h2
    exact he'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (by omega)) (by linarith)) (norm_nonneg _))
  · have he' : ‖w‖ ≤ C * ‖s‖⁻¹ ^ k := by
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      exact h1
    exact he'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega)) (by linarith))

lemma unit_bounds {g : ℂ × ℂ → ℂ} {x : ℂ × ℂ} (hg : ContinuousAt g x) (hn : g x ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ y in 𝓝 x, 1 ≤ C * ‖g y‖ ∧ ‖g y‖ ≤ C := by
  let C := ‖g x‖ + ‖g x‖⁻¹ + 1
  have hp := norm_pos_iff.mpr hn
  have hl : 1 < C * ‖g x‖ := by
    rw [← div_lt_iff₀ hp,one_div]
    unfold C
    linarith
  have hu : ‖g x‖ < C := by unfold C; linarith [inv_pos.mpr hp]
  refine ⟨C,by unfold C; linarith [inv_pos.mpr hp],?_⟩
  filter_upwards [((tendsto_const_nhds (x := C)).mul hg.norm).eventually_const_lt hl,
    hg.norm.eventually_lt_const hu] with y h1 h2
  exact ⟨h1.le,h2.le⟩

lemma slope_bound (hi : IsIrred V) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∉ Mv V hi) (h2 : H2m F (Pi.single 0 1))
    (hA : A ≠ 0) (he : 0 < e) (h : onSheet F A e q H)
    {P : MvPolynomial SurfaceIndex ℂ} (hp : P ∉ vanishingIdeal ℂ (surfaceProj '' V)) :
    ∀ᶠ v in 𝓝[≠] (q:ℂ), ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧
      ∀ᶠ p in 𝓝 ((0:ℂ),v), p.1 ≠ 0 → bound C N p.1 (eval (lifted A e H p) P) := by
  obtain ⟨k,f,hf,hc⟩ := cleared A e h.1 P
  have hn : ¬ ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), f p = 0 := by
    intro hz
    apply punctured_nonzero hi hF hm h2 hA he h hp
    filter_upwards [hz] with p hp hs
    rw [hc p hs,mul_eq_zero] at hp
    exact hp.resolve_left (pow_ne_zero _ hs)
  obtain ⟨l,g,hg,hg',hn'⟩ := analytic_remove_power hf hn
  have ha : AnalyticAt ℂ (fun v => g (0,v)) (q:ℂ) :=
    hg.comp (f := fun v => (0,v)) (analyticAt_const.prod analyticAt_id)
  have hv := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn'
  have ht : Tendsto (fun v : ℂ => ((0:ℂ),v)) (𝓝[≠] (q:ℂ)) (𝓝 ((0:ℂ),(q:ℂ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [hv,ht.eventually hg.eventually_analyticAt,ht.eventually hg'.eventually_nhds]
    with v hv' hgv hgv'
  obtain ⟨C,hC,hb⟩ := unit_bounds hgv.continuousAt hv'
  refine ⟨C,k+l,hC,?_⟩
  have hm' : ∀ᶠ p in 𝓝 ((0:ℂ),v), ‖p.1‖ < 1 :=
    continuousAt_fst.norm.eventually_lt_const (by simp)
  filter_upwards [hgv',hb,hm'] with p hp hbp hp' hs
  exact bound_of_power hC hs hp'.le hbp.1 hbp.2 ((hc p hs).symm.trans hp)

end Eac3.RationalFactor

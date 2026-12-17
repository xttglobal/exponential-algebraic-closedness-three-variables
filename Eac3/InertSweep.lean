/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertDisk

/-!
# Uniform bounds on expanding disks

The parameter ranges over disks centred at the positive real number R
with radius R/2. A logarithmic change of parameter lets the same disks
probe any punctured neighbourhood in the exponential graph.
-/

open Filter Topology Bornology Metric MvPolynomial
noncomputable section
namespace Eac3.Inert

def sweep : Filter (ℝ × ℂ) :=
  (atTop : Filter ℝ).bind fun r => (𝓟 (ball (r : ℂ) (r/2))).map (Prod.mk r)

lemma eventually_sweep {P : ℝ × ℂ → Prop} :
    (∀ᶠ p in sweep, P p) ↔ ∀ᶠ R : ℝ in atTop, ∀ z ∈ ball (R : ℂ) (R/2), P (R,z) := by
  simp only [sweep,eventually_bind,eventually_map,eventually_principal]

lemma sweep_fst : Tendsto Prod.fst sweep atTop := by
  refine Filter.tendsto_atTop.mpr fun a => eventually_sweep.mpr ?_
  filter_upwards [eventually_ge_atTop a] with R hR z _
  exact hR

lemma sweep_bounds : ∀ᶠ p in sweep, 1 ≤ p.1 ∧ p.1/2 ≤ p.2.re ∧
    p.2.re ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2*p.1 := by
  rw [eventually_sweep]
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR z hz
  rw [mem_ball,dist_eq_norm] at hz
  have h := abs_le.mp (Complex.abs_re_le_norm (z - R))
  rw [Complex.sub_re,Complex.ofReal_re] at h
  have ht := norm_le_norm_sub_add z (R:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ R)] at ht
  exact ⟨hR,by linarith,Complex.re_le_norm z,by linarith⟩

lemma sweep_re : Tendsto (fun p : ℝ × ℂ => p.2.re) sweep atTop :=
  tendsto_atTop_mono' sweep (sweep_bounds.mono fun _ h => h.2.1)
    (sweep_fst.atTop_div_const (by norm_num))

lemma sweep_snd : Tendsto Prod.snd sweep (cobounded ℂ) :=
  tendsto_norm_atTop_iff_cobounded.mp (tendsto_atTop_mono (fun _ => Complex.re_le_norm _) sweep_re)

lemma sweep_exp_neg : Tendsto (fun p : ℝ × ℂ => Complex.exp (-p.2)) sweep (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [Complex.norm_exp,Complex.neg_re]
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp sweep_re

def PathType (x : ℂ → ℂ) : Prop :=
  x = id ∨ x = (fun z => -z) ∨ ∃ x₀, x = fun z => x₀ + Complex.exp (-z)

def Moderate (v : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in sweep, v p.2 ≠ 0 ∧ |Real.log ‖v p.2‖| ≤ C*p.1

lemma Moderate.bounds {v : ℂ → ℂ} (h : Moderate v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ p in sweep,
      1 ≤ Real.exp (C*p.1) * ‖v p.2‖ ∧ ‖v p.2‖ ≤ Real.exp (C*p.1) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with p hp
  have hn := norm_pos_iff.mpr hp.1
  have hh := abs_le.mp hp.2
  refine ⟨?_,(Real.log_le_iff_le_exp hn).mp hh.2⟩
  conv_rhs => rhs; rw [← Real.exp_log hn]
  rw [← Real.exp_add,Real.one_le_exp_iff]
  linarith

lemma PathType.analytic {x : ℂ → ℂ} (h : PathType x) {U : Set ℂ} : AnalyticOnNhd ℂ x U := by
  rcases h with rfl | rfl | ⟨x₀,rfl⟩
  · exact analyticOnNhd_id
  · exact analyticOnNhd_id.neg
  exact fun _ _ => analyticAt_const.add analyticAt_id.neg.cexp

lemma PathType.derivative {x : ℂ → ℂ} (h : PathType x) : Moderate (deriv x) := by
  refine ⟨2,by norm_num,?_⟩
  filter_upwards [sweep_bounds] with p hp
  rcases h with rfl | rfl | ⟨x₀,rfl⟩
  · rw [deriv_id']
    refine ⟨one_ne_zero,?_⟩
    rw [norm_one,Real.log_one,abs_zero]
    linarith [hp.1]
  · change deriv Neg.neg p.2 ≠ 0 ∧ |Real.log ‖deriv Neg.neg p.2‖| ≤ _
    rw [deriv_neg']
    refine ⟨neg_ne_zero.mpr one_ne_zero,?_⟩
    rw [norm_neg,norm_one,Real.log_one,abs_zero]
    linarith [hp.1]
  have hh := (((hasDerivAt_id' p.2).neg.cexp).const_add x₀).deriv
  simp only [Pi.neg_apply] at hh
  rw [hh,mul_neg,mul_one]
  refine ⟨neg_ne_zero.mpr (Complex.exp_ne_zero _),?_⟩
  rw [norm_neg,Complex.norm_exp,Complex.neg_re,Real.log_exp,abs_neg]
  exact (Complex.abs_re_le_norm _).trans hp.2.2.2

lemma at_finite_point {P : XTPoly} (hP : P ≠ 0) (x₀ : ℂ) :
    Moderate (fun z => eval (expPair (x₀ + Complex.exp (-z))) P) := by
  let F := fun z => eval (expPair z) P
  have hf : AnalyticOnNhd ℂ F Set.univ := analytic_pair_eval P
  have hn : ¬ ∀ᶠ z in 𝓝 x₀, F z = 0 := by
    intro hh
    obtain ⟨x,hx⟩ := good_nonempty hP
    exact hx (hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (Set.mem_univ x₀) hh (Set.mem_univ x))
  obtain ⟨n,g,hg,hg₀,he⟩ :=
    (hf x₀ (Set.mem_univ _)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  let x := fun p : ℝ × ℂ => x₀ + Complex.exp (-p.2)
  have hx : Tendsto x sweep (𝓝 x₀) := by
    simpa only [add_zero] using sweep_exp_neg.const_add x₀
  have hlog := (hg.continuousAt.norm.log (norm_ne_zero_iff.mpr hg₀)).abs.tendsto.comp hx
  let C := |Real.log ‖g x₀‖| + 1
  have hC : 1 ≤ C := by unfold C; linarith [abs_nonneg (Real.log ‖g x₀‖)]
  refine ⟨2*n+C,by linarith [Nat.cast_nonneg (α := ℝ) n],?_⟩
  filter_upwards [sweep_bounds,hx.eventually he,hx.eventually (hg.continuousAt.eventually_ne hg₀),
    hlog.eventually_lt_const (show |Real.log ‖g x₀‖| < C by unfold C; linarith)] with p hp he' hg' hc
  change F (x p) ≠ 0 ∧ |Real.log ‖F (x p)‖| ≤ _
  rw [he',show x p - x₀ = Complex.exp (-p.2) by simp [x],smul_eq_mul]
  have ht := pow_ne_zero n (Complex.exp_ne_zero (-p.2))
  refine ⟨mul_ne_zero ht hg',?_⟩
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr hg'),
    norm_pow,Real.log_pow,Complex.norm_exp,Real.log_exp,Complex.neg_re]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg n)]
  change |Real.log ‖g (x p)‖| < C at hc
  have hu := (Complex.abs_re_le_norm p.2).trans hp.2.2.2
  nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hp.1 (by linarith : 0 ≤ C)]

end Eac3.Inert

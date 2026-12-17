/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalPullback
import Eac3.ConeRegion
import Eac3.ConeLog

/-!
# Fitting a ramified chart around a lattice ray

Choose a lattice vector of the prescribed rational slope. After
dilation, all points of the cone give parameters in the desired
neighbourhood, regardless of the chosen root of the radial parameter.
A single analytic choice exists since the cone is convex.
-/

open Set Filter Topology Metric
noncomputable section
namespace Eac3.RationalFactor

variable {A : ℂ} {e : ℕ}

def lattice (a : Plane) : Prop := ∀ i, ∃ t : ℤ, a i = t * (2 * Real.pi * Complex.I)

lemma lattice_slope (q : ℚ) :
    ∃ b : Plane, lattice b ∧ b 0 ≠ 0 ∧ b 1 / b 0 = (q:ℂ) := by
  let u : ℂ := 2 * Real.pi * Complex.I
  have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hd : (q.den:ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  refine ⟨![(q.den:ℂ)*u,(q.num:ℂ)*u],?_,mul_ne_zero hd hu,?_⟩
  · intro i
    fin_cases i
    · exact ⟨(q.den:ℤ),by simp [u]⟩
    · exact ⟨q.num,rfl⟩
  · change (q.num:ℂ) * u / ((q.den:ℂ)*u) = (q:ℂ)
    rw [mul_div_mul_right _ _ hu,Rat.cast_def]

lemma lattice_dilate {b : Plane} (hb : lattice b) (m : ℕ) : lattice ((m:ℝ) • b) := by
  intro i
  obtain ⟨t,ht⟩ := hb i
  exact ⟨(m:ℤ)*t,by simp [Complex.real_smul,ht,mul_assoc]⟩

lemma near_ratio (A : ℂ) {b : Plane} (hb : b 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) (e : ℕ) :
    ∀ᶠ x : ℝ × Plane in 𝓝 (0,b), x.2 0 ≠ 0 ∧ ‖(x.1:ℂ)*A / x.2 0‖ < ε^e ∧
      dist (x.2 1 / x.2 0) (b 1 / b 0) < ε := by
  have ht (i : Fin 2) : ContinuousAt (fun x : ℝ × Plane => x.2 i) (0,b) := by fun_prop
  have hs : ContinuousAt (fun x : ℝ × Plane => (x.1:ℂ)*A / x.2 0) (0,b) :=
    ((Complex.continuous_ofReal.continuousAt.comp continuousAt_fst).mul continuousAt_const).div
      (ht 0) hb
  exact ((ht 0).eventually_ne hb).and
    ((hs.norm.eventually_lt_const (by simp [pow_pos hε e])).and
      (((ht 1).div (ht 0) hb).eventually (ball_mem_nhds _ hε)))

lemma cone_estimate (A : ℂ) (e : ℕ) {v : ℚ} {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Plane, lattice a ∧ 1 ≤ ‖a‖ ∧
      ∀ y ∈ Cone.region a, y 0 ≠ 0 ∧ ‖A / y 0‖ < ε^e ∧ dist (y 1 / y 0) (v:ℂ) < ε := by
  obtain ⟨b,hl,hb,hv⟩ := lattice_slope v
  obtain ⟨δ,hδ,hn⟩ := Metric.eventually_nhds_iff.mp (near_ratio A hb hε e)
  have hb' : b ≠ 0 := fun h => hb (congrFun h _)
  obtain ⟨m,hm,ha,hm'⟩ := Cone.good_scale hδ hb'
  refine ⟨(m:ℝ) • b,lattice_dilate hl _,ha,?_⟩
  rintro y ⟨t,ht,hy⟩
  have ht' : 0 < t := by linarith
  have hmp : 0 < (m:ℝ) := by linarith
  have hz : (((t * m)⁻¹ : ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (mul_pos ht' hmp).ne')
  obtain ⟨h0,h1,h2⟩ := hn (Cone.near_direction b hm hm' ht hy)
  dsimp only [Pi.smul_apply,Complex.real_smul] at h0 h1 h2
  rw [mul_div_mul_left _ _ hz] at h1 h2
  rw [hv] at h2
  exact ⟨right_ne_zero_of_mul h0,h1,h2⟩

lemma cone_root {a : Plane} (hA : A ≠ 0) (he : 0 < e)
    (ha : ∀ y ∈ Cone.region a, y 0 ≠ 0) :
    ∃ s : Plane → ℂ, AnalyticOnNhd ℂ s (Cone.region a) ∧
      ∀ y ∈ Cone.region a, s y ≠ 0 ∧ (s y)^e = A / y 0 := by
  let f := fun y : Plane => A / y 0
  have hf : AnalyticOnNhd ℂ f (Cone.region a) := fun y hy => analyticAt_const.div
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt y) (ha y hy)
  obtain ⟨L,hL,hL'⟩ := analytic_log_on_convex (Cone.region_open a) (Cone.region_convex a)
    (Cone.region_nonempty a) hf (fun y hy => div_ne_zero hA (ha y hy))
  refine ⟨fun y => Complex.exp (L y / (e:ℂ)),fun y hy => (hL y hy).div_const.cexp,
    fun y hy => ⟨Complex.exp_ne_zero _,?_⟩⟩
  have he' : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [← Complex.exp_nat_mul,mul_div_cancel₀ _ he',hL' y hy]

theorem chart_cone (hA : A ≠ 0) (he : 0 < e) {v : ℚ} {P : ℂ × ℂ → Prop}
    (h : ∀ᶠ p in 𝓝 ((0:ℂ),(v:ℂ)), p.1 ≠ 0 → P p) :
    ∃ (a : Plane) (s : Plane → ℂ), lattice a ∧ 1 ≤ ‖a‖ ∧ AnalyticOnNhd ℂ s (Cone.region a) ∧
      ∀ y ∈ Cone.region a, y 0 ≠ 0 ∧ s y ≠ 0 ∧ (s y)^e = A / y 0 ∧ P (s y,y 1 / y 0) := by
  obtain ⟨ε,hε,hn⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨a,hl,ha,hb⟩ := cone_estimate A e (v := v) hε
  obtain ⟨s,hs,hse⟩ := cone_root hA he (a := a) (fun y hy => (hb y hy).1)
  refine ⟨a,s,hl,ha,hs,fun y hy => ?_⟩
  obtain ⟨h0,h1,h2⟩ := hb y hy
  obtain ⟨hsn,hsp⟩ := hse y hy
  refine ⟨h0,hsn,hsp,hn ?_ hsn⟩
  rw [Prod.dist_eq,max_lt_iff,dist_zero_right]
  refine ⟨?_,h2⟩
  rw [← hsp,norm_pow] at h1
  exact lt_of_not_ge fun hge => h1.not_ge (pow_le_pow_left₀ hε.le hge _)

lemma inverse_bound (he : 0 < e) {s : ℂ} (hs : s ≠ 0)
    (hs' : ‖s‖ ≤ 1) {a y : Plane} (hp : s^e = A / y 0)
    {t : ℝ} (ht : 1 ≤ t) (hy : y ∈ ball (t • a) (2*t)) :
    ‖s‖⁻¹ ≤ max 1 ((‖a‖+2) / ‖A‖) * t := by
  have ht' : 0 < t := by linarith
  have hr : 1 ≤ ‖s‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hs)).mpr hs'
  calc
    _ ≤ ‖s‖⁻¹ ^ e := le_self_pow₀ hr he.ne'
    _ = ‖y 0‖ / ‖A‖ := by rw [inv_pow,← norm_pow,hp,norm_div,inv_div]
    _ ≤ (‖a‖+2) / ‖A‖ * t := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      have hu := norm_le_of_mem_closedBall (ball_subset_closedBall hy)
      rw [norm_smul, Real.norm_of_nonneg ht'.le] at hu
      refine (norm_le_pi_norm _ _).trans ?_
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) ht'.le

end Eac3.RationalFactor

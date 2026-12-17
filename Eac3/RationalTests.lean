/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegProfile

/-!
# Evaluating the section tests near a pole

The exponential in the first coordinate dominates every fixed power
of the scale. A polynomial in this exponential is controlled by its
highest term whose coefficient survives on the additive surface.
-/

open Filter MvPolynomial
noncomputable section
namespace Eac3.RationalFactor

variable {a : ℕ} {R c C T : ℝ} {V : Set (Pt 3)} {F : Leg.AddPoly}

lemma exp_pole (ha : 0 < a) (hc : 0 < c) (N : ℕ) :
    ∀ᶠ R : ℝ in atTop, R^(2*N+2) ≤ Real.exp (c * R^a) := by
  let m : ℝ := ((2*N+2:ℕ) : ℝ)
  have hm : 0 < m := by unfold m; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),
    Real.isLittleO_log_id_atTop.bound (div_pos hc hm)] with R hR h
  have hR0 : 0 < R := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hR),id_eq,Real.norm_of_nonneg hR0.le] at h
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
  change m * Real.log R ≤ _
  calc
    _ ≤ m * (c / m * R) := mul_le_mul_of_nonneg_left h hm.le
    _ = c * R := by rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']
    _ ≤ c * R^a := mul_le_mul_of_nonneg_left (le_self_pow₀ hR ha.ne') hc.le

lemma test_size {x : ℂ} (hn : x ≠ 0) (h : |Real.log ‖x‖| ≤ T) :
    1 ≤ Real.exp T * ‖x‖ ∧ ‖x‖ ≤ Real.exp T := by
  have hx := norm_pos_iff.mpr hn
  refine ⟨?_,(Real.log_le_iff_le_exp hx).mp (abs_le.mp h).2⟩
  rw [← Real.log_nonneg_iff (by positivity),Real.log_mul (Real.exp_pos _).ne' hx.ne',
    Real.log_exp]
  linarith [(abs_le.mp h).1]

lemma log_test_bound {K : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R) :
    Real.log (Real.exp (K * R^a)^2 + 1) ≤ (2*K+1)*R^a := by
  have ht := one_le_pow₀ (n := a) hR
  have h1 : 1 ≤ Real.exp (K * R^a)^2 :=
    one_le_pow₀ (Real.one_le_exp_iff.mpr (mul_nonneg hK (by linarith)))
  have h2 : 2 ≤ Real.exp (R^a) := by linarith [Real.add_one_le_exp (R^a)]
  rw [Real.log_le_iff_le_exp (by positivity),add_mul,one_mul,mul_assoc,Real.exp_add,
    show (2 : ℝ) = (2:ℕ) by norm_num,Real.exp_nat_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (Real.exp (K * R^a)))]

lemma pole_tests (hF : DenseIn V F) {S : Finset Leg.BasePoly}
    (hS : ∀ D ∈ S, D ∉ vanishingIdeal ℂ (surfaceProj '' V)) :
    ∃ H : Finset Leg.AddPoly, (∀ G ∈ H, ¬ F ∣ G) ∧
      ∀ (a N : ℕ) (c C : ℝ), 0 < a → 0 < c → 0 < C →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ R : ℝ in atTop, ∀ (z : Fin 3 → ℂ) (t : ℂ),
        eval z F = 0 → c * R^a ≤ t.re → t.re ≤ C * R^a →
        (∀ G ∈ H, (R^N)⁻¹ ≤ ‖eval z G‖ ∧ ‖eval z G‖ ≤ R^N) → ∀ D ∈ S,
        1 ≤ Real.exp (K * R^a) * ‖eval (Leg.base z (Complex.exp t)) D‖ ∧
          ‖eval (Leg.base z (Complex.exp t)) D‖ ≤ Real.exp (K * R^a) := by
  obtain ⟨H,hH,hu⟩ := Leg.profiles F S
  refine ⟨H,hH,fun a N c C ha hc hC => ?_⟩
  let m : ℕ := S.sup (Leg.weight F)
  refine ⟨N+1+(m:ℝ)*C,by positivity,?_⟩
  filter_upwards [hu,exp_pole ha hc N,eventually_ge_atTop (1:ℝ)] with R hR hg h1
  intro z t hz hl hh hG D hD
  have hR0 : 0 < R := by linarith
  have ht : 0 ≤ t.re := le_trans (by positivity) hl
  have ht' : R^(2*N+2) ≤ ‖Complex.exp t‖ := by
    rw [Complex.norm_exp]
    exact hg.trans (Real.exp_le_exp.mpr hl)
  obtain ⟨hn,hb⟩ := hR N z (Complex.exp t) hz hG ht' D hD
  have hd := Leg.active_nonempty hF (hS D hD)
  specialize hb hd
  rw [Complex.norm_exp,Real.log_exp] at hb
  have hle : (Leg.weight F D:ℝ) ≤ m := by
    exact_mod_cast (Finset.le_sup (f := Leg.weight F) hD)
  have hval : (Leg.weight F D:ℝ)*t.re ≤ (m:ℝ)*C*R^a := by
    rw [mul_assoc]
    exact mul_le_mul hle hh ht (by positivity)
  have hlog : Real.log R ≤ R^a :=
    (Real.log_le_self hR0.le).trans (le_self_pow₀ h1 ha.ne')
  have hlog' := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (N:ℝ)+1)
  apply test_size (hn.mpr hd)
  rw [add_mul,abs_le]
  have hu' : 0 ≤ (Leg.weight F D:ℝ) * t.re := by positivity
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]

end Eac3.RationalFactor

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertFinitePole
import Eac3.SheetBalls
import Eac3.LegGrowth
import Eac3.RationalTests

/-!
# Leading term on the positive real ray

Evaluate x at R times a fixed nonzero complex number and t at exp R.
All nonzero coefficients have upper and lower polynomial bounds in R.
Thus the logarithm of the modulus differs from degₜ(P) times R by
at most a constant times log R.
-/

open MvPolynomial Filter Topology
noncomputable section
namespace Eac3.Inert

lemma nonzero_one_variable {p : XPoly} (hp : p ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    eval ![v] (topForm p) ≠ 0 := by
  intro h
  apply topForm_ne_zero hp
  apply MvPolynomial.funext
  intro y
  have heq : y = (y 0 / v) • ![v] := by
    funext i
    fin_cases i
    simp [div_mul_cancel₀ _ hv]
  have hh : (topForm p).IsHomogeneous p.totalDegree := homogeneousComponent_isHomogeneous _ p
  rw [heq,hh.eval_smul,h,mul_zero,map_zero]

lemma x_radial {p : XPoly} (hp : p ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    ∀ᶠ R : ℝ in atTop, R⁻¹ ≤ ‖eval ![(R:ℂ)*v] p‖ ∧
      ‖eval ![(R:ℂ)*v] p‖ ≤ R^(p.totalDegree+1) := by
  have ht : Tendsto (fun R : ℝ => ((R:ℂ)⁻¹,![v])) atTop (𝓝 (0,![v])) :=
    Sheet.inv_scale.prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (Sheet.scaled_lower (nonzero_one_variable hp hv)),
    ht.eventually (Sheet.scaled_upper p ![v]),eventually_gt_atTop (0:ℝ)] with R hl hh hR
  have hn : (R:ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hR.ne')
  specialize hl hn
  specialize hh hn
  have heq : (R:ℂ) • ![v] = ![(R:ℂ)*v] := by funext i; fin_cases i; rfl
  simp only [inv_inv,heq,Complex.norm_real,Real.norm_of_nonneg hR.le] at hl hh
  exact ⟨(inv_le_iff_one_le_mul₀ hR).mpr hl,hh⟩

lemma coeff_radial (P : TPoly) {v : ℂ} (hv : v ≠ 0) :
    ∃ N : ℕ, ∀ᶠ R : ℝ in atTop, ∀ j ∈ P.support,
      (R^N)⁻¹ ≤ ‖eval ![(R:ℂ)*v] (P.coeff j)‖ ∧ ‖eval ![(R:ℂ)*v] (P.coeff j)‖ ≤ R^N := by
  let N := P.support.sup (fun j => (P.coeff j).totalDegree) + 1
  refine ⟨N,?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr fun j hj =>
    x_radial (Polynomial.mem_support_iff.mp hj) hv,eventually_ge_atTop (1:ℝ)] with R hh hR j hj
  have h0 : 0 < R := by linarith
  have hn := le_self_pow₀ hR (by unfold N; omega : N ≠ 0)
  have hdeg := Finset.le_sup (f := fun j => (P.coeff j).totalDegree) hj
  exact ⟨((inv_le_inv₀ (by positivity) h0).mpr hn).trans (hh j hj).1,
    (hh j hj).2.trans (pow_le_pow_right₀ hR (Nat.succ_le_succ hdeg))⟩

lemma radial_growth {P : TPoly} (hp : P ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ R : ℝ in atTop,
      let z := (P.map (eval ![(R:ℂ)*v])).eval (Complex.exp R)
      z ≠ 0 ∧ |Real.log ‖z‖ - P.natDegree*R| ≤ M * Real.log R := by
  obtain ⟨N,hN⟩ := coeff_radial P hv
  refine ⟨N+1,by positivity,?_⟩
  filter_upwards [hN,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (P.support.card:ℝ),
    RationalFactor.exp_pole (a := 1) one_pos (c := 1) one_pos N] with R h hR hc ht
  have hR0 : 0 < R := by linarith
  let p := P.map (eval ![(R:ℂ)*v])
  have heq : p.support = P.support := by
    ext j
    rw [Polynomial.mem_support_iff,show p = _ from rfl,Polynomial.coeff_map]
    constructor
    · exact fun hj => Polynomial.mem_support_iff.mpr (fun h0 => hj (by rw [h0,map_zero]))
    · exact fun hj => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (h j hj).1)
  have hd : p.natDegree = P.natDegree := by rw [Leg.deg_support,heq,← Leg.deg_support]
  have hp' : p ≠ 0 := Polynomial.support_nonempty.mp (heq.symm ▸ Polynomial.support_nonempty.mpr hp)
  have ht' : R^(2*N+2) ≤ ‖Complex.exp (R:ℂ)‖ := by simpa [Complex.norm_exp] using ht
  have h' := Leg.growth hR hp' (by rwa [heq]) (fun j hj => by
    rw [show p = _ from rfl,Polynomial.coeff_map]
    exact h j (heq ▸ hj)) ht'
  rw [hd,Complex.norm_exp,Real.log_exp,Complex.ofReal_re] at h'
  exact h'

end Eac3.Inert

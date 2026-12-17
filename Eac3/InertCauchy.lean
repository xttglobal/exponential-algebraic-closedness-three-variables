/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertEliminate

/-!
# A Cauchy estimate for elimination

At one step differentiate on the half disk, paying one inverse radius
and one inverse speed of the parameter. The step costs a fixed power of
the uniform polynomial bound M, independently of the size of the sum.
-/

open MvPolynomial Metric Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 600000

variable {B : Set BasePoint} {I : Type} {U : Set ℂ} {x : ℂ → ℂ} {f : ℂ → BasePoint}
    {s : Finset I} {e : I → Exponent} {a d : I → Test} {L : Test}

def total (s : Finset I) (e : I → Exponent) (a : I → Test) (b : BasePoint) : ℂ :=
  ∑ i ∈ s, term (e i) (a i) b

lemma Sheet.analytic_total (h : Sheet B U x f) (s : Finset I) (e : I → Exponent) (a : I → Test) :
    AnalyticOnNhd ℂ (fun z => total s e a (f z)) U :=
  s.analyticOnNhd_fun_sum fun i _ => h.analytic_term (e i) (a i)

def reduced (a d : I → Test) (j i : I) := d i * a j - a i * d j

lemma remove_term [DecidableEq I] (ho : IsOpen U) (hf : Sheet B U x f)
    (hder : ∀ i ∈ s, TermDeriv B (e i) (a i) L (d i))
    {j : I} (hj : j ∈ s) {z : ℂ} (hz : z ∈ U) :
    deriv x z * total (s.erase j) e (reduced a d j) (f z) =
      eval (f z) (a j) * (eval (f z) L * deriv (fun w => total s e a (f w)) z) -
        (deriv x z * eval (f z) (d j)) * total s e a (f z) := by
  unfold total
  rw [Finset.sum_erase_eq_sub hj,show term (e j) (reduced a d j j) (f z) = 0 by
    simp [reduced,term,mul_comm],sub_zero]
  rw [deriv_fun_sum (A := fun i w => term (e i) (a i) (f w))
    (fun i _ => (hf.analytic_term _ _ z hz).differentiableAt)]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hder i hi ho hf z hz]
  simp only [term,reduced,map_sub,map_mul]
  ring

lemma cauchy_half {M A r : ℝ} {c z : ℂ} {H : ℂ → ℂ}
    (hr : 0 < r) (hm : 1 ≤ M*r) (hA : 0 ≤ A)
    (hH : AnalyticOnNhd ℂ H (ball c r)) (hu : ∀ w ∈ ball c r, ‖H w‖ ≤ A)
    (hz : z ∈ ball c (r/2)) : ‖deriv H z‖ ≤ 4*M*A := by
  have hs : ball z (r/2) ⊆ ball c r := ball_subset_ball' (by linarith [mem_ball.mp hz])
  have hz' := hs (mem_ball_self (half_pos hr))
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball
    (hH.differentiableOn.mono hs) (R₂ := 2*A) (by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hu w (hs hw),hu z hz'])) (half_pos hr)
  refine h.trans ((div_le_iff₀ (half_pos hr)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_right hm hA]

lemma removal_cost {M A : ℝ} (hm : 2 ≤ M) (hA : 0 ≤ A)
    {u v n l w h g : ℂ} (hu : 1 ≤ M*‖u‖) (hn : ‖n‖ ≤ M) (hl : ‖l‖ ≤ M)
    (hw : ‖w‖ ≤ 4*M*A) (hh : ‖h‖ ≤ M^2) (hg : ‖g‖ ≤ A)
    (heq : u*v = n*(l*w)-h*g) : ‖v‖ ≤ M^7*A := by
  have hm' : 0 < M := by linarith
  have h1 : 1 ≤ M := by linarith
  calc
    _ ≤ M * ‖u*v‖ := by
      rw [norm_mul,← mul_assoc]
      exact le_mul_of_one_le_left (norm_nonneg _) hu
    _ ≤ M * (M*(M*(4*M*A)) + M^2*A) := by
      rw [heq]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hm'.le
      simp only [norm_mul]
      gcongr
    _ = (4*M^4 + M^3) * A := by ring
    _ ≤ M^7 * A := by
      have h₂ := pow_le_pow_right₀ h1 (show 3 ≤ 4 by decide)
      have h₃ : 5 ≤ M^3 := le_trans (by norm_num : (5:ℝ) ≤ 2^3)
        (pow_le_pow_left₀ (by norm_num) hm 3)
      have h₄ := mul_le_mul_of_nonneg_right h₃ (pow_nonneg hm'.le 4)
      apply mul_le_mul_of_nonneg_right _ hA
      nlinarith

def Controlled (B : Set BasePoint) (M : ℝ) (b : BasePoint) (p : Test) : Prop :=
  ‖eval b p‖ ≤ M ∧ (p ∉ vanishingIdeal ℂ B → 1 ≤ M * ‖eval b p‖)

lemma Controlled.mono {M M' : ℝ} {b : BasePoint} {p : Test} (h : Controlled B M b p)
    (hm : M ≤ M') : Controlled B M' b p :=
  ⟨h.1.trans hm,fun hn => (h.2 hn).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))⟩

lemma remove_bound [DecidableEq I] {M A r : ℝ} {c : ℂ}
    (hf : Sheet B (ball c r) x f)
    (hder : ∀ i ∈ s, TermDeriv B (e i) (a i) L (d i)) {j : I} (hj : j ∈ s)
    (hr : 0 < r) (hm : 2 ≤ M) (hMr : 1 ≤ M*r) (hA : 0 ≤ A)
    (hu : ∀ w ∈ ball c r, ‖total s e a (f w)‖ ≤ A)
    (hx : ∀ z ∈ ball c r, 1 ≤ M * ‖deriv x z‖ ∧ ‖deriv x z‖ ≤ M)
    (hctrl : ∀ z ∈ ball c r, ∀ p ∈ ({a j,d j,L} : Finset Test), Controlled B M (f z) p)
    (z : ℂ) (hz : z ∈ ball c (r/2)) : ‖total (s.erase j) e (reduced a d j) (f z)‖ ≤ M^7*A := by
  have hz' : z ∈ ball c r := ball_subset_ball (by linarith : r/2 ≤ r) hz
  refine removal_cost hm hA (hx z hz').1 (hctrl z hz' (a j) (by simp)).1
    (hctrl z hz' L (by simp)).1 (cauchy_half hr hMr hA (hf.analytic_total s e a) hu hz)
    ?_ (hu z hz') (remove_term isOpen_ball hf hder hj hz')
  rw [norm_mul,pow_two]
  exact mul_le_mul (hx z hz').2 (hctrl z hz' (d j) (by simp)).1 (norm_nonneg _) (by linarith)

end Eac3.Inert

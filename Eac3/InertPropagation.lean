/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertRecurrence
import Eac3.InertUniform
import Eac3.InertSector

/-!
# A uniform polynomial bound along a subsequence of each path

Every sheet at the next radius lifts backwards to the preceding centre.
The disk estimate therefore propagates a bound on the entire fibre,
without any choice of a global labelling of the sheets.
-/

open Filter Metric MvPolynomial Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 950000

variable {B : Set BasePoint} {x : ℂ → ℂ} {I : Type} {e : I → Exponent}

lemma PathType.polynomial (hx : PathType x) (P : XTPoly) (hP : P ≠ 0) :
    Moderate (fun z => eval (expPair (x z)) P) := by
  rcases hx with h|h|⟨x₀,rfl⟩
  · exact at_infinity hP (.inl h)
  · exact at_infinity hP (.inr h)
  exact at_finite_point hP x₀

lemma PathType.nonzero (hx : PathType x) {P : XTPoly} (hP : P ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ ball (R:ℂ) (R/2), eval (expPair (x z)) P ≠ 0 := by
  obtain ⟨_,_,h⟩ := hx.polynomial P hP
  exact eventually_sweep.mp (h.mono fun _ hp => hp.1)

lemma PathType.central (hx : PathType x) {P : XTPoly} (hP : P ≠ 0) :
    ∀ᶠ R : ℝ in atTop, eval (expPair (x R)) P ≠ 0 := by
  filter_upwards [hx.nonzero hP,eventually_gt_atTop (0:ℝ)] with R h hR
  exact h _ (mem_ball_self (half_pos hR))

lemma PathType.controls (hx : PathType x) (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) (T : Finset Test) (m : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R : ℝ in atTop,
      m ≤ Real.exp (C*R) ∧ ∀ z ∈ ball (R:ℂ) (R/2), Speed (Real.exp (C*R)) x z ∧
      ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), xt b = expPair (x z) →
        ∀ G ∈ T, Controlled B (Real.exp (C*R)) b G := by
  obtain ⟨C,hC,hc⟩ := uniform_tests hx.polynomial hp hd he T
  obtain ⟨D,hD,hd'⟩ := hx.derivative.bounds
  let E := max C D
  have hE : 1 ≤ E := hC.trans (le_max_left _ _)
  refine ⟨E,hE,?_⟩
  filter_upwards [eventually_sweep.mp hc,eventually_sweep.mp hd',
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop m] with R h₁ h₂ hR hm
  have hr : 0 ≤ R := by linarith
  refine ⟨by nlinarith [Real.add_one_le_exp (E*R)],fun z hz => ⟨?_,?_⟩⟩
  · exact Speed.mono (M := Real.exp (D*R)) (h₂ z hz)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hr))
  · intro b hb hx' G hG
    exact (h₁ z hz G hG b hb hx').mono
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hr))

def FibreBound (B : Set BasePoint) (x : ℂ → ℂ) (e : I → Exponent) (R D : ℝ) : Prop :=
  ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), xt b = expPair (x R) → Differences e b D

lemma fibre_mono (R D E : ℝ) (h : D ≤ E) (hf : FibreBound B x e R D) :
    FibreBound B x e R E :=
  fun b hb hx i j => (hf b hb hx i j).trans h

lemma next_dist {R : ℝ} (hR : 0 ≤ R) :
    dist (((17/16*R : ℝ) : ℂ)) (R:ℂ) = (R/2)/8 := by
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  ring

lemma first_eq {b : BasePoint} {v : ℂ} (h : xt b = expPair v) :
    firstChar b = Complex.exp (addCoords b 0) := by
  have h₁ : addCoords b 0 = v := congrFun h 0
  rw [h₁]
  exact congrFun h 1

theorem propagate [Fintype I] [Nonempty I] {a : I → Test} (hx : PathType x)
    (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c)
    (hinj : Function.Injective e) (hcoeff : ∀ i, a i ∉ vanishingIdeal ℂ B)
    {G : Test} (hG : G ∉ vanishingIdeal ℂ B)
    (hz : ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), eval b G ≠ 0 →
      firstChar b = Complex.exp (addCoords b 0) → total Finset.univ e a b ≠ 0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∃ N : ℕ, ∃ᶠ R in atTop, FibreBound B x e R (A*R^N) := by
  obtain ⟨T,C,hC,hdisk⟩ := disk_estimate hp hd he ha ht hinj hcoeff
  obtain ⟨K,hK,hctrl⟩ := hx.controls hp hd he T (Fintype.card I)
  obtain ⟨P,hP,havoid⟩ := xt_exclude hp hd he hG
  obtain ⟨D,hD,hfin,hlift⟩ := xt_sheets hp hd he
  apply polynomial_subsequence (FibreBound B x e) fibre_mono (L := 36*C*(1+K))
  · filter_upwards [hx.central hD] with R h
    obtain ⟨M,hM⟩ := finite_differences e (hfin _ h).1
    exact ⟨M,fun b hb h' => hM b ⟨hb,h'⟩⟩
  filter_upwards [hx.nonzero hD,hx.nonzero hP,hctrl,eventually_ge_atTop (4:ℝ)]
    with R hreg hP' hctl hR M hM
  intro b hb hb'
  let R' : ℂ := ((17/16*R:ℝ) : ℂ)
  have hr' : dist R' (R:ℂ) = (R/2)/8 := next_dist (by linarith)
  have hR' : R' ∈ ball (R:ℂ) (R/2) := mem_ball.mpr (by linarith)
  have hfull : AnalyticOnNhd ℂ (fun z => expPair (x z)) (ball (R:ℂ) (R/2)) :=
    fun z hz => (analytic_expPair _ (mem_univ _)).comp (hx.analytic z hz)
  obtain ⟨f,hf,hfr,hfx⟩ := hlift _ isOpen_ball (convex_ball _ _) _ hfull hreg
    R' hR' b hb hb'
  have hs : Sheet B (ball (R:ℂ) (R/2)) x f := ⟨hx.analytic,hf,hfx⟩
  have hc := hfx _ (mem_ball_self (by linarith))
  have hest := hdisk hs (by linarith) (exp_bound_large hK (by linarith)) hctl.1
    (fun z hz => (hctl.2 z hz).1)
    (fun z hz => (hctl.2 z hz).2 (f z) (hfx z hz).1 (hfx z hz).2)
    (fun z hw => hz (f z) (hfx z hw).1
      (havoid _ (hfx z hw).1 (by rw [(hfx z hw).2]; exact hP' z hw)) (first_eq (hfx z hw).2))
    (hM _ hc.1 hc.2) R' hr'.le
  rw [hfr,Real.log_exp] at hest
  intro i j
  exact (hest i j).trans (by
    nlinarith [mul_le_mul_of_nonneg_left
      (show 1 ≤ R by linarith) (by linarith : 0 ≤ C)])

end Eac3.Inert

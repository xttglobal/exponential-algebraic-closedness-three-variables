/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetPeriod
import Eac3.SheetBalls

/-!
# A convergent sheet on a punctured disk times a ball

Lift a root in the chosen disk to the logarithmic cover and make the
finite power substitution supplied by the period of its continuation.
The normalized root stays bounded independently of both parameters.
-/

open Set MvPolynomial Filter Topology Metric

noncomputable section

namespace Eac3.Sheet

variable {n : ℕ} {δ r : ℝ} {w : ℂ} {b : Fin n → ℂ}
  {F : MvPolynomial (Fin (n+1)) ℂ} {D : MvPolynomial (Fin n) ℂ}

lemma exp_convex (hδ : 0 < δ) : Convex ℝ {z : ℂ | ‖Complex.exp z‖ < δ} := by
  simp only [Complex.norm_exp, ← Real.lt_log_iff_exp_lt hδ]
  exact convex_halfSpace_lt Complex.reLm.isLinear _

set_option maxHeartbeats 700000 in
lemma ramify (hD : Simple (finSuccEquiv ℂ n F) {y | eval y D ≠ 0}) (hδ : 0 < δ)
    (h : ∀ t : ℂ, ‖t‖ < δ → t ≠ 0 → ∀ y ∈ ball b δ,
      eval (t⁻¹ • y) D ≠ 0 ∧ (∃ x ∈ ball w r, slice F (t,y) x = 0) ∧
      ∀ x, dist x w = r → slice F (t,y) x ≠ 0) :
    ∃ (e : ℕ) (H : ℂ × (Fin n → ℂ) → ℂ), 0 < e ∧
      ∀ᶠ p : ℂ × (Fin n → ℂ) in 𝓝 (0,b), p.1 ≠ 0 →
        AnalyticAt ℂ H p ∧ H p ∈ ball w r ∧ slice F (p.1^e,p.2) (H p) = 0 := by
  let W := {z : ℂ | ‖Complex.exp z‖ < δ} ×ˢ ball b δ
  let t : ℂ × (Fin n → ℂ) → ℂ := fun p => Complex.exp p.1
  let φ : ℂ × (Fin n → ℂ) → Fin n → ℂ := fun p => (t p)⁻¹ • p.2
  have ho : IsOpen W := (isOpen_lt Complex.continuous_exp.norm continuous_const).prod isOpen_ball
  have hc : Convex ℝ W := (exp_convex hδ).prod (convex_ball _ _)
  have hne : W.Nonempty := by
    refine ⟨(↑(Real.log δ - 1),b),?_,mem_ball_self hδ⟩
    simp only [mem_ofPred, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hδ, Complex.ofReal_re]
    linarith
  have ht : AnalyticOnNhd ℂ t W := fun _ _ => analyticAt_fst.cexp
  have ht0 (p) : t p ≠ 0 := Complex.exp_ne_zero _
  have hw (j : ℤ) : MapsTo (shift j) W W := by
    rintro p ⟨hp,hy⟩
    exact ⟨by simpa only [shift,mem_ofPred,Complex.exp_periodic.int_mul j p.1] using hp,hy⟩
  have hφ : AnalyticOnNhd ℂ φ W :=
    fun p hp => ((ht p hp).inv (ht0 p)).smul analyticAt_snd
  have hm : MapsTo φ W {y | eval y D ≠ 0} :=
    fun p hp => (h (t p) hp.1 (ht0 p) _ hp.2).1
  have hper (j : ℤ) (p) : φ (shift j p) = φ p := by
    simp only [φ,t,shift,Complex.exp_periodic.int_mul j p.1]
  obtain ⟨f,hf,hr⟩ := lift_scaled hD ho hc hne ht (v := Prod.snd)
    (fun _ _ => analyticAt_snd) (fun p hp => ⟨ht0 p,h (t p) hp.1 (ht0 p) _ hp.2⟩)
  let g := fun p => (t p)⁻¹ * f p
  have hg : AnalyticOnNhd ℂ g W := fun p hp => ((ht p hp).inv (ht0 p)).mul (hf p hp)
  have hgr (p) (hp : p ∈ W) : ((finSuccEquiv ℂ n F).map (eval (φ p))).eval (g p) = 0 := by
    have he := (hr p hp).2
    rw [slice_eval (ht0 p),smul_cons] at he
    rw [eval_first]
    exact he
  obtain ⟨e,he,hper'⟩ := finite_period hD ho hc.isPreconnected hne hw hm hφ hper hg hgr
  let J := fun p : ℂ × (Fin n → ℂ) => ((e : ℂ) * Complex.log p.1,p.2)
  let H := fun p => p.1 ^ e * g (J p)
  refine ⟨e,H,he,?_⟩
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, ‖z^e‖ < δ :=
    (continuousAt_id.pow e).norm.eventually (gt_mem_nhds (by simpa [zero_pow he.ne'] using hδ))
  have h2 : ∀ᶠ y in 𝓝 b, y ∈ ball b δ := ball_mem_nhds _ hδ
  filter_upwards [h1.prodMk_nhds h2] with p hp hp0
  have htJ : t (J p) = p.1^e := by
    simp only [t,J,Complex.exp_nat_mul,Complex.exp_log hp0]
  have hJ : J p ∈ W := ⟨show ‖t (J p)‖ < δ by rw [htJ]; exact hp.1,hp.2⟩
  have hH : H p = f (J p) := by
    unfold H g
    rw [← htJ,mul_inv_cancel_left₀ (ht0 _)]
  refine ⟨(analyticAt_fst.pow _).mul (descend_period ho hg hper' hp0 hJ),?_⟩
  rw [hH,← htJ]
  exact hr _ hJ

end Eac3.Sheet

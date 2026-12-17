/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ProjectionStatements

/-!
# A contraction on a cone

Bounds on the real parts of logarithms give derivative estimates by
Carathéodory's inequality. On balls about the dyadic multiples of a period,
the fixed points of the translated logarithm give unboundedly many solutions.
-/

open MvPolynomial Metric Set Filter Topology

namespace Eac3

/-! ### Carathéodory's inequality and the derivative bound -/

/-- **Carathéodory's inequality** (via Schwarz's lemma applied to `f / (c − f)`, `c = 2(A + 1)`): `f` holomorphic on
`|t| < r`, `f(0) = 0`, `Re f ≤ A` there: `|f'(0)| ≤ 2 (A + 1) / r`. -/
lemma caratheodory {f : ℂ → ℂ} {d : ℂ} {r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (hd : DifferentiableOn ℂ f (ball 0 r)) (hf' : HasDerivAt f d 0) (h0 : f 0 = 0)
    (hre : ∀ t ∈ ball (0 : ℂ) r, (f t).re ≤ A) : ‖d‖ ≤ 2 * (A + 1) / r := by
  have hB : (0 : ℝ) < 2 * (A + 1) := by linarith
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((2 * (A + 1) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hden : ∀ t ∈ ball (0 : ℂ) r, c - f t ≠ 0 := by
    intro t ht h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.zero_re, hc, Complex.ofReal_re] at this
    linarith [hre t ht]
  have hhd : DifferentiableOn ℂ (fun t => f t / (c - f t)) (ball 0 r) :=
    hd.div ((differentiableOn_const c).sub hd) hden
  have hmaps : MapsTo (fun t => f t / (c - f t)) (ball 0 r)
      (closedBall ((fun t => f t / (c - f t)) 0) 1) := by
    intro t ht
    simp only [h0, zero_div, mem_closedBall, dist_zero_right, norm_div]
    rw [div_le_one (norm_pos_iff.mpr (hden t ht))]
    have hre' := hre t ht
    have key : Complex.normSq (f t) ≤ Complex.normSq (c - f t) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, hc, Complex.ofReal_re,
        Complex.ofReal_im]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ A + 1) (by linarith : (0 : ℝ) ≤ A + 1 - (f t).re)]
    rw [Complex.norm_def, Complex.norm_def]
    exact Real.sqrt_le_sqrt key
  have hs := Complex.norm_deriv_le_div_of_mapsTo_ball hhd hmaps hr
  have hc0 : c - f 0 ≠ 0 := hden 0 (mem_ball_self hr)
  have hq := hf'.div ((hasDerivAt_const (0 : ℂ) c).sub hf') hc0
  have hdv : deriv (fun t => f t / (c - f t)) 0 = (d * (c - f 0) - f 0 * (0 - d)) / (c - f 0) ^ 2 :=
    hq.deriv
  rw [hdv, h0] at hs
  have hcne : c ≠ 0 := by rw [h0, sub_zero] at hc0; exact hc0
  have heq : (d * (c - 0) - 0 * (0 - d)) / (c - 0) ^ 2 = d / c := by
    rw [sub_zero, zero_mul, sub_zero, pow_two, mul_div_mul_right _ _ hcne]
  rw [heq, norm_div, hc, Complex.norm_real, Real.norm_of_nonneg hB.le, div_le_div_iff₀ hB hr] at hs
  rw [le_div_iff₀ hr]
  linarith

/-- A derivative bound from the real part alone: `G` holomorphic on `B(w, r)` with
`|Re G_i| ≤ Q` there gives `‖dG(w)‖ ≤ 2 (2Q + 1) / r` (Carathéodory along each complex line through `w`). -/
lemma fderiv_norm_le {n : ℕ} {G : (Fin n → ℂ) → (Fin n → ℂ)} {w : Fin n → ℂ} {r Q : ℝ} (hr : 0 < r)
    (hQ : 0 ≤ Q) (hd : ∀ z ∈ ball w r, DifferentiableAt ℂ G z)
    (hre : ∀ z ∈ ball w r, ∀ i, |(G z i).re| ≤ Q) : ‖fderiv ℂ G w‖ ≤ 2 * (2 * Q + 1) / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have hr' : 0 < r / ‖u‖ := div_pos hr hnu
  have hball : ∀ t ∈ ball (0 : ℂ) (r / ‖u‖), w + t • u ∈ ball w r := by
    intro t ht
    rw [mem_ball, dist_zero_right] at ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖u‖ < r / ‖u‖ * ‖u‖ := mul_lt_mul_of_pos_right ht hnu
      _ = r := div_mul_cancel₀ r hnu.ne'
  have hline : ∀ t : ℂ, HasDerivAt (fun s : ℂ => w + s • u) u t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const u).const_add w
  have hcomp : ∀ t ∈ ball (0 : ℂ) (r / ‖u‖),
      HasDerivAt (fun s : ℂ => G (w + s • u) i - G w i) (fderiv ℂ G (w + t • u) u i) t := by
    intro t ht
    have hG := (hd _ (hball t ht)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℂ => G (w + s • u)) (fderiv ℂ G (w + t • u) u) t :=
      hG.comp_hasDerivAt t (hline t)
    exact (hasDerivAt_pi.mp h1 i).sub_const (G w i)
  have hdiff : DifferentiableOn ℂ (fun s : ℂ => G (w + s • u) i - G w i) (ball 0 (r / ‖u‖)) :=
    fun t ht => (hcomp t ht).differentiableAt.differentiableWithinAt
  have h0 := hcomp 0 (mem_ball_self hr')
  simp only [zero_smul, add_zero] at h0
  have hc := caratheodory hr' (by positivity : (0 : ℝ) ≤ 2 * Q) hdiff h0 (by simp) (by
    intro t ht
    simp only [Complex.sub_re]
    have h1 := abs_le.mp (hre _ (hball t ht) i)
    have h2 := abs_le.mp (hre w (mem_ball_self hr) i)
    linarith [h1.1, h1.2, h2.1, h2.2])
  calc ‖fderiv ℂ G w u i‖ ≤ 2 * (2 * Q + 1) / (r / ‖u‖) := hc
    _ = 2 * (2 * Q + 1) / r * ‖u‖ := by field_simp

/-! ### The cone and the logarithms -/

/-- A lattice vector
`a ∈ (2πiℤ)ⁿ` with `‖a‖ ≥ 1`, a cone `⋃_{s ≥ 1} B̄(s a, γ s) ⊆ U`, a map `G` holomorphic on `U` with
`(z, e^{G(z)}) ∈ V` and `R(z) ≠ 0` on `U`, and `|Re G_i| ≤ q (1 + log s)` on `B̄(s a, γ s)`. -/
structure ConeData {n : ℕ} (V : Set (Pt n)) (R : MvPolynomial (Fin n) ℂ) where
  a : Fin n → ℂ
  ha : ∀ k, ∃ t : ℤ, a k = t * (2 * Real.pi * Complex.I)
  ha1 : 1 ≤ ‖a‖
  γ : ℝ
  hγ : 0 < γ
  hγ1 : γ ≤ 1
  q : ℝ
  hq : 0 ≤ q
  U : Set (Fin n → ℂ)
  G : (Fin n → ℂ) → (Fin n → ℂ)
  hd : ∀ z ∈ U, DifferentiableAt ℂ G z
  hcone : ∀ s : ℝ, 1 ≤ s → closedBall ((s : ℂ) • a) (γ * s) ⊆ U
  hsec : ∀ z ∈ U, mk z (cexp (G z)) ∈ V ∧ eval z R ≠ 0
  hre : ∀ s : ℝ, 1 ≤ s → ∀ z ∈ closedBall ((s : ℂ) • a) (γ * s), ∀ i, |(G z i).re| ≤ q * (1 + Real.log s)

/-- Existence of a logarithmic section with bounds on a cone avoiding the zero set of `R`. -/
def DominantCone (n : ℕ) : Prop :=
  ∀ V : Set (Pt n), IsClosedG V → IsIrred V → dim V = (n : WithBot ℕ∞) →
    vanishingIdeal ℂ (zc '' V) = ⊥ → ∀ R : MvPolynomial (Fin n) ℂ, R ≠ 0 → Nonempty (ConeData V R)

namespace ConeData

variable {n : ℕ} {V : Set (Pt n)} {R : MvPolynomial (Fin n) ℂ} (D : ConeData V R)

/-- The lattice points `λ_j = 2^j a`. -/
noncomputable def lam (j : ℕ) : Fin n → ℂ := (((2 : ℝ) ^ j : ℝ) : ℂ) • D.a

/-- The increment bound of one dyadic step. -/
noncomputable def inc (m : ℕ) : ℝ := 4 * ‖D.a‖ * (2 * D.q * (1 + m * Real.log 2) + 1) / D.γ

/-- `‖dG(w)‖ ≤ 4 (2q (1 + log s) + 1) / (γ s)` on `B̄(s a, γ s / 2)`. -/
lemma dbound (s : ℝ) (hs : 1 ≤ s) (w : Fin n → ℂ) (hw : w ∈ closedBall ((s : ℂ) • D.a) (D.γ * s / 2)) :
    ‖fderiv ℂ D.G w‖ ≤ 4 * (2 * D.q * (1 + Real.log s) + 1) / (D.γ * s) := by
  have hγ := D.hγ
  have hs0 : 0 < s := by linarith
  have hr : 0 < D.γ * s / 2 := by positivity
  have hsub : ball w (D.γ * s / 2) ⊆ closedBall ((s : ℂ) • D.a) (D.γ * s) := by
    intro z hz
    rw [mem_closedBall] at hw ⊢
    rw [mem_ball] at hz
    calc dist z ((s : ℂ) • D.a) ≤ dist z w + dist w ((s : ℂ) • D.a) := dist_triangle _ _ _
      _ ≤ D.γ * s / 2 + D.γ * s / 2 := add_le_add hz.le hw
      _ = D.γ * s := by ring
  have hQ : 0 ≤ D.q * (1 + Real.log s) := mul_nonneg D.hq (by linarith [Real.log_nonneg hs])
  have h := fderiv_norm_le hr hQ (fun z hz => D.hd z (D.hcone s hs (hsub hz)))
    (fun z hz => D.hre s hs z (hsub hz))
  calc ‖fderiv ℂ D.G w‖ ≤ 2 * (2 * (D.q * (1 + Real.log s)) + 1) / (D.γ * s / 2) := h
    _ = 4 * (2 * D.q * (1 + Real.log s) + 1) / (D.γ * s) := by
      field_simp
      ring

/-- One dyadic step: `‖G(λ_{j+1}) − G(λ_j)‖ ≤ inc (j + 1)` (mean value along the ray). -/
lemma step (j : ℕ) : ‖D.G (D.lam (j + 1)) - D.G (D.lam j)‖ ≤ D.inc (j + 1) := by
  have hγ := D.hγ
  have hq := D.hq
  have hs0 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hs01 : (2 : ℝ) ^ j ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)
  have hderiv : ∀ t ∈ Icc ((2 : ℝ) ^ j) (2 ^ (j + 1)),
      HasDerivWithinAt (fun t : ℝ => D.G ((t : ℂ) • D.a)) (fderiv ℂ D.G ((t : ℂ) • D.a) D.a)
        (Icc ((2 : ℝ) ^ j) (2 ^ (j + 1))) t := by
    intro t ht
    have ht1 : 1 ≤ t := hs0.trans ht.1
    have hmem : (t : ℂ) • D.a ∈ D.U :=
      D.hcone t ht1 (mem_closedBall_self (by positivity))
    have hG := (D.hd _ hmem).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (t : ℂ) • D.a) D.a t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).smul_const D.a
    exact ((hG.restrictScalars ℝ).comp_hasDerivAt t hline).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico ((2 : ℝ) ^ j) (2 ^ (j + 1)), ‖fderiv ℂ D.G ((t : ℂ) • D.a) D.a‖ ≤
      4 * (2 * D.q * (1 + Real.log (2 ^ (j + 1))) + 1) / (D.γ * 2 ^ j) * ‖D.a‖ := by
    intro t ht
    have ht1 : 1 ≤ t := hs0.trans ht.1
    have htpos : 0 < t := by linarith
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (D.dbound t ht1 _ (mem_closedBall_self (by positivity))).trans ?_
    have hlog : Real.log t ≤ Real.log (2 ^ (j + 1)) := Real.log_le_log htpos ht.2.le
    have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 * D.q * (1 + Real.log t) + 1 ≤ 2 * D.q * (1 + Real.log (2 ^ (j + 1))) + 1 := by
      nlinarith
    have h2 : D.γ * 2 ^ j ≤ D.γ * t := mul_le_mul_of_nonneg_left ht.1 hγ.le
    have h3 : 0 ≤ 2 * D.q * (1 + Real.log t) + 1 := by positivity
    nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith)]
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (2 ^ (j + 1)) ⟨hs01, le_rfl⟩
  have hlam : ∀ i : ℕ, D.lam i = (((2 : ℝ) ^ i : ℝ) : ℂ) • D.a := fun _ => rfl
  rw [hlam, hlam]
  refine hm.trans (le_of_eq ?_)
  rw [Real.log_pow, ConeData.inc, pow_succ]
  push_cast
  field_simp
  ring

lemma inc_nonneg (m : ℕ) : 0 ≤ D.inc m := by
  have hγ := D.hγ
  have hq := D.hq
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ConeData.inc
  positivity

lemma inc_mono (m : ℕ) : D.inc m ≤ D.inc (m + 1) := by
  have hγ := D.hγ
  have hq := D.hq
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ConeData.inc
  rw [div_le_div_iff_of_pos_right hγ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  push_cast
  nlinarith

/-- `‖G(λ_j)‖ ≤ ‖G(a)‖ + j · inc j`, so `O(j²) = O((log |λ_j|)²)`. -/
lemma growth (j : ℕ) : ‖D.G (D.lam j)‖ ≤ ‖D.G D.a‖ + j * D.inc j := by
  induction j with
  | zero => simp [ConeData.lam]
  | succ j ih =>
    have hst := D.step j
    have hmono := D.inc_mono j
    have hinc0 := D.inc_nonneg j
    have h3 := norm_sub_norm_le (D.G (D.lam (j + 1))) (D.G (D.lam j))
    push_cast
    nlinarith

end ConeData

/-- `c₀ + c₁ j + c₂ j² ≤ ε 2^j` for all large `j`. -/
lemma poly_le_pow (c0 c1 c2 ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, c0 + c1 * j + c2 * (j : ℝ) ^ 2 ≤ ε * 2 ^ j := by
  have h : Tendsto (fun j : ℕ => (c0 + c1 * j + c2 * (j : ℝ) ^ 2) / 2 ^ j) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have h2 := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
    have := ((h0.const_mul c0).add (h1.const_mul c1)).add (h2.const_mul c2)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun j => ?_
    ring
  filter_upwards [(tendsto_order.1 h).2 ε hε] with j hj
  rw [div_lt_iff₀ (by positivity)] at hj
  linarith

namespace ConeData

variable {n : ℕ} {V : Set (Pt n)} {R : MvPolynomial (Fin n) ℂ} (D : ConeData V R)

/-- For `j` large, `z ↦ λ_j + G(z)` is a `1/2`-contraction of `B̄(λ_j, ρ_j)`; its fixed point `z*` is an
exponential point of `V` with `R(z*) ≠ 0` and `|z*| ≥ 2^j / 2`. -/
lemma fixed (j : ℕ) (h1 : (2 * ‖D.G D.a‖ + 1) * D.γ + 8 * ‖D.a‖ * (2 * D.q + 1) * j +
      16 * ‖D.a‖ * D.q * Real.log 2 * (j : ℝ) ^ 2 ≤ D.γ ^ 2 / 2 * 2 ^ j)
    (h2 : 8 * (2 * D.q + 1) + 16 * D.q * Real.log 2 * j + 0 * (j : ℝ) ^ 2 ≤ D.γ * 2 ^ j) :
    ∃ z, (ExpPt V z ∧ eval z R ≠ 0) ∧ (2 : ℝ) ^ j / 2 ≤ ‖z‖ := by
  have hγ := D.hγ
  have hγ1 := D.hγ1
  have hq := D.hq
  have ha1 := D.ha1
  have hs1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hspos : (0 : ℝ) < 2 ^ j := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * (‖D.G D.a‖ + j * D.inc j) + 1 := ⟨_, rfl⟩
  have hγinc : D.γ * D.inc j = 4 * ‖D.a‖ * (2 * D.q * (1 + j * Real.log 2) + 1) := by
    unfold ConeData.inc; field_simp
  have hρle : ρ ≤ D.γ * 2 ^ j / 2 := by
    have hγρ : D.γ * ρ = (2 * ‖D.G D.a‖ + 1) * D.γ + 8 * ‖D.a‖ * (2 * D.q + 1) * j +
        16 * ‖D.a‖ * D.q * Real.log 2 * (j : ℝ) ^ 2 := by
      rw [hρ]; linear_combination (2 * (j : ℝ)) * hγinc
    have : D.γ * ρ ≤ D.γ * (D.γ * 2 ^ j / 2) := by rw [hγρ]; nlinarith
    exact le_of_mul_le_mul_left this hγ
  have hDd : 4 * (2 * D.q * (1 + Real.log (2 ^ j)) + 1) / (D.γ * 2 ^ j) ≤ 1 / 2 := by
    rw [Real.log_pow, div_le_iff₀ (by positivity)]
    linarith
  have hGl : ‖D.G (D.lam j)‖ ≤ ρ / 2 := by have := D.growth j; rw [hρ]; linarith
  have hρ0 : 0 ≤ ρ := by have := norm_nonneg (D.G (D.lam j)); linarith
  have hBsub : ∀ z ∈ closedBall (D.lam j) ρ,
      z ∈ closedBall ((((2 : ℝ) ^ j : ℝ) : ℂ) • D.a) (D.γ * 2 ^ j / 2) := by
    intro z hz
    rw [mem_closedBall] at hz ⊢
    exact hz.trans hρle
  have hU : ∀ z ∈ closedBall (D.lam j) ρ, z ∈ D.U := fun z hz =>
    D.hcone _ hs1 (closedBall_subset_closedBall (by linarith) (hBsub z hz))
  have hderb : ∀ z ∈ closedBall (D.lam j) ρ, ‖fderiv ℂ D.G z‖ ≤ 1 / 2 :=
    fun z hz => (D.dbound _ hs1 z (hBsub z hz)).trans hDd
  have hlip : ∀ x ∈ closedBall (D.lam j) ρ, ∀ y ∈ closedBall (D.lam j) ρ,
      ‖D.G x - D.G y‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy =>
    (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le (fun z hz => D.hd z (hU z hz)) hderb hy hx
  have hmaps : MapsTo (fun z => D.lam j + D.G z) (closedBall (D.lam j) ρ) (closedBall (D.lam j) ρ) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have h4 := hlip z hz (D.lam j) (mem_closedBall_self hρ0)
    rw [mem_closedBall, dist_eq_norm] at hz
    have h5 := norm_sub_norm_le (D.G z) (D.G (D.lam j))
    linarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict _ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm, add_sub_add_left_eq_sub]
    have := hlip x x.2 y y.2
    push_cast
    linarith
  obtain ⟨z, hz, hfz, -, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hmaps hcontr
    (mem_closedBall_self hρ0) (edist_ne_top _ _)
  have hz' : D.lam j + D.G z = z := hfz
  have hexp : cexp z = cexp (D.G z) := by
    funext k
    simp only [cexp]
    calc Complex.exp (z k) = Complex.exp ((D.lam j + D.G z) k) := by rw [hz']
      _ = Complex.exp (D.G z k) := by
        obtain ⟨t, ht⟩ := D.ha k
        have hl : (D.lam j + D.G z) k = (((2 ^ j * t : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) + D.G z k := by
          simp only [Pi.add_apply, ConeData.lam, Pi.smul_apply, smul_eq_mul, ht]
          push_cast; ring
        rw [hl, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  refine ⟨z, ⟨?_, (D.hsec z (hU z hz)).2⟩, ?_⟩
  · show Eac3.mk z (cexp z) ∈ V
    rw [hexp]; exact (D.hsec z (hU z hz)).1
  · have hnl : ‖D.lam j‖ = 2 ^ j * ‖D.a‖ := by
      simp only [ConeData.lam, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hspos]
    have h6 := norm_sub_norm_le (D.lam j) z
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [norm_sub_rev] at h6
    nlinarith [mul_le_mul_of_nonneg_left ha1 hspos.le]

/-- Infinitely many exponential points with `R ≠ 0`. -/
theorem infinite (D : ConeData V R) : {z | ExpPt V z ∧ eval z R ≠ 0}.Infinite := by
  have hγ := D.hγ
  have hq := D.hq
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ev1 := poly_le_pow ((2 * ‖D.G D.a‖ + 1) * D.γ) (8 * ‖D.a‖ * (2 * D.q + 1))
    (16 * ‖D.a‖ * D.q * Real.log 2) (D.γ ^ 2 / 2) (by positivity)
  have ev2 := poly_le_pow (8 * (2 * D.q + 1)) (16 * D.q * Real.log 2) 0 D.γ hγ
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (ev1.and ev2)
  intro hfin
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hfin.isBounded
  obtain ⟨j0, hj0⟩ := pow_unbounded_of_one_lt (2 * M) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨h1, h2⟩ := hJ (max J j0) (le_max_left _ _)
  obtain ⟨z, hz, hzn⟩ := D.fixed (max J j0) h1 h2
  have h3 : (2 : ℝ) ^ j0 ≤ 2 ^ (max J j0) := pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  have h4 := hM z hz
  linarith

end ConeData

/-- The cone estimates give infinitely many exponential points. -/
theorem dominantOfCone (n : ℕ) (hC : DominantCone n) : DominantAvoidance n :=
  fun V hc hi hd hdom R hR => (hC V hc hi hd hdom R hR).elim fun D => D.infinite

end Eac3

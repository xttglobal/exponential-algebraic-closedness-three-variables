/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegChange
import Eac3.LegPole
import Eac3.SheetBalls

/-!
# Exponential points from a component with sparse real locus

The rational shear is fixed by the selected pair of slopes. On the
sheared variety a suitable imaginary base direction has a sheet with
strictly positive first real part. Rescaling yields the large balls
required in the fixed point argument.
-/

namespace Eac3.Leg

open MvPolynomial Metric Filter Topology Surface

variable {V : Set (Pt 3)} {F q : AddPoly} {b c : ℚ}

lemma positive_subball {a : Plane} {δ : ℝ} {l : Plane → ℂ} {L : ℝ → Plane → ℂ}
    (hδ : 0 < δ) (hl : 0 < (l a).re) (ha : AnalyticOnNhd ℂ l (ball a δ))
    (hu : TendstoUniformlyOn L l atTop (ball a δ)) :
    ∃ ε d : ℝ, 0 < ε ∧ 0 < d ∧ ε ≤ δ ∧
      ∀ᶠ R : ℝ in atTop, ∀ v ∈ ball a ε, d ≤ (L R v).re := by
  have hco : ContinuousAt (fun v => (l v).re) a :=
    Complex.continuous_re.continuousAt.comp (ha a (mem_ball_self hδ)).continuousAt
  have hnear : ∀ᶠ v in 𝓝 a, (l a).re / 2 < (l v).re :=
    hco.eventually_const_lt (by dsimp; linarith)
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min ε δ,(l a).re / 4,lt_min hε hδ,by positivity,min_le_right _ _,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (by positivity : 0 < (l a).re / 4)]
    with R hR v hv
  have h1 := hb ((lt_min_iff.mp (mem_ball.mp hv)).1)
  have h2 := hR v (mem_ball.mpr (lt_min_iff.mp (mem_ball.mp hv)).2)
  rw [dist_eq_norm] at h2
  have h3 := (Complex.abs_re_le_norm _).trans h2.le
  rw [Complex.sub_re,abs_le] at h3
  linarith

lemma rescale {a y : Plane} {R ε : ℝ} (hR : 0 < R)
    (hy : y ∈ ball ((R:ℂ) • a) (ε * R)) : (R:ℂ)⁻¹ • y ∈ ball a ε := by
  have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [mem_ball,dist_eq_norm] at hy ⊢
  rw [show (R:ℂ)⁻¹ • y - a = (R:ℂ)⁻¹ • (y - (R:ℂ) • a) by
    rw [smul_sub,inv_smul_smul₀ hn],norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hR.le,inv_mul_lt_iff₀ hR,mul_comm R]
  exact hy

lemma complex_balls (hF : Irreducible F) (hq : Irreducible q) (hdvd : q ∣ topForm F)
    (hs : SparseReal q) (hd : 0 < (shear b c q).degreeOf 0)
    {H : Finset AddPoly} (hH : ∀ G ∈ H, ¬ F ∣ G) :
    ∃ (δ d : ℝ) (N : ℕ), 0 < δ ∧ 0 < d ∧
      ∀ᶠ R : ℝ in atTop, ∃ (a : Plane) (f : Plane → ℂ), (∀ i, (a i).re = 0) ∧
      AnalyticOnNhd ℂ f (ball a (δ * R)) ∧
      ∀ v ∈ ball a (δ * R), d * R ≤ (f v).re ∧ eval (shift b c (Fin.cons (f v) v)) F = 0 ∧
      ∀ G ∈ H, (R ^ N)⁻¹ ≤ ‖eval (shift b c (Fin.cons (f v) v)) G‖ ∧
        ‖eval (shift b c (Fin.cons (f v) v)) G‖ ≤ R ^ N := by
  classical
  have hF' := shear_irreducible b c hF
  have hq' := shear_irreducible b c hq
  have hdvd' : shear b c q ∣ topForm (shear b c F) := by
    rw [topForm_shear]
    exact map_dvd _ hdvd
  let H' := H.image (shear b c)
  have hH' : ∀ G ∈ H', ¬ shear b c F ∣ G := by
    intro G hG
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hG
    exact shear_avoids b c (hH P hP)
  obtain ⟨B,hB,hBh,hball⟩ := sheet_on_balls (n := 2) hF' hq' hdvd' hd H' hH'
  obtain ⟨w,a,hw,ha,h1,h2⟩ := direction hq' hd (homogeneous_factor hF' hdvd')
    (shear_sparse b c hs) hB hBh
  obtain ⟨δ,N,l,L,hδ,hl,hla,_,he,hu⟩ := hball w a h1 h2
  obtain ⟨ε,d,hε,hd',hεδ,hp⟩ :=
    positive_subball hδ (by rwa [hl]) hla hu
  refine ⟨ε,d,N,hε,hd',?_⟩
  filter_upwards [he,hp,eventually_gt_atTop (0 : ℝ)] with R hs' hpos hR
  let f := fun v : Plane => (R : ℂ) * L R ((R : ℂ)⁻¹ • v)
  have hmem (v) (hv : v ∈ ball ((R : ℂ) • a) (ε * R)) :
      (R : ℂ)⁻¹ • v ∈ ball a δ := ball_subset_ball hεδ (rescale hR hv)
  refine ⟨(R : ℂ) • a,f,fun i => by simp [Complex.mul_re,ha],?_,?_⟩
  · intro v hv
    have hc : AnalyticAt ℂ (fun _ : Plane => (R : ℂ)⁻¹) v := analyticAt_const
    exact analyticAt_const.mul ((hs'.1 _ (hmem v hv)).comp (f := fun y => (R : ℂ)⁻¹ • y)
      (hc.smul analyticAt_id))
  intro v hv
  have hpos' := hpos _ (rescale hR hv)
  refine ⟨?_,?_⟩
  · simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [mul_comm d]
    exact mul_le_mul_of_nonneg_left hpos' hR.le
  have hn : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have heq : (R : ℂ) • (Fin.cons (L R ((R : ℂ)⁻¹ • v)) ((R : ℂ)⁻¹ • v) : Fin 3 → ℂ) =
      Fin.cons (f v) v := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [hn]
  have hg := hs'.2 _ (hmem v hv)
  dsimp only at hg
  rw [heq,eval_shear] at hg
  refine ⟨hg.1,fun G hG => ?_⟩
  have hg' := hg.2 (shear b c G) (Finset.mem_image_of_mem _ hG)
  rwa [eval_shear] at hg'

theorem complex_normalized (hi : IsIrred V) (hc : IsClosedG V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi) (hq : Irreducible q)
    (hdvd : q ∣ topForm F) (hs : SparseReal q)
    (htr : ∀ b c : ℚ, 0 < (shear b c q).degreeOf 0) : InfExp V := by
  obtain ⟨P,Q,k,l,b,c,H,hH,hjoint⟩ := joint_slopes hc hi hd hF hm
  obtain ⟨δ,d,N,hδ,hd',hb⟩ := complex_balls hF.1 hq hdvd hs (htr b c) hH
  obtain ⟨K,B,hK,hB,hj⟩ := hjoint N
  exact large_sheet hc hK hB hj hδ hd' hb

theorem complex_case (hi : IsIrred V) (hc : IsClosedG V) (hd : dim V = 3)
    (hF : DenseIn V F) (hh : 2 ≤ hv V hi) (hq : Irreducible q) (hdvd : q ∣ topForm F)
    (hn : ∀ m ∈ Mv V hi, m ≠ 0 → ¬ Associated q (linForm m)) (hs : SparseReal q) :
    InfExp V := by
  obtain ⟨A,B,hBA,hc',hj,hd',hF',hm',hq',hdvd',hs',htr⟩ :=
    normal_change hi hc hd hF hh hq hdvd hn
  exact infExp_of_act A B hBA V hc.1
    (complex_normalized hj hc' hd' hF' hm' hq' hdvd' (hs'.mpr hs) htr)

end Eac3.Leg

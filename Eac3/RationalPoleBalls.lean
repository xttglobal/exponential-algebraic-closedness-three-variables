/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalPole
import Eac3.SheetBalls

/-!
# Bounds on expanding balls for a pole

At radius Rᵉ the real part of the first coordinate is comparable with
Rᵃ. The prepared list of additive polynomials takes values bounded
above and below by powers of R on the whole ball.
-/

open Filter Topology Metric MvPolynomial
noncomputable section
namespace Eac3.RationalFactor

variable {a e N : ℕ} {A : ℂ} {q : ℚ} {F : MvPolynomial (Fin 3) ℂ}
  {g : ℂ × ℂ → ℂ} {H : Finset (MvPolynomial (Fin 3) ℂ)}

lemma rescale_ball {R δ : ℝ} {b y : Plane} (hR : 0 < R)
    (hy : y ∈ ball ((R:ℂ)^e • b) (δ * R^e)) :
    dist (((R:ℂ)^e)⁻¹ • y) b < δ := by
  have hn : (R:ℂ)^e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hR.ne')
  rw [mem_ball,dist_eq_norm] at hy
  rw [dist_eq_norm,show ((R:ℂ)^e)⁻¹ • y - b = ((R:ℂ)^e)⁻¹ • (y - (R:ℂ)^e • b) by
    rw [smul_sub,inv_smul_smul₀ hn],norm_smul,norm_inv,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hR.le,inv_mul_lt_iff₀ (by positivity),mul_comm (R^e)]
  exact hy

lemma rescale_pole {c C : ℝ} {b : Plane} {D : ℂ × Plane → ℂ}
    (h : ∀ᶠ x in 𝓝 ((0:ℂ),b), AnalyticAt ℂ D x ∧ c ≤ (D x).re ∧ (D x).re ≤ C ∧
      (x.1 ≠ 0 → let y := Fin.cons (D x / x.1^a) ((x.1^e)⁻¹ • x.2)
      eval y F = 0 ∧ ∀ G ∈ H, (‖x.1⁻¹‖^N)⁻¹ ≤ ‖eval y G‖ ∧ ‖eval y G‖ ≤ ‖x.1⁻¹‖^N)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∃ f : Plane → ℂ,
      AnalyticOnNhd ℂ f (ball ((R:ℂ)^e • b) (δ * R^e)) ∧
      ∀ y ∈ ball ((R:ℂ)^e • b) (δ * R^e),
      c * R^a ≤ (f y).re ∧ (f y).re ≤ C * R^a ∧ eval (Fin.cons (f y) y) F = 0 ∧
        ∀ G ∈ H, (R^N)⁻¹ ≤ ‖eval (Fin.cons (f y) y) G‖ ∧ ‖eval (Fin.cons (f y) y) G‖ ≤ R^N := by
  obtain ⟨δ,hδ,hgood⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Sheet.inv_scale.norm.eventually_lt_const (by simpa using hδ),
    eventually_gt_atTop (0 : ℝ)] with R hu hR
  let X := fun y : Plane => ((R:ℂ)⁻¹, ((R:ℂ)^e)⁻¹ • y)
  let f := fun y => D (X y) * ((R^a:ℝ):ℂ)
  have hn : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hx (y : Plane) (hy : y ∈ ball ((R:ℂ)^e • b) (δ * R^e)) :
      dist (X y) ((0:ℂ),b) < δ := by
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa [X] using hu,rescale_ball hR hy⟩
  refine ⟨f,fun y hy => ?_,fun y hy => ?_⟩
  · have ht : AnalyticAt ℂ (fun _ : Plane => ((R:ℂ)^e)⁻¹) y := analyticAt_const
    have hxa : AnalyticAt ℂ X y := analyticAt_const.prod (ht.smul analyticAt_id)
    exact ((hgood (hx y hy)).1.comp (f := X) hxa).mul analyticAt_const
  obtain ⟨_,hl,hh,hz⟩ := hgood (hx y hy)
  have hf : (f y).re = (D (X y)).re * R^a := by
    simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hf]
  refine ⟨mul_le_mul_of_nonneg_right hl (by positivity),
    mul_le_mul_of_nonneg_right hh (by positivity),?_⟩
  specialize hz (inv_ne_zero hn)
  have heq : D (X y) / (X y).1^a = f y := by simp [X,f,div_eq_mul_inv]
  have heq' : ((X y).1^e)⁻¹ • (X y).2 = y := by
    simp only [X,inv_pow,inv_inv,smul_inv_smul₀ (pow_ne_zero e hn)]
  have hn' : ‖(X y).1⁻¹‖ = R := by simp [X,abs_of_pos hR]
  simpa only [heq,heq',hn'] using hz

theorem pole_balls (hA : A ≠ 0) (him : A.re = 0) (ha : 0 < a) (he : a < e)
    (hg : AnalyticAt ℂ g (0,(q:ℂ))) (hg0 : g (0,(q:ℂ)) ≠ 0)
    (hz : ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), p.1 ≠ 0 →
      eval (Fin.cons (g p / p.1^a) (coords A e p)) F = 0)
    {B : MvPolynomial (Fin 3) ℂ}
    (hh : B.IsHomogeneous B.totalDegree) (hb : eval (Fin.cons 0 ![A,A*q]) B ≠ 0)
    (hu : ∀ w b, eval (Fin.cons w b) B ≠ 0 →
      ∀ᶠ z : ℂ × (Plane × ℂ) in 𝓝 (0,b,w), z.1 ≠ 0 →
      let y := z.1⁻¹ • (Fin.cons z.2.2 z.2.1 : Fin 3 → ℂ)
      eval y F = 0 → ∀ G ∈ H, (‖z.1⁻¹‖^N)⁻¹ ≤ ‖eval y G‖ ∧ ‖eval y G‖ ≤ ‖z.1⁻¹‖^N) :
    ∃ (b : Plane) (δ c C : ℝ), b ≠ 0 ∧ (∀ i, (b i).re = 0) ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ R : ℝ in atTop, ∃ f : Plane → ℂ,
      AnalyticOnNhd ℂ f (ball ((R:ℂ)^e • b) (δ * R^e)) ∧
      ∀ y ∈ ball ((R:ℂ)^e • b) (δ * R^e),
      c * R^a ≤ (f y).re ∧ (f y).re ≤ C * R^a ∧ eval (Fin.cons (f y) y) F = 0 ∧
        ∀ G ∈ H, (R^(e*N))⁻¹ ≤ ‖eval (Fin.cons (f y) y) G‖ ∧
          ‖eval (Fin.cons (f y) y) G‖ ≤ R^(e*N) := by
  obtain ⟨β,hβ,hβe,hpos⟩ := phase_root ha he hg0
  obtain ⟨hn,hi,hb'⟩ := ray_properties hA him hh hb hβ hβe
  obtain ⟨D,hD,hp,hz'⟩ := polar_equation hA (ha.trans he) hg hz hβ hpos
  obtain ⟨c,C,hc,hC,hu'⟩ := pole_estimates he hD hp hz' (hu _ _ hb')
  obtain ⟨δ,hδ,hballs⟩ := rescale_pole hu'
  exact ⟨_,δ,c,C,hn,hi,hδ,hc,hC,hballs⟩

end Eac3.RationalFactor

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalChart
import Eac3.RationalGraph

/-!
# Exceptional polynomials remain nonzero on the chart

A local inverse to the ramified radial parametrization turns a germ
identity in the radial and angular variables into an identity over a ball
in the last two additive coordinates. The density theorem rules this out
for every polynomial outside the ideal of the projection.
-/

open MvPolynomial Set Filter Topology Metric
noncomputable section
namespace Eac3.RationalFactor

variable {A : ℂ} {e : ℕ} {q : ℚ}
variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ} {H : ℂ × ℂ → ℂ}

lemma inverse_formula (hA : A ≠ 0) {y : Plane} (hy : y 0 ≠ 0) {s : ℂ}
    (hs : s ^ e = A / y 0) : coords A e (s,y 1 / y 0) = y := by
  funext i
  fin_cases i <;> simp [coords,hs] <;> field_simp

lemma local_inverse (hA : A ≠ 0) (he : 0 < e) {s v : ℂ} (hs : s ≠ 0) :
    let x := coords A e (s,v)
    ∃ g : Plane → ℂ × ℂ, g x = (s,v) ∧ AnalyticAt ℂ g x ∧
      ∀ᶠ y in 𝓝 x, (g y).1 ≠ 0 ∧ coords A e (g y) = y := by
  let x := coords A e (s,v)
  have hx : x 0 ≠ 0 := div_ne_zero hA (pow_ne_zero _ hs)
  have hv : x 1 / x 0 = v := by simp [x,coords]; field_simp
  let r := fun y : Plane => s * Complex.exp (Complex.log (x 0 / y 0) / (e:ℂ))
  let g := fun y : Plane => (r y,y 1 / y 0)
  have ha (i : Fin 2) : AnalyticAt ℂ (fun z : Plane => z i) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _
  have hb : AnalyticAt ℂ (fun y : Plane => x 0 / y 0) x :=
    analyticAt_const.div (ha 0) hx
  have hlog := hb.clog (by rw [div_self hx]; exact Complex.one_mem_slitPlane)
  have hr : AnalyticAt ℂ r x := analyticAt_const.mul (hlog.div_const.cexp)
  refine ⟨g,?_,hr.prod ((ha 1).div (ha 0) hx),?_⟩
  · change (r x,x 1 / x 0) = (s,v)
    simp [r,div_self hx,hv]
  filter_upwards [(ha 0).continuousAt.eventually_ne hx] with y hy
  refine ⟨mul_ne_zero hs (Complex.exp_ne_zero _), inverse_formula hA hy ?_⟩
  change (s * Complex.exp (Complex.log (x 0 / y 0) / (e:ℂ))) ^ e = _
  have he' : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [mul_pow,← Complex.exp_nat_mul,mul_div_cancel₀ _ he',Complex.exp_log (div_ne_zero hx hy)]
  change s^e * (A / s^e / y 0) = A / y 0
  field_simp

def lifted (A : ℂ) (e : ℕ) (H : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : SurfaceIndex → ℂ :=
  Sum.elim (Fin.cons (H p) (coords A e p)) (fun _ => Complex.exp (H p))

theorem punctured_nonzero (hi : IsIrred V) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∉ Mv V hi) (h2 : H2m F (Pi.single 0 1))
    (hA : A ≠ 0) (he : 0 < e) (h : onSheet F A e q H)
    {P : MvPolynomial SurfaceIndex ℂ} (hp : P ∉ vanishingIdeal ℂ (surfaceProj '' V)) :
    ¬ ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), p.1 ≠ 0 → eval (lifted A e H p) P = 0 := by
  intro hbad
  have htotal := h.1.eventually_analyticAt.and (h.2.and hbad)
  have ht : Tendsto (fun s : ℂ => (s,(q:ℂ))) (𝓝[≠] 0) (𝓝 ((0:ℂ),(q:ℂ))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  obtain ⟨s,hs,hs'⟩ := (eventually_mem_nhdsWithin.and (ht.eventually htotal.eventually_nhds)).exists
  let x := coords A e (s,(q:ℂ))
  obtain ⟨g,hgx,hg,hg'⟩ := local_inverse (v := (q:ℂ)) hA he (show s ≠ 0 from hs)
  have htg : Tendsto g (𝓝 x) (𝓝 (s,(q:ℂ))) := hgx ▸ hg.continuousAt.tendsto
  have hgood : ∀ᶠ y in 𝓝 x, ContinuousAt (H ∘ g) y ∧
      eval (Fin.cons (H (g y)) y) F = 0 ∧ eval (graph (H ∘ g) y) P = 0 := by
    filter_upwards [htg.eventually hs',hg',hg.eventually_analyticAt] with y hy hy' ha
    have heq : graph (H ∘ g) y = lifted A e H (g y) := by
      unfold graph lifted
      rw [hy'.2]
      rfl
    refine ⟨(hy.1.comp ha).continuousAt,?_,by rw [heq]; exact hy.2.2 hy'.1⟩
    simpa only [hy'.2] using hy.2.1 hy'.1
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hgood
  have hid := graph_ideal hi hF hm h2 (x := x) hr (H := H ∘ g)
    (fun _ hy => (hb hy).1.continuousWithinAt) (fun _ hy => (hb hy).2.1)
  apply hp
  rw [← hid]
  apply mem_vanishingIdeal_iff.mpr
  rintro _ ⟨y,hy,rfl⟩
  rw [aeval_eq_eval]
  exact (hb hy).2.2

end Eac3.RationalFactor

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalPhase
import Eac3.SheetBounds

/-!
# Normalized equation of a pole

Near an imaginary ray the last two additive coordinates are u⁻ᵉy.
The first is u⁻ᵃD(u,y) where the leading term has positive real part.
At the common scale u⁻ᵉ its normalized value tends to zero. Thus the
same exceptional-polynomial estimates apply as on a finite sheet.
-/

open Filter Topology Metric MvPolynomial
noncomputable section
namespace Eac3.RationalFactor

variable {a e N : ℕ} {A : ℂ} {q : ℚ} {F : MvPolynomial (Fin 3) ℂ}
  {g : ℂ × ℂ → ℂ} {H : Finset (MvPolynomial (Fin 3) ℂ)}

lemma coords_mul (u A : ℂ) (e : ℕ) (p : ℂ × ℂ) :
    coords A e (u*p.1,p.2) = (u^e)⁻¹ • coords A e p := by
  funext i
  fin_cases i <;> simp [coords,mul_pow,div_eq_mul_inv] <;> ring

lemma polar_equation (hA : A ≠ 0) (he : 0 < e)
    (hg : AnalyticAt ℂ g (0,(q:ℂ)))
    (hz : ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), p.1 ≠ 0 →
      eval (Fin.cons (g p / p.1^a) (coords A e p)) F = 0)
    {β : ℂ} (hβ : β ≠ 0) (hp : 0 < (g (0,(q:ℂ)) / β^a).re) :
    let b := coords A e (β,(q:ℂ))
    ∃ D : ℂ × Plane → ℂ, AnalyticAt ℂ D (0,b) ∧ 0 < (D (0,b)).re ∧
      ∀ᶠ x in 𝓝 ((0:ℂ),b), x.1 ≠ 0 →
        eval (Fin.cons (D x / x.1^a) ((x.1^e)⁻¹ • x.2)) F = 0 := by
  let b := coords A e (β,(q:ℂ))
  let x₀ := ((0:ℂ),b)
  obtain ⟨w,hw,hwa,hwi⟩ := local_inverse (v := (q:ℂ)) hA he hβ
  let p := fun x : ℂ × Plane => (x.1*(w x.2).1,(w x.2).2)
  have hb : w b = (β,(q:ℂ)) := hw
  have heq : p x₀ = (0,(q:ℂ)) := by simp [p,x₀,hb]
  have hw' : AnalyticAt ℂ (fun x : ℂ × Plane => w x.2) x₀ := hwa.comp (f := @Prod.snd ℂ Plane) (x := x₀) analyticAt_snd
  have h₁ : AnalyticAt ℂ (fun x : ℂ × Plane => (w x.2).1) x₀ := analyticAt_fst.comp hw'
  have h₂ : AnalyticAt ℂ (fun x : ℂ × Plane => (w x.2).2) x₀ := analyticAt_snd.comp hw'
  have hpa : AnalyticAt ℂ p x₀ := (analyticAt_fst.mul h₁).prod h₂
  let D := fun x : ℂ × Plane => g (p x) / (w x.2).1^a
  have hg' : AnalyticAt ℂ g (p x₀) := heq.symm ▸ hg
  have ht : Tendsto p (𝓝 x₀) (𝓝 (0,(q:ℂ))) := heq ▸ hpa.continuousAt.tendsto
  refine ⟨D,(hg'.comp hpa).div (h₁.pow a) (by simp [x₀,hb,pow_ne_zero _ hβ]),?_,?_⟩
  · change 0 < (D x₀).re
    unfold D
    rw [heq,show x₀.2 = b from rfl,hb]
    exact hp
  filter_upwards [ht.eventually hz,(continuous_snd.tendsto x₀).eventually hwi] with x hx hy hu
  have heq' : D x / x.1 ^ a = g (p x) / (p x).1^a := by
    unfold D
    rw [div_div,show (p x).1 = x.1 * (w x.2).1 from rfl,mul_pow]
    rw [mul_comm]
  have hv : coords A e (p x) = (x.1^e)⁻¹ • x.2 := by
    rw [show p x = _ from rfl,coords_mul,hy.2]
  rw [heq',← hv]
  exact hx (mul_ne_zero hu hy.1)

lemma pole_estimates {b : Plane} {D : ℂ × Plane → ℂ}
    (he : a < e) (ha : AnalyticAt ℂ D (0,b)) (hp : 0 < (D (0,b)).re)
    (hz : ∀ᶠ x in 𝓝 ((0:ℂ),b), x.1 ≠ 0 →
      eval (Fin.cons (D x / x.1^a) ((x.1^e)⁻¹ • x.2)) F = 0)
    (hu : ∀ᶠ z : ℂ × (Plane × ℂ) in 𝓝 (0,b,0), z.1 ≠ 0 →
      let y := z.1⁻¹ • (Fin.cons z.2.2 z.2.1 : Fin 3 → ℂ)
      eval y F = 0 → ∀ G ∈ H, (‖z.1⁻¹‖^N)⁻¹ ≤ ‖eval y G‖ ∧ ‖eval y G‖ ≤ ‖z.1⁻¹‖^N) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ x in 𝓝 ((0:ℂ),b),
      AnalyticAt ℂ D x ∧ c ≤ (D x).re ∧ (D x).re ≤ C ∧ (x.1 ≠ 0 →
      let y := Fin.cons (D x / x.1^a) ((x.1^e)⁻¹ • x.2)
      eval y F = 0 ∧ ∀ G ∈ H, (‖x.1⁻¹‖^(e*N))⁻¹ ≤ ‖eval y G‖ ∧
        ‖eval y G‖ ≤ ‖x.1⁻¹‖^(e*N)) := by
  let Z := fun x : ℂ × Plane => (x.1^e,x.2,x.1^(e-a)*D x)
  have ht : Tendsto Z (𝓝 (0,b)) (𝓝 (0,b,0)) := by
    have h : ContinuousAt Z (0,b) := (continuousAt_fst.pow _).prodMk
      (continuousAt_snd.prodMk ((continuousAt_fst.pow _).mul ha.continuousAt))
    simpa [Z,zero_pow (Nat.sub_ne_zero_of_lt he),zero_pow (show e ≠ 0 by omega)] using h.tendsto
  have hr := (Complex.continuous_re.continuousAt.comp ha.continuousAt).tendsto
  refine ⟨(D (0,b)).re / 2,(D (0,b)).re + 1,by positivity,by positivity,?_⟩
  filter_upwards [ht.eventually hu,hz,ha.eventually_analyticAt,
    hr.eventually_const_lt (show (D (0,b)).re / 2 < (D (0,b)).re by linarith),
    hr.eventually_lt_const (show (D (0,b)).re < (D (0,b)).re + 1 by linarith)]
    with x hx hx' hax h₁ h₂
  refine ⟨hax,h₁.le,h₂.le,fun hn => ⟨hx' hn,?_⟩⟩
  have hmul : (x.1^e)⁻¹ * (x.1^(e-a)*D x) = D x / x.1^a := by
    rw [pow_sub₀ _ hn he.le]
    field_simp
  specialize hx (pow_ne_zero e hn)
  have hnorm : ‖(x.1^e)⁻¹‖^N = ‖x.1⁻¹‖^(e*N) := by rw [← inv_pow,norm_pow,pow_mul]
  simp only [Z,Sheet.smul_cons,hmul,hnorm] at hx
  exact hx (hx' hn)

end Eac3.RationalFactor

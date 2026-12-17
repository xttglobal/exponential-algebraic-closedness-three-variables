/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertDerivative
import Eac3.InertSheets

/-!
# Eliminating a summand without losing any other term

If two summands had identical logarithmic derivatives, the ratio of the
summands would be constant on each local sheet and take only finitely
many values, contrary to exponential density.
-/

open MvPolynomial Metric Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 900000

variable {B : Set BasePoint} (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (ht : ∀ c : ℂ, ¬ ∀ b ∈ B, firstChar b = c)

def TermDeriv (B : Set BasePoint) (i : Exponent) (a L d : Test) : Prop :=
  Scaled B (term i a) L (term i d)

include hp hd he in
lemma term_deriv (i : Exponent) (a : Test) :
    ∃ L d : Test, L ∉ vanishingIdeal ℂ B ∧ TermDeriv B i a L d := by
  obtain ⟨L,d,hL,hda⟩ := scaled_derivative hp hd he a
  obtain ⟨M,v,hM,hdp⟩ := scaled_derivative hp hd he (phase i)
  refine ⟨L*M,M*d + L*a*v,hp.mul_notMem hL hM,fun {U x f} ho hf z hz => ?_⟩
  have h₁ := hda ho hf z hz
  have h₂ := hdp ho hf z hz
  dsimp only at h₁ h₂
  have h' := (hf.analytic a z hz).differentiableAt
  have h'' := (hf.analytic (phase i) z hz).differentiableAt
  simp only [term,map_add,map_mul,deriv_fun_mul h' h''.cexp,deriv_cexp h'']
  linear_combination eval (f z) M * Complex.exp (eval (f z) (phase i)) * h₁ +
    eval (f z) L * eval (f z) a * Complex.exp (eval (f z) (phase i)) * h₂

variable {I : Type} [DecidableEq I]

include hp hd he in
lemma common_deriv (s : Finset I) (e : I → Exponent) (a : I → Test) :
    ∃ (L : Test) (d : I → Test), L ∉ vanishingIdeal ℂ B ∧
      ∀ i ∈ s, TermDeriv B (e i) (a i) L (d i) := by
  choose L d hL hder using fun i => term_deriv hp hd he (e i) (a i)
  refine ⟨∏ i ∈ s, L i,fun i => (∏ j ∈ s.erase i, L j) * d i,?_,?_⟩
  · intro hm
    obtain ⟨i,_,hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
    exact hL i hi
  intro i hi U x f ho hf z hz
  have hh := hder i ho hf z hz
  rw [← s.prod_erase_mul L hi,map_mul,mul_assoc,hh]
  simp only [term,map_mul]
  ring

include hp hd he ha ht in
lemma elimination_nonzero {i j : Exponent} (hne : i ≠ j) {a c L d v : Test}
    (ha' : a ∉ vanishingIdeal ℂ B) (hc : c ∉ vanishingIdeal ℂ B)
    (hL : L ∉ vanishingIdeal ℂ B) (hi : TermDeriv B i a L d) (hj : TermDeriv B j c L v) :
    d*c - a*v ∉ vanishingIdeal ℂ B := by
  intro h
  obtain ⟨D,hD,hfin,hlift⟩ := xt_sheets hp hd he
  obtain ⟨P,hP,hreg⟩ := xt_exclude hp hd he (hp.mul_notMem hc hL)
  let R := fun b => term i a b / term j c b
  let V := fun z => R '' {b ∈ zeroLocus ℂ (vanishingIdeal ℂ B) | xt b = expPair z}
  have hs (z : ℂ) (hz : z ∈ good (D*P)) :
      eval (expPair z) D ≠ 0 ∧ eval (expPair z) P ≠ 0 := by
    simpa [good] using hz
  have hl : ∀ w r, ball w r ⊆ good (D*P) →
      ∀ y ∈ ball w r, ∀ z ∈ ball w r, V y ⊆ V z := by
    rintro w r hsub y hy z hz _ ⟨b,⟨hb,hb'⟩,rfl⟩
    obtain ⟨f,hf,hy',hfx⟩ := hlift _ isOpen_ball (convex_ball w r) expPair analytic_expPair
      (fun u hu => (hs u (hsub hu)).1) y hy b hb hb'
    have hh : Sheet B (ball w r) id f := ⟨analyticOnNhd_id,hf,hfx⟩
    refine ⟨f z,hfx z hz,?_⟩
    rw [← hy']
    have hr (u) (hu : u ∈ ball w r) :
        term j c (f u) ≠ 0 ∧ eval (f u) L ≠ 0 := by
      have hu' := hreg _ (hfx u hu).1 (by rw [(hfx u hu).2]; exact (hs u (hsub hu)).2)
      rw [map_mul,mul_ne_zero_iff] at hu'
      exact ⟨mul_ne_zero hu'.1 (Complex.exp_ne_zero _),hu'.2⟩
    have h₁ := hh.analytic_term i a
    have h₂ := hh.analytic_term j c
    refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball w r).isPreconnected
      (f := fun u => R (f u)) (h₁.differentiableOn.div h₂.differentiableOn
        (fun u hu => (hr u hu).1)) ?_ hz hy
    intro u hu
    unfold R
    rw [deriv_fun_div (h₁ u hu).differentiableAt (h₂ u hu).differentiableAt (hr u hu).1]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    apply mul_left_cancel₀ (hr u hu).2
    have hdi := hi isOpen_ball hh u hu
    have hdj := hj isOpen_ball hh u hu
    rw [mul_sub,← mul_assoc,hdi,mul_left_comm _ (term i a (f u)),hdj,mul_zero]
    have hdet := mem_zeroLocus_iff.mp (hfx u hu).1 _ h
    rw [aeval_eq_eval,map_sub,map_mul,map_mul] at hdet
    simp only [term]
    linear_combination deriv id u * Complex.exp (eval (f u) (phase i)) *
      Complex.exp (eval (f u) (phase j)) * hdet
  obtain ⟨T,hT,hall⟩ := finite_on_cover (mul_ne_zero hD hP) V
    (fun z hz => ((hfin _ (hs z hz).1).1.image R)) hl
  obtain ⟨b,hb,hg,hb',hout⟩ := ratio_avoid hp hd ha ht he (mul_ne_zero hD hP) hne ha' hc hT
  exact hout (hall _ hg ⟨b,⟨hb,hb'⟩,rfl⟩)

end Eac3.Inert

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertRatio
import Eac3.InertRelation

/-!
# Differentiation on a sheet above the exponential graph

Implicit differentiation of a separable equation for a regular function
gives a polynomial numerator and a generically nonzero denominator.
The identity still holds before division, and in any analytic parameter.
-/

open MvPolynomial Set Filter Topology
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 700000

def Sheet (B : Set BasePoint) (U : Set ℂ) (x : ℂ → ℂ) (f : ℂ → BasePoint) : Prop :=
  AnalyticOnNhd ℂ x U ∧ AnalyticOnNhd ℂ f U ∧
  ∀ z ∈ U, f z ∈ zeroLocus ℂ (vanishingIdeal ℂ B) ∧ xt (f z) = expPair (x z)

variable {B : Set BasePoint} {U V : Set ℂ} {x : ℂ → ℂ} {f : ℂ → BasePoint}

lemma Sheet.mono (h : Sheet B U x f) (hs : V ⊆ U) : Sheet B V x f :=
  ⟨h.1.mono hs,h.2.1.mono hs,fun z hz => h.2.2 z (hs hz)⟩

lemma Sheet.analytic (h : Sheet B U x f) (G : Test) :
    AnalyticOnNhd ℂ (fun z => eval (f z) G) U :=
  Family.analytic_eval (fun i z hz => analyticAt_pi_iff.mp (h.2.1 z hz) i) G

lemma Sheet.analytic_term (h : Sheet B U x f) (i : Exponent) (a : Test) :
    AnalyticOnNhd ℂ (fun z => term i a (f z)) U :=
  fun z hz => (h.analytic a z hz).mul (h.analytic (phase i) z hz).cexp

lemma Sheet.evaluate (h : Sheet B U x f) {z : ℂ} (hz : z ∈ U) (q : XTPoly) :
    eval (f z) (rename xtIndex q) = eval (expPair (x z)) q := by
  rw [eval_rename,xt_eq,(h.2.2 z hz).2]

lemma parameter_derivative (p : XTPoly) :
    ∃ q : XTPoly, ∀ (x : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ x z →
      HasDerivAt (fun v => eval (expPair (x v)) p)
        (deriv x z * eval (expPair (x z)) q) z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun x z _ => ?_⟩
    simpa only [eval_C,map_zero,mul_zero] using hasDerivAt_const (𝕜 := ℂ) z c
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,fun x z hx => ?_⟩
    simp only [map_add,mul_add]
    exact (hu x z hx).add (hv x z hx)
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    have hi : ∃ v : XTPoly, ∀ (x : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ x z →
        HasDerivAt (fun w => expPair (x w) i) (deriv x z * eval (expPair (x z)) v) z := by
      fin_cases i
      · refine ⟨1,fun x z hx => ?_⟩
        rw [map_one,mul_one]
        exact hx.hasDerivAt
      · refine ⟨X 1,fun x z hx => ?_⟩
        rw [eval_X,mul_comm]
        exact hx.hasDerivAt.cexp
    obtain ⟨v,hv⟩ := hi
    refine ⟨u * X i + p * v,fun x z hx => ?_⟩
    simp only [map_add,map_mul,eval_X]
    convert (hu x z hx).mul (hv x z hx) using 1
    ring

lemma equation_derivative (G : Test) (P : Polynomial XTPoly) :
    ∃ q : Test, ∀ {U : Set ℂ} {x : ℂ → ℂ} {f : ℂ → BasePoint}, Sheet B U x f →
      ∀ z ∈ U, HasDerivAt (fun w => (P.map (eval (expPair (x w)))).eval (eval (f w) G))
        (deriv x z * eval (f z) q +
          (P.derivative.map (eval (expPair (x z)))).eval (eval (f z) G) *
            deriv (fun w => eval (f w) G) z) z := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,fun {_ _ _} hf z hz => ?_⟩
    simp only [Polynomial.map_add,Polynomial.eval_add,map_add]
    convert (hu hf z hz).add (hv hf z hz) using 1
    ring
  | monomial n p =>
    obtain ⟨u,hu⟩ := parameter_derivative p
    refine ⟨rename xtIndex u * G ^ n,fun {U x f} hf z hz => ?_⟩
    simp only [Polynomial.derivative_monomial,Polynomial.map_monomial,
      Polynomial.eval_monomial,map_mul,map_pow,map_natCast,hf.evaluate hz]
    convert (hu x z (hf.1 z hz).differentiableAt).mul
      (((hf.analytic G z hz).differentiableAt.hasDerivAt).pow n) using 1
    simp only [Pi.pow_apply]
    ring

def Scaled (B : Set BasePoint) (g : BasePoint → ℂ) (L : Test) (d : BasePoint → ℂ) : Prop :=
  ∀ {U : Set ℂ} {x : ℂ → ℂ} {f : ℂ → BasePoint}, IsOpen U → Sheet B U x f →
    ∀ z ∈ U, eval (f z) L * deriv (fun w => g (f w)) z = deriv x z * d (f z)

theorem scaled_derivative (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) (G : Test) :
    ∃ L d : Test, L ∉ vanishingIdeal ℂ B ∧
      Scaled B (fun b => eval b G) L (fun b => eval b d) := by
  obtain ⟨P,D,hD,_,hrel,hgood⟩ := xt_relation hp hd he G
  let a := (rename (R := ℂ) xtIndex).toRingHom
  let L : Test := P.derivative.eval₂ a G
  have hL (b : BasePoint) :
      eval b L = (P.derivative.map (eval (xt b))).eval (eval b G) := by
    have hh : (eval b).comp a = eval (xt b) := by
      rw [← xt_eq]
      exact RingHom.ext fun q => eval_rename xtIndex b q
    unfold L
    rw [Polynomial.hom_eval₂,hh,Polynomial.eval_map]
  obtain ⟨q,hq⟩ := equation_derivative (B := B) G P
  refine ⟨L,-q,?_,fun {U x f} ho hf z hz => ?_⟩
  · have hn := rename_xt_nonzero he hD
    rw [mem_vanishingIdeal_iff] at hn
    push Not at hn
    obtain ⟨b,hb,hn⟩ := hn
    rw [aeval_eq_eval,eval_rename,xt_eq] at hn
    intro hm
    have hv := mem_vanishingIdeal_iff.mp hm b hb
    rw [aeval_eq_eval,hL,← Polynomial.derivative_map] at hv
    exact Cone.simple_eval (hgood _ hn).2.1 _ (hrel b (EAC21.subset_zarClosure _ hb)) hv
  · have hz' : (fun w => (P.map (eval (expPair (x w)))).eval (eval (f w) G)) =ᶠ[𝓝 z]
        (fun _ => 0) := by
      filter_upwards [ho.mem_nhds hz] with w hw
      rw [← (hf.2.2 w hw).2]
      exact hrel _ (hf.2.2 w hw).1
    have hh := (hq hf z hz).unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hz')
    simp only [hL,(hf.2.2 z hz).2,map_neg,mul_neg]
    exact eq_neg_of_add_eq_zero_right hh

end Eac3.Inert

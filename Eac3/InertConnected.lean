/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertXT
import Eac3.RationalDensity
import Eac3.AnalyticFamily

/-!
# The exponential graph minus a polynomial exceptional set

The complement of the exceptional set in the parameter plane is
connected. A quantity constant on every local branch of a finite
cover therefore takes only finitely many values on the whole cover.
-/

open MvPolynomial Set Filter Topology Metric
noncomputable section

namespace Eac3.Inert

def expPair (x : ℂ) : Fin 2 → ℂ := ![x,Complex.exp x]

lemma analytic_expPair {U : Set ℂ} : AnalyticOnNhd ℂ expPair U := by
  intro x _
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_id
  · exact analyticAt_cexp

lemma analytic_pair_eval (P : XTPoly) {U : Set ℂ} :
    AnalyticOnNhd ℂ (fun x => eval (expPair x) P) U :=
  Family.analytic_eval (fun i x hx => analyticAt_pi_iff.mp (analytic_expPair x hx) i) P

def good (P : XTPoly) : Set ℂ := {x | eval (expPair x) P ≠ 0}

lemma good_open (P : XTPoly) : IsOpen (good P) :=
  isOpen_ne_fun (continuousOn_univ.mp (analytic_pair_eval P).continuousOn)
    continuous_const

lemma good_nonempty {P : XTPoly} (hP : P ≠ 0) : (good P).Nonempty := by
  by_contra h
  have h0 (x : ℂ) : eval (expPair x) P = 0 := by
    by_contra hn
    exact h ⟨x,hn⟩
  apply hP
  apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
    (fun _ => (finite_singleton (0 : ℂ)).infinite_compl)
  intro z hz
  have hw : z 1 ≠ 0 := hz 1 trivial
  let a : Fin 2 → MvPolynomial Unit ℂ := ![X (),C (z 1)]
  have he (y : Unit → ℂ) : eval y (bind₁ a P) = eval ![y (),z 1] P := by
    have e := aeval_bind₁ y a P
    simp only [aeval_eq_eval] at e
    have he' : (fun i => eval y (a i)) = ![y (),z 1] := by
      funext i
      fin_cases i <;> simp [a]
    rw [he'] at e
    exact e
  have hQ : bind₁ a P = 0 := by
    apply MvPolynomial.funext_set (fun _ => {t | Complex.exp t = z 1})
      (fun _ => RationalFactor.period_fibre hw)
    intro y hy
    have hyt : Complex.exp (y ()) = z 1 := hy () trivial
    rw [he,map_zero,← hyt]
    exact h0 _
  have hh := he (fun _ => z 0)
  rw [hQ,map_zero,show ![z 0,z 1] = z by funext i; fin_cases i <;> rfl] at hh
  exact hh.symm.trans (map_zero _).symm

lemma good_connected {P : XTPoly} (hP : P ≠ 0) : IsConnected (good P) := by
  obtain ⟨x,hx⟩ := good_nonempty hP
  have h : good P ∈ codiscrete ℂ :=
    (analytic_pair_eval P).preimage_zero_mem_codiscreteWithin hx (mem_univ x) isConnected_univ
  have hd : IsDiscrete (good P)ᶜ := (compl_mem_codiscrete_iff.mp
    (show (good P)ᶜᶜ ∈ codiscrete ℂ by rwa [compl_compl])).2
  have : DiscreteTopology ↥((good P)ᶜ) := isDiscrete_iff_discreteTopology.mp hd
  have hc : (good P)ᶜ.Countable :=
    countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)
  simpa only [compl_compl] using
    (hc.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isConnected

lemma finite_on_cover {P : XTPoly} (hP : P ≠ 0) (v : ℂ → Set ℂ)
    (hf : ∀ x ∈ good P, (v x).Finite)
    (hl : ∀ x r, ball x r ⊆ good P → ∀ y ∈ ball x r, ∀ z ∈ ball x r, v y ⊆ v z) :
    ∃ T : Set ℂ, T.Finite ∧ ∀ y ∈ good P, v y ⊆ T := by
  obtain ⟨x,hx⟩ := good_nonempty hP
  refine ⟨v x,hf x hx,fun y hy => ?_⟩
  refine (good_connected hP).isPreconnected.induction₂' (fun p q => v p ⊆ v q) ?_
    (fun _ _ _ _ _ _ h k => h.trans k) hy hx
  intro p hp
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (good_open P) p hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)] with q hq
  exact ⟨hl p r hs p (mem_ball_self hr) q hq,hl p r hs q hq p (mem_ball_self hr)⟩

end Eac3.Inert

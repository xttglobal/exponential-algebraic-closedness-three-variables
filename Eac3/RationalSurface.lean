/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalInfinity
import Eac3.RationalTests
import Eac3.RationalPoleBalls
import Eac3.SheetChart
import Eac3.SurfaceTrichotomy

/-!
# The rational surface case, including repeated factors

The character for the rational factor is transcendental over the
additive function field. A branch of the additive equation at infinity
is either bounded or has a pole of order smaller than the ramification
index. Both alternatives give infinitely many exponential points.
-/

open Filter MvPolynomial Metric Set
namespace Eac3
open RationalFactor

set_option maxHeartbeats 700000 in
theorem rationalSurface : RationalSurface := by
  intro V F hi hc hd hF h2 _ ht ht'
  have hm := (Surface.coordinate_transcendental hi 0).mpr ht'
  obtain ⟨S,hS,sec⟩ := surface_section hc hi hd hF hm
  obtain ⟨H,hH,htest⟩ := pole_tests hF hS
  have hdeg := Sheet.first_degree_pos hF.1.ne_zero ht
  rw [natDegree_finSuccEquiv] at hdeg
  have hq : Irreducible (X 0 : MvPolynomial (Fin 3) ℂ) :=
    (MvPolynomial.prime_X (i := 0)).irreducible
  obtain ⟨B,N,hB,hh,hu⟩ := Sheet.combine_bounds hF.1 hdeg hq (by simp) H hH
  obtain ⟨A,q,e,hA,him,he,hb,hchart⟩ := ramified_chart hF.1 ht B hB hh
  rcases hchart with ⟨H,h⟩ | ⟨a,g,ha,hae,hg,hg0,hz⟩
  · exact bounded_sheet hc hi hd hF hm (h2 _ (by simp)) hA he h
  obtain ⟨b,δ,c,C,hb0,hbi,hδ,hc',hC,hballs⟩ :=
    pole_balls hA him ha hae hg hg0 hz hh hb hu
  obtain ⟨K,hK,hbound⟩ := htest a (e*N) c C ha hc' hC
  apply infinite_on_balls (V := V) hae hb0 hbi hδ (M := 2*K+1) (by positivity)
  filter_upwards [hballs,hbound,eventually_ge_atTop (1:ℝ)] with R hball hbd hR
  obtain ⟨f,hf,hf'⟩ := hball
  let U := ball ((R:ℂ)^e • b) (δ * R^e)
  have hR0 : 0 < R := by linarith
  let Q := Real.exp (K * R^a)
  have hQ : 1 ≤ Q := Real.one_le_exp_iff.mpr (by positivity)
  have htest' (y) (hy : y ∈ U) (P) (hP : P ∈ S) :
      1 ≤ Q * ‖eval (graph f y) P‖ ∧ ‖eval (graph f y) P‖ ≤ Q := by
    obtain ⟨hl,hh',heq,hbounds⟩ := hf' y hy
    exact hbd _ (f y) heq hl hh' hbounds P hP
  have hn (y) (hy : y ∈ U) (P) (hP : P ∈ S) : eval (graph f y) P ≠ 0 := by
    intro hzero
    have := (htest' y hy P hP).1
    norm_num [hzero] at this
  obtain ⟨G,hG,hsec,hlog⟩ := sec U isOpen_ball (convex_ball _ _)
    ⟨_,mem_ball_self (by positivity)⟩ (graph f) (fun i y hy => graph_analytic (hf y hy) i)
    (fun y hy => (hf' y hy).2.2.1) hn
  exact ⟨G,hG,fun y hy => ⟨f y,hsec y hy⟩,fun y hy i =>
    (hlog y hy Q hQ (htest' y hy) i).trans (log_test_bound hK hR)⟩

end Eac3

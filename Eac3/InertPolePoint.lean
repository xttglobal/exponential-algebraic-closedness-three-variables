/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertT
import Eac3.ConeRootBound
import Eac3.ConeContraction

/-!
# Meeting a nonvertical pole on the exponential graph

An irreducible plane equation involving t, other than t itself, has a
point on the exponential graph avoiding any prescribed curve which
does not contain it. The one-dimensional cone argument applies directly
to the roots, even for a constant nonzero t-coordinate.
-/

open MvPolynomial Set Metric
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 700000 in
theorem pole_point {P Q : TPoly} (hp : Irreducible P) (hd : 0 < P.natDegree)
    (hc : P.coeff 0 ≠ 0) (hq : ¬P ∣ Q) :
    ∃ x : ℂ, evalT x P = 0 ∧ evalT x Q ≠ 0 := by
  classical
  obtain ⟨D,hD,hr⟩ := Sheet.avoid_resultant P Q hp hd.ne' hq
  let S := insert D (P.support.image P.coeff)
  have hS : ∀ p ∈ S, p ≠ 0 := by
    intro p h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact hD
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact Polynomial.mem_support_iff.mp hj
  obtain ⟨a,C,N,hl,ha,hC,hb⟩ := Cone.region_bounds S hS
  let U := Cone.region a
  have hu (z) (hz : z ∈ U) (p) (h : p ∈ S) : eval z p ≠ 0 := by
    obtain ⟨s,hs,hz⟩ := hz
    intro h0
    have := (hb s hs z hz p h).1
    norm_num [h0] at this
  have hreg (z) (hz : z ∈ U) := hr (eval z) (hu z hz D (Finset.mem_insert_self _ _))
  have ho := Cone.region_open a
  have hcv := Cone.region_convex a
  have hne := Cone.region_nonempty a
  obtain ⟨r,hr',hr''⟩ := root_branches ho hcv hne P P.natDegree (fun z hz => (hreg z hz).1)
    (fun z hz => (hreg z hz).2.1) (fun z hz t ht => ((hreg z hz).2.2 t ht).1)
  let i : Fin P.natDegree := ⟨0,hd⟩
  have hroot (z) (hz : z ∈ U) := (hr'' z hz _).mpr ⟨i,rfl⟩
  have hn (z) (hz : z ∈ U) : r i z ≠ 0 := by
    intro h
    have h0 := hroot z hz
    rw [h,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map] at h0
    exact hu z hz _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (Polynomial.mem_support_iff.mpr hc))) h0
  obtain ⟨g,hg,he⟩ := analytic_log_on_convex ho hcv hne (hr' i) hn
  let V : Set (Pt 1) := {v | (P.map (eval (zc v))).eval (wc v 0) = 0 ∧
    (Q.map (eval (zc v))).eval (wc v 0) ≠ 0}
  have hlog := Real.log_nonneg (show 1 ≤ C^2+1 by nlinarith)
  have hcone : Nonempty (ConeData V 1) := by
    refine ⟨{ a := a, ha := hl, ha1 := ha, γ := 1, hγ := one_pos, hγ1 := le_rfl
              q := Real.log (C^2+1) + N, hq := by positivity
              U := U, G := fun z _ => g z
              hd := fun z hz => differentiableAt_pi.mpr fun _ => (hg z hz).differentiableAt
              hcone := Cone.in_region a
              hsec := ?_, hre := ?_ }⟩
    · intro z hz
      refine ⟨?_,by simp⟩
      change (P.map (eval z)).eval (Complex.exp (g z)) = 0 ∧
        (Q.map (eval z)).eval (Complex.exp (g z)) ≠ 0
      rw [he z hz]
      exact ⟨hroot z hz,((hreg z hz).2.2 _ (hroot z hz)).2⟩
    intro s hs z hz j
    have hz' := Cone.in_region a s hs hz
    have hz'' : z ∈ ball (s • a) (2*s) := by
      rw [Complex.coe_smul] at hz
      exact closedBall_subset_ball (by linarith) hz
    refine Cone.root_log hC hs (hreg z hz').2.1 ?_ (w := g z) ?_
    · intro k
      rw [Polynomial.coeff_map]
      intro hk
      have hk' : P.coeff k ≠ 0 := fun h => hk (by rw [h,map_zero])
      exact hb s hs z hz'' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Polynomial.mem_support_iff.mpr hk')))
    · rw [he z hz']
      exact hroot z hz'
  obtain ⟨D'⟩ := hcone
  obtain ⟨z,hz,_⟩ := D'.infinite.nonempty
  refine ⟨z 0,?_⟩
  rw [evalT_eq,evalT_eq,show ![z 0] = z by funext j; fin_cases j; rfl]
  exact hz

end Eac3.Inert

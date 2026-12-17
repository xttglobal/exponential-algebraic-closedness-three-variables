/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeRootBound
import Eac3.ConeSection
import Eac3.ConeContraction

/-!
# The cone data for every positive dimension

Add the two exceptional polynomials, the avoidance polynomial and all
nonzero coefficients to one finite set. The same radial estimates then
keep the projection regular and control the logarithms on every ball.
-/

open MvPolynomial Metric Set

namespace Eac3
open Cone

theorem dominantCone (n : ℕ) [NeZero n] : DominantCone n := by
  classical
  intro V hc hi hd hdom R hR
  obtain ⟨P,Δ,hΔ,-,hrel,hreg⟩ := separatingPolynomials hc hi hd hdom
  obtain ⟨D,hD,himg⟩ := proj_generic_surj hc hi hdom
  let L := Finset.univ.biUnion (fun i => (P i).support.image (P i).coeff)
  let S := insert R (insert Δ (insert D L))
  have hS : ∀ p ∈ S, p ≠ 0 := by
    intro p hp
    simp only [S, L, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at hp
    rcases hp with rfl | rfl | rfl | ⟨i,-,j,hj,rfl⟩
    · exact hR
    · exact hΔ
    · exact hD
    · exact Polynomial.mem_support_iff.mp hj
  obtain ⟨a,Q,N,hl,ha,hQ,hbounds⟩ := region_bounds S hS
  have hav (z) (hz : z ∈ region a) (p) (hp : p ∈ S) : eval z p ≠ 0 := by
    obtain ⟨s,hs,hz⟩ := hz
    have h := (hbounds s hs z hz p hp).1
    intro he
    norm_num [he] at h
  have hr (z) (hz : z ∈ region a) := hreg z (hav z hz Δ (by simp [S]))
  obtain ⟨G,hG,hsec⟩ := analytic_section hc (region_open a) (region_convex a) (region_nonempty a)
    P hrel (fun z hz => himg z (hav z hz D (by simp [S]))) hr
  have hq := Real.log_nonneg (show 1 ≤ Q^2+1 by nlinarith)
  refine ⟨⟨a,hl,ha,1,by norm_num,le_rfl,Real.log (Q^2+1) + N,by positivity,region a,G,hG,
    in_region a,fun z hz => ⟨hsec z hz, hav z hz R (by simp [S])⟩,?_⟩⟩
  intro s hs z hz i
  have hu := in_region a s hs hz
  have hz' : z ∈ ball (s • a) (2*s) := by
    rw [Complex.coe_smul] at hz
    exact closedBall_subset_ball (by linarith) hz
  apply root_log (N := N) hQ hs (hr z hu i).2.1 _ (hrel _ (hsec z hu) i)
  intro j
  rw [Polynomial.coeff_map]
  intro hj
  apply hbounds s hs z hz'
  have hc' : (P i).coeff j ≠ 0 := fun he => hj (by rw [he,map_zero])
  have hl' : (P i).coeff j ∈ L := Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr hc')⟩
  simp [S,hl']

theorem dense_exponential (n : ℕ) [NeZero n] : DominantAvoidance n := dominantOfCone n (dominantCone n)

end Eac3

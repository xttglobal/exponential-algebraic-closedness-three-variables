/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegSelect
import Eac3.LocalFixed

/-!
# Completing the exponential equations on a sheared ball

After subtracting the two rational slopes times the first coordinate,
the two logarithms have small real parts. The local fixed point lemma
then enforces both remaining exponential equations.
-/

namespace Eac3.Leg
noncomputable section

open Surface Metric

variable {V : Set (Pt 3)} {a : Plane} {Z : Plane → Fin 3 → ℂ}
  {P Q : Equation} {b c : ℚ} {k l : ℕ} {L r : ℝ}

lemma error_log {u v : ℂ} (b : ℚ) :
    ErrorAt b u.re (Complex.exp v) = |(v - b * u).re| := by
  simp [ErrorAt,Complex.norm_exp,Complex.mul_re]

lemma shifted_exp {u z t v : ℂ} (h : z = t + u)
    (he : Complex.exp t = Complex.exp (v - u)) : Complex.exp z = Complex.exp v := by
  rw [h,Complex.exp_add,he,← Complex.exp_add,sub_add_cancel]

theorem fixed (hc : IsClosedG V) (ha : ∀ i, (a i).re = 0) (hL : 0 < L)
    (hr : 8 * (L + Real.pi + 1) ≤ r)
    (hZ : ∀ i, AnalyticOnNhd ℂ (fun z => Z z i) (ball a (2 * r)))
    (hz : ∀ z ∈ ball a (2 * r), Z z 1 = z 0 + b * Z z 0 ∧ Z z 2 = z 1 + c * Z z 0)
    (hj : ∀ z ∈ ball a (2 * r), Joint V P Q k l b c (expBase (Z z)) (Z z 0).re L) :
    ∃ z ∈ ball a (2 * r), ExpPt V (Z z) := by
  have hr0 : 0 < r := by linarith [Real.pi_pos]
  have hne : (ball a (2 * r)).Nonempty := ⟨a,mem_ball_self (by positivity)⟩
  obtain ⟨s,t,hs,ht,h⟩ := select_pair hc isOpen_ball (convex_ball _ _) hne hZ hL hj
  obtain ⟨f,hf,hef⟩ := analytic_log_on_convex isOpen_ball (convex_ball _ _) hne hs
    (fun z hh => (h z hh).2.1)
  obtain ⟨g,hg,heg⟩ := analytic_log_on_convex isOpen_ball (convex_ball _ _) hne ht
    (fun z hh => (h z hh).2.2.1)
  let G : Plane → Plane := fun z => ![f z - b * Z z 0,g z - c * Z z 0]
  have hd (z) (hh : z ∈ ball a (2 * r)) : DifferentiableAt ℂ G z := by
    refine differentiableAt_pi.mpr fun i => ?_
    fin_cases i
    · exact (hf z hh).differentiableAt.sub ((hZ 0 z hh).differentiableAt.const_mul (b : ℂ))
    · exact (hg z hh).differentiableAt.sub ((hZ 0 z hh).differentiableAt.const_mul (c : ℂ))
  have hre (z) (hh : z ∈ ball a (2 * r)) (i) : |(G z i).re| ≤ L := by
    obtain ⟨h1,h2⟩ := (h z hh).2.2.2
    rw [← hef z hh,error_log] at h1
    rw [← heg z hh,error_log] at h2
    fin_cases i
    · exact h1
    · exact h2
  obtain ⟨z,hz',he⟩ := local_exp_fixed ha hL.le hr hd hre
  have hzb : z ∈ ball a (2 * r) := closedBall_subset_ball (by linarith : r < 2*r) hz'
  obtain ⟨h1,h2⟩ := hz z hzb
  have he1 : Complex.exp (Z z 1) = s z :=
    (shifted_exp (v := f z) h1 (congrFun he 0)).trans (hef z hzb)
  have he2 : Complex.exp (Z z 2) = t z :=
    (shifted_exp (v := g z) h2 (congrFun he 1)).trans (heg z hzb)
  have he' : mk (Z z) (cexp (Z z)) = complete (expBase (Z z)) ![s z,t z] := by
    funext i
    rcases i with (i|i)
    · rfl
    fin_cases i
    · rfl
    · exact he1
    · exact he2
  refine ⟨z,hzb,?_⟩
  rw [ExpPt,he']
  exact (h z hzb).1

end
end Eac3.Leg

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeBranches
import Eac3.GraphSelection
import Eac3.Separate

/-!
# Logarithms of a section of a dominant projection

A common open set suffices for the individual coordinate polynomials.
Analytic continuation chooses a tuple of roots lying in the variety.
-/

open MvPolynomial Set

namespace Eac3.Cone

variable {n : ℕ} {V : Set (Pt n)} {U : Set (Fin n → ℂ)}

lemma simple_eval {p : Polynomial ℂ} (hp : p.Separable) (w : ℂ) (hw : p.eval w = 0) :
    p.derivative.eval w ≠ 0 := by
  rw [← Polynomial.eval₂_id] at hw ⊢
  exact hp.eval₂_derivative_ne_zero _ hw

lemma analytic_section (hc : IsClosedG V) (ho : IsOpen U) (hv : Convex ℝ U) (hne : U.Nonempty)
    (P : Fin n → Polynomial (MvPolynomial (Fin n) ℂ))
    (hrel : ∀ x ∈ V, ∀ i, ((P i).map (eval (zc x))).IsRoot (wc x i))
    (himage : ∀ z ∈ U, ∃ w, mk z w ∈ V)
    (hgood : ∀ z ∈ U, ∀ i, let q := (P i).map (eval z);
                            q.natDegree = (P i).natDegree ∧ q ≠ 0 ∧ q.Separable ∧ q.coeff 0 ≠ 0) :
    ∃ G : (Fin n → ℂ) → (Fin n → ℂ), (∀ z ∈ U, DifferentiableAt ℂ G z) ∧
      ∀ z ∈ U, mk z (cexp (G z)) ∈ V := by
  choose r hr he using fun i => root_branches ho hv hne (P i) (P i).natDegree
    (fun z hz => (hgood z hz i).1) (fun z hz => (hgood z hz i).2.1)
    (fun z hz => simple_eval (hgood z hz i).2.2.1)
  have hnz : ∀ z ∈ U, ∀ i j, r i j z ≠ 0 := by
    intro z hz i j h
    apply (hgood z hz i).2.2.2
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact (he i z hz 0).mpr ⟨j,h⟩
  have hcov (z) (hz : z ∈ U) :
      ∃ b : ∀ i, Fin (P i).natDegree, mk z (fun i => r i (b i) z) ∈ V := by
    obtain ⟨w,hw⟩ := himage z hz
    choose b hb using fun i => (he i z hz (w i)).mp (hrel _ hw i)
    exact ⟨b,by rwa [show (fun i => r i (b i) z) = w from funext hb]⟩
  obtain ⟨b,hb⟩ := select_analytic_branch (d := fun i => (P i).natDegree) hc ho hv hne r hr hcov hnz
  choose g hg hexp using fun i => analytic_log_on_convex ho hv hne (hr i (b i))
    (fun z hz => hnz z hz i (b i))
  refine ⟨fun z i => g i z, fun z hz => differentiableAt_pi.mpr fun i =>
    (hg i z hz).differentiableAt, ?_⟩
  intro z hz
  have heq : cexp (fun i => g i z) = fun i => r i (b i) z := funext fun i => hexp i z hz
  rw [heq]
  exact hb z hz

end Eac3.Cone

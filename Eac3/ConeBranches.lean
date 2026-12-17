/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeCover
import Eac3.ConeRootLocal
import Eac3.ConeLog

/-!
# Analytic roots on convex domains

The zero set of the specialized polynomial forms a covering over the
open set where the degree is constant and every root is simple. Lift
all roots from one base point. Each continuous lift is analytic by
local uniqueness in the implicit function theorem.
-/

open MvPolynomial Set

namespace Eac3

/-- A polynomial family with only simple roots and fixed degree on an
open convex domain admits a global analytic enumeration of its roots. -/
theorem root_branches {n : ℕ} {U : Set (Fin n → ℂ)}
    (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    (P : Polynomial (MvPolynomial (Fin n) ℂ)) (d : ℕ)
    (hd : ∀ z ∈ U, (P.map (eval z)).natDegree = d)
    (hn : ∀ z ∈ U, P.map (eval z) ≠ 0)
    (hs : ∀ z ∈ U, ∀ w : ℂ, (P.map (eval z)).eval w = 0 →
      (P.map (eval z)).derivative.eval w ≠ 0) :
    ∃ r : Fin d → (Fin n → ℂ) → ℂ, (∀ i, AnalyticOnNhd ℂ (r i) U) ∧
      ∀ z ∈ U, ∀ w : ℂ, (P.map (eval z)).eval w = 0 ↔ ∃ i, r i z = w := by
  let F := fun z w => (P.map (eval z)).eval w = 0
  have hcov : IsCoveringMapOn (Branches.proj F) U := by
    intro x hx
    obtain ⟨W,hxW,hW,b,hb,hi,he⟩ := Branches.local_enum P ho hd hn hs hx
    exact (Branches.evenly_covered (F := F) x hxW hW b hb hi he).to_isEvenlyCovered_preimage
  have hsc : IsSimplyConnected U := by
    have := hc.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace U)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,_,hb⟩ := Branches.roots_enum _ (hd x hx) (hn x hx) (hs x hx)
  obtain ⟨r,hr,he⟩ := Branches.global_sections ho hsc hcov ⟨x,hx⟩ b hb
  exact ⟨r,fun i => Branches.analytic_root ho hs (hr i)
    (fun z hz => (he z hz _).mpr ⟨i,rfl⟩),he⟩

end Eac3

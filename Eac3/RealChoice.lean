/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealLines
import Eac3.RealApproximation

/-!
# Choosing the free character after fixing the coefficient tests

The finite set of polynomial tests depends only on the surface and the
pair relations. After choosing an irrational gradient, preserve all
pairwise determinant signs using a single primitive character.
-/

namespace Eac3.RealCase
open Leg

theorem character_lines {V : Set (Pt 3)} {F : AddPoly}
    (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hh : 2 ≤ hv V hi) :
    ∃ H : Finset AddPoly, (∀ G ∈ H, ¬ F ∣ G) ∧ ∀ g : Fin 2 → ℝ, (∃ i, Irrational (g i)) →
      ∃ (m : Row) (T : Finset Pair) (K : ℝ), Primitive m ∧ m ∉ Mv V hi ∧
        1 ≤ K ∧ Lines V H g m T K := by
  obtain ⟨H,T,C,hH,hT,hC,hr⟩ := two_balances hc hi hd hF hh
  refine ⟨H,hH,fun g hg => ?_⟩
  let rows := fun t : Pair => (t.1.1,t.2.1)
  have hs : ∀ P ∈ T.image rows, Independent P.1 P.2 := by
    intro P hP
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hP
    exact hT t ht
  obtain ⟨m,hm,hn,ha⟩ := approximate hi hc.1 hh g hg (T.image rows) hs
  obtain ⟨K,hK,hL⟩ := get_lines (g := g) (m := m) hC hr
    (fun t ht => ha (rows t) (Finset.mem_image_of_mem rows ht))
  exact ⟨m,T,K,hm,hn,hK,hL⟩

end Eac3.RealCase

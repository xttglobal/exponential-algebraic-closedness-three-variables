/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Hyp

/-!
# The relative closure of the projected variety is irreducible
-/

open MvPolynomial

namespace Eac3

/-- The coordinate inclusion behind `π`. -/
def pg : Fin 2 ⊕ Fin 2 → Fin 3 ⊕ Fin 3 := Sum.map Fin.castSucc Fin.castSucc

lemma proj_eq (x : Pt 3) : proj x = x ∘ pg := by
  funext i; cases i <;> rfl

lemma Iv_proj (V : Set (Pt 3)) : Iv (proj '' V) = (Iv V).comap (rename pg) := by
  ext f
  simp only [Ideal.mem_comap, Iv, mem_vanishingIdeal_iff, Set.forall_mem_image, aeval_eq_eval]
  refine forall₂_congr fun x _ => ?_
  rw [eval_rename, proj_eq]

lemma Iv_closG {k : ℕ} (S : Set (Pt k)) (hS : S ⊆ torus k) : Iv (closG S) = Iv S := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono fun x hx => ⟨hS hx, fun f hf => eval_mem_of_mem_Iv' hf hx⟩
  · intro f hf
    refine mem_vanishingIdeal_iff.mpr fun x hx => ?_
    simpa using hx.2 f hf
where
  eval_mem_of_mem_Iv' {f : Poly k} (hf : f ∈ Iv S) {x : Pt k} (hx : x ∈ S) : eval x f = 0 := by
    have := (mem_vanishingIdeal_iff.mp hf) x hx
    simpa using this

lemma closG_closed {k : ℕ} (S : Set (Pt k)) (hS : S ⊆ torus k) : IsClosedG (closG S) := by
  refine ⟨fun x hx => hx.1, fun x hx h => ⟨hx, fun f hf => h f ?_⟩⟩
  rw [Iv_closG S hS]; exact hf

lemma proj_torus {V : Set (Pt 3)} (hV : V ⊆ torus 3) : proj '' V ⊆ torus 2 := by
  rintro _ ⟨x, hx, rfl⟩ i
  exact hV hx _

lemma closG_irred {V : Set (Pt 3)} (hV : V ⊆ torus 3) (hI : IsIrred V) : IsIrred (closG (proj '' V)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hI.1
    exact ⟨proj x, proj_torus hV ⟨x, hx, rfl⟩, fun f hf => by
      have := (mem_vanishingIdeal_iff.mp hf) (proj x) ⟨x, hx, rfl⟩
      simpa using this⟩
  · rw [Iv_closG _ (proj_torus hV), Iv_proj]
    have := hI.2
    exact Ideal.comap_isPrime _ _

end Eac3

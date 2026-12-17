/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegNormal

/-!
# Preserving finitely many signs over the rationals

Choose a rational basis of the reals. On the finitely many linear
forms to be tested, evaluation depends continuously on the images of
the basis elements. Rational images can therefore preserve all signs.
-/

open Filter Topology
noncomputable section
namespace Eac3.RealCase

private lemma rational_signs_aux {ι : Type} (b : Module.Basis ι ℚ ℝ) (T : Finset ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ t ∈ T, ∃ s : ℝ, 0 < s ∧ t = s * (f t : ℝ) := by
  classical
  let F := fun (t : ℝ) (y : ι → ℝ) => b.constr ℚ y t
  have hcont (t) : Continuous (F t) := by
    simp only [F,Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hid (t) : F t b = t := by
    have he : b.constr ℚ (⇑b) = LinearMap.id := b.constr_eq ℚ (fun _ => rfl)
    simp [F,he]
  have hne : ∀ᶠ y in 𝓝 (⇑b), ∀ t ∈ T, t ≠ 0 → 0 < t * F t y := by
    rw [eventually_all_finset]
    intro t ht
    by_cases h : t = 0
    · exact Eventually.of_forall fun _ hh => (hh h).elim
    have hp : 0 < t * F t b := by rw [hid]; exact mul_self_pos.mpr h
    exact ((continuousAt_const.mul (hcont t).continuousAt).eventually (lt_mem_nhds hp)).mono
      fun _ hy _ => hy
  have hd : DenseRange (fun r : ι → ℚ => fun i => (r i : ℝ)) :=
    DenseRange.piMap (f := fun _ => ((↑) : ℚ → ℝ)) (fun _ => Rat.denseRange_cast)
  obtain ⟨_,hy,⟨r,rfl⟩⟩ := mem_closure_iff_nhds.mp (hd (⇑b)) _ hne
  let f := b.constr ℚ r
  refine ⟨f,fun t ht => ?_⟩
  by_cases h : t = 0
  · exact ⟨1,one_pos,by simp [h]⟩
  have he : F t (fun i => (r i : ℝ)) = (f t : ℝ) := by
    simp [F,f,Module.Basis.constr_apply,Finsupp.sum,Rat.smul_def]
  have hp := hy t ht h
  rw [he] at hp
  have hn : (f t : ℝ) ≠ 0 := right_ne_zero_of_mul hp.ne'
  refine ⟨t / f t,?_,(div_mul_cancel₀ _ hn).symm⟩
  rcases mul_pos_iff.mp hp with h'|h'
  · exact div_pos h'.1 h'.2
  · exact div_pos_of_neg_of_neg h'.1 h'.2

theorem rational_signs (T : Finset ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ t ∈ T, ∃ s : ℝ, 0 < s ∧ t = s * (f t : ℝ) :=
  rational_signs_aux (Module.Free.chooseBasis ℚ ℝ) T

end Eac3.RealCase

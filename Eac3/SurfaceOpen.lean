/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CurveImage
import Eac3.Quotient
import Eac3.Field

/-!
# The open part of the quotient contained in the projection

Use the product of the torus coordinates to specify the affine open in
the source. Chevalley's theorem gives a principal open in the target. Its
complement is cut out by one nonzero element in a domain, so loses at
least one dimension.
-/

namespace Eac3.Surface

open MvPolynomial

lemma proj_open {V : Set (Pt 3)} (hc : IsClosedG V) (hi : IsIrred V) :
    ∃ g : Poly 2, g ∉ Iv (proj '' V) ∧
      ∀ y ∈ closG (proj '' V), eval y g ≠ 0 → y ∈ proj '' V := by
  let d : Poly 3 := ∏ i : Fin 3, X (.inr i)
  have hd (x : Pt 3) : eval x d ≠ 0 ↔ x ∈ torus 3 := by
    simp [d, Finset.prod_ne_zero_iff, torus, wc]
  have hd' : d ∉ Iv V := by
    obtain ⟨x,hx⟩ := hi.1
    exact fun h => (hd x).mpr (hc.1 hx) (eval_mem_of_mem_Iv h hx)
  let p : Fin 2 ⊕ Fin 2 → Poly 3 := fun i => X (pg i)
  have he : (fun x : Pt 3 => fun i => eval x (p i)) = proj := by
    funext x i
    rw [proj_eq]
    simp [p]
  have ho := dense_open_image hi.2 p d hd'
  dsimp only at ho
  rw [he] at ho
  obtain ⟨g,hg,hgo⟩ := ho
  refine ⟨g,hg, fun y hy hy' => ?_⟩
  have hy0 : y ∈ zeroLocus ℂ (vanishingIdeal ℂ (proj '' V)) := by
    apply mem_zeroLocus_iff.mpr
    intro q hq
    rw [aeval_eq_eval]
    exact hy.2 q hq
  obtain ⟨x,hx,hx',he'⟩ := hgo y hy0 hy'
  refine ⟨x,hc.2 _ ((hd x).mp hx') ?_,(congrFun he x).symm.trans he'⟩
  intro q hq
  simpa only [aeval_eq_eval] using (mem_zeroLocus_iff.mp hx) q hq

lemma dim_drop {n : ℕ} {S T : Set (Pt n)} (hS : IsIrred S) (h : T ⊆ S)
    {g : Poly n} (hg : g ∉ Iv S) (hT : g ∈ Iv T) : dim T + 1 ≤ dim S := by
  let _ := hS.2
  have hle : Iv S ≤ Iv T := vanishingIdeal_anti_mono h
  have hz : Ideal.Quotient.mk (Iv S) g ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hg
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) (mem_nonZeroDivisors_iff_ne_zero.mpr hz) ?_
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hT

lemma exceptional_set {V : Set (Pt 3)} (hc : IsClosedG V) (hi : IsIrred V)
    (hd : dim (closG (proj '' V)) = 2) :
    ∃ T : Set (Pt 2), IsClosedG T ∧ T ⊆ closG (proj '' V) ∧ dim T ≤ 1 ∧
      closG (proj '' V) \ T ⊆ proj '' V := by
  obtain ⟨g,hg,ho⟩ := proj_open hc hi
  let S := closG (proj '' V)
  let T := {y ∈ S | eval y g = 0}
  have hts : T ⊆ S := fun _ hy => hy.1
  have hs : IsClosedG S := closG_closed _ (proj_torus hc.1)
  have hgt : g ∈ Iv T := by
    apply mem_vanishingIdeal_iff.mpr
    intro y hy
    rw [aeval_eq_eval]
    exact hy.2
  refine ⟨T,⟨hts.trans hs.1, ?_⟩,hts,?_,?_⟩
  · intro y hy h
    exact ⟨hs.2 y hy (fun q hq => h q (vanishingIdeal_anti_mono hts hq)), h g hgt⟩
  · have hgs : g ∉ Iv S := by
      unfold S
      rwa [Iv_closG _ (proj_torus hc.1)]
    have hl := dim_drop (closG_irred hc.1 hi) hts hgs hgt
    rw [hd] at hl
    generalize dim T = d at hl ⊢
    induction d using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe d =>
      have h : d + 1 ≤ 1 + 1 := by
        apply WithBot.coe_le_coe.mp
        norm_num
        exact hl
      exact_mod_cast (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h
  · rintro y ⟨hy,hn⟩
    exact ho y hy (fun h => hn ⟨hy,h⟩)

end Eac3.Surface

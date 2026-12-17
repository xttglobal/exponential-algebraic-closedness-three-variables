/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegReduction
import Eac3.RealLarge
import Eac3.RealChoice

/-!
# Uniform data for the real surface case

First list the open conditions for each possible primitive character.
A single limiting tangent plane works for all these lists. Its normal
then determines the character for the strip. The strip width, the
derivative constants and the finite family of lines are fixed before
the radius and the target accuracy are specified.
-/

open Metric MvPolynomial
noncomputable section
namespace Eac3.RealCase
open Leg

set_option maxHeartbeats 950000

lemma degree_at_zero {q : AddPoly} (h : ∀ b c : ℚ, 0 < (shear b c q).degreeOf 0) :
    0 < q.degreeOf 0 := by
  have he : shear 0 0 q = q := by
    apply MvPolynomial.funext
    intro z
    rw [eval_shear,show shift 0 0 z = z by funext i; fin_cases i <;> simp [shift]]
  simpa only [he] using h 0 0

lemma primitive_first : Primitive (Pi.single 0 1 : Row) := by
  intro d h
  exact isUnit_of_dvd_one (by simpa using h 0)

theorem real_charts {V : Set (Pt 3)} {F q : AddPoly} (hi : IsIrred V)
    (hc : IsClosedG V) (hd : dim V = 3) (hF : DenseIn V F)
    (hh : 2 ≤ hv V hi) (hm : Pi.single 0 1 ∉ Mv V hi)
    (hq : Irreducible q) (hdvd : q ∣ topForm F) (hs : ¬ SparseReal q)
    (hn : ∀ m, m ≠ 0 → ¬ Associated q (linForm m)) (hdeg : 0 < q.degreeOf 0) :
    ∃ (H : Finset AddPoly) (g : Fin 2 → ℝ) (m : Row) (T : Finset Pair) (C ξ K J : ℝ),
      (∃ i, Irrational (g i)) ∧ 1 ≤ C ∧ Lines V H g m T C ∧ 0 < ξ ∧ 1 ≤ K ∧ 0 < J ∧
      ∀ (D η B : ℝ), 0 < D → 0 < η →
      ∃ (a : YSpace) (L : YSpace → ℂ) (W : LogMap) (r M : ℝ),
        (∀ i, (a i).re = 0) ∧ B+r < ‖a‖ ∧ 1 ≤ M ∧ D*M < r ∧ |(L a).re| ≤ M ∧
        Good H (sheet L a) M ∧ AnalyticOnNhd ℂ L (ball a r) ∧
        (∀ u ∈ ball a r, ∀ v ∈ ball a r,
          ‖L u - L v - ∑ i, (g i : ℂ)*(u i - v i)‖ ≤ η*‖u-v‖) ∧
        Lifted V m L a r ξ M K J W := by
  classical
  obtain ⟨H,hH,hchoose⟩ := character_lines hc hi hd hF hh
  let I := {m : Row // Primitive m ∧ m ∉ Mv V hi}
  have : Nonempty I := ⟨⟨Pi.single 0 1,primitive_first,hm⟩⟩
  choose S ξ ε K J hS hξ hε hK hJ hsec using fun i : I =>
    lifted_section hc hi hd hF i.property.1 i.property.2
  have hok : ∀ i, ∀ G ∈ S i ∪ H, ¬ F ∣ G := by
    intro i G h
    exact (Finset.mem_union.mp h).elim (hS i G) (hH G)
  obtain ⟨g,hg,hpatch⟩ := large_patches hF.1 hq hdvd hdeg hs hn (fun i => S i ∪ H) hok
  obtain ⟨m,T,C,hp,hm',hC,hl⟩ := hchoose g hg
  let i : I := ⟨m,hp,hm'⟩
  refine ⟨H,g,m,T,C,ξ i,K i,J i,hg,hC,hl,hξ i,hK i,hJ i,fun D η B hD hη => ?_⟩
  obtain ⟨a,L,r,M,ha,hB,hM,hr,hL,hp',hA,hΔ⟩ := hpatch i D (ε i) η B hD (hε i) hη
  have hr' := lt_trans (mul_pos hD (by linarith : 0 < M)) hr
  obtain ⟨W,hW⟩ := hsec i L a r M hr' hM (hp'.mono Finset.subset_union_left le_rfl) hA
  refine ⟨a,L,W,r,M,ha,hB,hM,hr,hL,?_,hA,hΔ,hW⟩
  intro G hG
  obtain ⟨h1,h2,_⟩ := hp'.2.2 G (Finset.mem_union_right _ hG)
  exact ⟨h1,h2⟩

lemma unbounded_sheet {V : Set (Pt 3)}
    (h : ∀ B : ℝ, ∃ (a : YSpace) (r : ℝ) (L : YSpace → ℂ), B+r < ‖a‖ ∧
      ∃ y ∈ ball a r, ExpPt V (sheet L y)) : InfExp V := by
  intro hf
  obtain ⟨B,hB⟩ := (hf.image (fun x => ‖(Fin.tail x : YSpace)‖)).bddAbove
  obtain ⟨a,r,L,ha,y,hy,hpt⟩ := h B
  have hle : ‖(Fin.tail (sheet L y) : YSpace)‖ ≤ B := hB ⟨_,hpt,rfl⟩
  rw [sheet,Fin.tail_cons] at hle
  rw [mem_ball,dist_eq_norm,norm_sub_rev] at hy
  linarith [norm_le_norm_sub_add a y]

end Eac3.RealCase

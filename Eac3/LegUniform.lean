/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegProfile
import Eac3.LegLift
import Eac3.LegDominant

/-!
# Uniform root estimates on the surface projection

For either remaining torus coordinate every root of a fixed separable
equation has one of finitely many slopes. For any nonvanishing auxiliary
polynomial on the variety there is a single slope attained on every
eligible fibre.
-/

namespace Eac3.Leg
noncomputable section

open MvPolynomial Surface

abbrev Equation := Polynomial BasePoly

def Estimates (F : AddPoly) (S : Finset BasePoly) (y : SurfaceIndex → ℂ) (u L : ℝ) : Prop :=
  ∀ D ∈ S, (eval y D ≠ 0 ↔ (active F D).Nonempty) ∧
    ((active F D).Nonempty → |Real.log ‖eval y D‖ - weight F D * u| ≤ L)

open Classical in
def terms (F : AddPoly) (P : Equation) : Finset ℕ :=
  P.support.filter fun i => (active F (P.coeff i)).Nonempty

def weights (F : AddPoly) (P : Equation) : ℕ → ℕ := fun i => weight F (P.coeff i)

open Classical in
def controls (P : Equation) (D : BasePoly) : Finset BasePoly := insert D (P.support.image P.coeff)

variable {V : Set (Pt 3)} {F : AddPoly} {P : Equation} {D : BasePoly}
  {y : SurfaceIndex → ℂ} {u L : ℝ}

lemma Estimates.mono {S T : Finset BasePoly} (h : Estimates F T y u L) (hs : S ⊆ T) :
    Estimates F S y u L := fun p hp => h p (hs hp)

lemma coeff_bounds (hF : DenseIn V F) (hD : D ∉ vanishingIdeal ℂ (surfaceProj '' V))
    (h : Estimates F (controls P D) y u L) :
    eval y D ≠ 0 ∧ (P.map (eval y)).support = terms F P ∧
      ∀ i ∈ terms F P, |Real.log ‖(P.map (eval y)).coeff i‖ - weights F P i * u| ≤ L := by
  classical
  have hh (i : ℕ) (hi : i ∈ P.support) := h (P.coeff i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))
  refine ⟨(h D (Finset.mem_insert_self _ _)).1.mpr (active_nonempty hF hD),?_,?_⟩
  · ext i
    rw [terms,Finset.mem_filter,Polynomial.mem_support_iff,Polynomial.coeff_map]
    by_cases hi : i ∈ P.support
    · rw [and_iff_right hi]
      exact (hh i hi).1
    · have hz := not_not.mp (mt Polynomial.mem_support_iff.mpr hi)
      simp [hi,hz]
  · intro i hi
    obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hi
    rw [Polynomial.coeff_map]
    exact (hh i hi).2 ha

def Near (A : Finset ℚ) (u L : ℝ) (x : ℂ) : Prop :=
  ∃ a ∈ A, |Real.log ‖x‖ - (a : ℝ) * u| ≤ L

def RegularRoots (p : Polynomial ℂ) (k : ℕ) (A : Finset ℚ) (u L : ℝ) : Prop :=
  p.natDegree = k ∧ p.Separable ∧ ∀ x, p.IsRoot x → x ≠ 0 ∧ Near A u L x

lemma Near.mono {A : Finset ℚ} {M : ℝ} {x : ℂ} (h : Near A u L x) (he : L ≤ M) :
    Near A u M x := by
  obtain ⟨a,ha,hh⟩ := h
  exact ⟨a,ha,hh.trans he⟩

lemma RegularRoots.mono {p : Polynomial ℂ} {k : ℕ} {A : Finset ℚ} {M : ℝ}
    (h : RegularRoots p k A u L) (he : L ≤ M) : RegularRoots p k A u M :=
  ⟨h.1,h.2.1,fun x hx => ⟨(h.2.2 x hx).1,(h.2.2 x hx).2.mono he⟩⟩

theorem coordinate_roots (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi) (i : Fin 3) :
    ∃ (P : Equation) (k : ℕ) (A : Finset ℚ) (S : Finset BasePoly) (C : ℝ), 0 ≤ C ∧
      (∀ x ∈ V, (P.map (eval (surfaceProj x))).IsRoot (wc x i)) ∧
      ∀ (y : SurfaceIndex → ℂ) (u L : ℝ), eval (fun j => y (.inl j)) F = 0 →
        Estimates F S y u L → RegularRoots (P.map (eval y)) k A u (2 * L + C) := by
  obtain ⟨P,D,k,hD,hr,hgood⟩ := sep_coord hc hi hd hF hm i
  refine ⟨P,k,slopes (terms F P) (weights F P),controls P D,Real.log (terms F P).card,
    Real.log_natCast_nonneg _,hr,?_⟩
  intro y u L hy he
  obtain ⟨hD',hs,hb⟩ := coeff_bounds hF hD he
  obtain ⟨hk,hp,hsep,h0⟩ := hgood y (proj_locus hi hF hm hy) hD'
  refine ⟨hk,hsep,fun x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h0 ((Polynomial.coeff_zero_eq_eval_zero _).trans hx)
  rw [← hs] at hb ⊢
  exact ⟨hx0,near_slope hp hx hx0 hb⟩

theorem auxiliary_root (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi)
    (Y : Poly 3) (hY : ∀ x ∈ V, eval x Y ≠ 0) :
    ∃ (a : ℚ) (S : Finset BasePoly) (C : ℝ), 0 ≤ C ∧
      ∀ (y : SurfaceIndex → ℂ) (u L : ℝ), eval (fun j => y (.inl j)) F = 0 →
        0 ≤ u → 0 ≤ L → Estimates F S y u L →
        ∃ x ∈ V, surfaceProj x = y ∧ |Real.log ‖eval x Y‖ - (a : ℝ) * u| ≤ 2 * L + C := by
  obtain ⟨P,D,k,hD,hk,_,hgood⟩ := all_roots_lift hc hi hd hF hm Y
  obtain ⟨a,C,hC,hmax⟩ := dominant_slope (terms F P) (weights F P) k
  refine ⟨a,controls P D,C,hC,?_⟩
  intro y u L hy hu hL he
  obtain ⟨hD',hs,hb⟩ := coeff_bounds hF hD he
  obtain ⟨hp,hlift⟩ := hgood y (proj_locus hi hF hm hy) hD'
  have h0 : (P.map (eval y)).coeff 0 ≠ 0 := by
    intro h
    rw [Polynomial.coeff_zero_eq_eval_zero] at h
    obtain ⟨x,hx,_,hx'⟩ := hlift 0 h
    exact hY _ hx hx'
  obtain ⟨v,hv,_,he'⟩ := hmax _ _ _ hu hL hs hp hk h0 hb
  obtain ⟨x,hx,hproj,hval⟩ := hlift v hv
  exact ⟨x,hx,hproj,hval.symm ▸ he'⟩

end
end Eac3.Leg

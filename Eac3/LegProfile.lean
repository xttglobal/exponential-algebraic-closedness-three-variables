/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegGrowth
import Eac3.SurfaceProjection

/-!
# Polynomial growth over the additive surface

The active powers of the free torus coordinate are those whose coefficients
do not vanish identically on the additive surface. Their largest index is
the weight. Only finitely many additive polynomials need estimates.
-/

namespace Eac3.Leg
noncomputable section

open MvPolynomial Filter

abbrev AddPoly := MvPolynomial (Fin 3) ℂ
abbrev BasePoly := MvPolynomial SurfaceIndex ℂ

def base (z : Fin 3 → ℂ) (t : ℂ) : SurfaceIndex → ℂ := Sum.elim z (fun _ => t)

def expand (D : BasePoly) : Polynomial AddPoly :=
  optionEquivLeft ℂ (Fin 3) (rename (Sum.elim some fun _ => none) D)

lemma eval_expand (z : Fin 3 → ℂ) (t : ℂ) (D : BasePoly) :
    eval (base z t) D = ((expand D).map (eval z)).eval t := by
  have he : (fun i : Option (Fin 3) => i.elim t z) ∘
      (Sum.elim some fun _ : Unit => none) = base z t := by
    funext i
    cases i <;> rfl
  unfold expand
  rw [← optionEquivLeft_elim_eval,eval_rename,he]

open Classical in
def active (F : AddPoly) (D : BasePoly) : Finset ℕ :=
  (expand D).support.filter fun i => ¬ F ∣ (expand D).coeff i

def weight (F : AddPoly) (D : BasePoly) : ℕ := (active F D).sup id

lemma deg_support {A : Type} [Semiring A] (p : Polynomial A) :
    p.natDegree = p.support.sup id := by
  by_cases hp : p = 0
  · simp [hp]
  refine le_antisymm (Finset.le_sup (f := id) (Polynomial.natDegree_mem_support_of_ne_zero hp)) ?_
  exact Finset.sup_le fun i hi => Polynomial.le_natDegree_of_mem_supp _ hi

lemma mem_active {F : AddPoly} {D : BasePoly} {i : ℕ} :
    i ∈ active F D ↔ ¬ F ∣ (expand D).coeff i := by
  classical
  simp only [active,Finset.mem_filter,Polynomial.mem_support_iff]
  exact ⟨And.right,fun h => ⟨fun he => h (he ▸ dvd_zero _),h⟩⟩

lemma eval_inactive {F : AddPoly} {D : BasePoly} {z : Fin 3 → ℂ}
    (hz : eval z F = 0) {i : ℕ} (hi : i ∉ active F D) :
    eval z ((expand D).coeff i) = 0 := by
  obtain ⟨p,hp⟩ := not_not.mp (mt mem_active.mpr hi)
  rw [hp,map_mul,hz,zero_mul]

lemma active_nonempty {V : Set (Pt 3)} {F : AddPoly} {D : BasePoly}
    (hF : DenseIn V F) (hD : D ∉ vanishingIdeal ℂ (surfaceProj '' V)) :
    (active F D).Nonempty := by
  by_contra h
  apply hD
  rw [mem_vanishingIdeal_iff,Set.forall_mem_image]
  intro x hx
  have hf : F ∈ vanishingIdeal ℂ (zc '' V) := hF.2.symm ▸ Ideal.subset_span (by simp)
  have hz := mem_vanishingIdeal_iff.mp hf _ (Set.mem_image_of_mem _ hx)
  rw [aeval_eq_eval] at hz
  have ht : (expand D).map (eval (zc x)) = 0 := by
    ext i
    rw [Polynomial.coeff_zero,Polynomial.coeff_map]
    exact eval_inactive hz fun hi => h ⟨i,hi⟩
  rw [aeval_eq_eval]
  change eval (base (zc x) (wc x 0)) D = 0
  rw [eval_expand,ht,Polynomial.eval_zero]

theorem profile (F : AddPoly) (D : BasePoly) :
    ∃ H : Finset AddPoly, (∀ G ∈ H, ¬ F ∣ G) ∧
      ∀ᶠ R : ℝ in atTop, ∀ (N : ℕ) (z : Fin 3 → ℂ) (t : ℂ), eval z F = 0 →
        (∀ G ∈ H, (R ^ N)⁻¹ ≤ ‖eval z G‖ ∧ ‖eval z G‖ ≤ R ^ N) →
        R ^ (2 * N + 2) ≤ ‖t‖ →
        (eval (base z t) D ≠ 0 ↔ (active F D).Nonempty) ∧
        ((active F D).Nonempty → |Real.log ‖eval (base z t) D‖ -
          weight F D * Real.log ‖t‖| ≤ (N + 1 : ℝ) * Real.log R) := by
  classical
  let H := (active F D).image (expand D).coeff
  refine ⟨H,?_,?_⟩
  · intro G hG
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hG
    exact mem_active.mp hi
  filter_upwards [eventually_ge_atTop (2 : ℝ),eventually_ge_atTop ((active F D).card : ℝ)]
    with R hR hc N z t hz hb ht
  let p := (expand D).map (eval z)
  have hbound (i) (hi : i ∈ active F D) :
      (R ^ N)⁻¹ ≤ ‖p.coeff i‖ ∧ ‖p.coeff i‖ ≤ R ^ N := by
    unfold p
    rw [Polynomial.coeff_map]
    exact hb _ (Finset.mem_image_of_mem _ hi)
  have hs : p.support = active F D := by
    ext i
    rw [Polynomial.mem_support_iff]
    refine ⟨fun hn => by
      by_contra hi
      apply hn
      rw [show p = _ from rfl,Polynomial.coeff_map]
      exact eval_inactive hz hi,fun hi => ?_⟩
    have hr : 0 < R := by linarith
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hbound i hi).1)
  have hd : p.natDegree = weight F D := by rw [deg_support,hs]; rfl
  rw [eval_expand,← hs,← hd,Polynomial.support_nonempty]
  change (p.eval t ≠ 0 ↔ p ≠ 0) ∧ _
  have hg (hp : p ≠ 0) := growth hR hp (by rwa [hs] : (p.support.card : ℝ) ≤ R)
    (by rwa [hs] : ∀ i ∈ p.support, (R ^ N)⁻¹ ≤ ‖p.coeff i‖ ∧ ‖p.coeff i‖ ≤ R ^ N) ht
  refine ⟨⟨fun hn he => hn (by rw [he,Polynomial.eval_zero]),fun hp => (hg hp).1⟩,
    fun hp => (hg hp).2⟩

lemma profiles (F : AddPoly) (S : Finset BasePoly) :
    ∃ H : Finset AddPoly, (∀ G ∈ H, ¬ F ∣ G) ∧
      ∀ᶠ R : ℝ in atTop, ∀ (N : ℕ) (z : Fin 3 → ℂ) (t : ℂ), eval z F = 0 →
        (∀ G ∈ H, (R ^ N)⁻¹ ≤ ‖eval z G‖ ∧ ‖eval z G‖ ≤ R ^ N) →
        R ^ (2 * N + 2) ≤ ‖t‖ → ∀ D ∈ S,
        (eval (base z t) D ≠ 0 ↔ (active F D).Nonempty) ∧
        ((active F D).Nonempty → |Real.log ‖eval (base z t) D‖ -
          weight F D * Real.log ‖t‖| ≤ (N + 1 : ℝ) * Real.log R) := by
  classical
  choose H hH hg using profile F
  refine ⟨S.biUnion H,?_,?_⟩
  · intro G hG
    obtain ⟨D,_,h⟩ := Finset.mem_biUnion.mp hG
    exact hH D G h
  filter_upwards [(eventually_all_finset S).mpr fun D _ => hg D] with R h N z t hz hb ht D hD
  exact h D hD N z t hz (fun G hG => hb G (Finset.mem_biUnion.mpr ⟨D,hD,hG⟩)) ht

end
end Eac3.Leg

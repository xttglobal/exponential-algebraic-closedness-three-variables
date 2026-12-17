/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealBalance
import Eac3.RealShift

/-!
# Two independent balances at every point

A nonzero row missing each coordinate cannot give three proportional
rows. Once a character is chosen, the two independent balances express
the normal component as a positive multiple of the character plus a
translation from a finite list, to within a bounded error.
-/

namespace Eac3.RealCase
noncomputable section

open Eac3.Leg MvPolynomial

def Independent (p q : Row) := ∃ i j, p i * q j ≠ p j * q i

def Good (H : Finset AddPoly) (z : ZSpace) (M : ℝ) : Prop :=
  ∀ G ∈ H, eval z G ≠ 0 ∧ |logSize (eval z G)| ≤ M

abbrev Pair := Test × Test

def Tracks (V : Set (Pt 3)) (H : Finset AddPoly) (T : Finset Pair) (C : ℝ) : Prop :=
  ∀ (z : ZSpace) (M : ℝ), Good H z M → ∀ w : ZSpace, mk z (cexp w) ∈ V →
    ∃ t ∈ T, |offset z t.1| ≤ 2*M ∧ |offset z t.2| ≤ 2*M ∧
      |(dot t.1.1 w).re - offset z t.1| ≤ C ∧ |(dot t.2.1 w).re - offset z t.2| ≤ C

variable {F : AddPoly} {V : Set (Pt 3)} {H : Finset AddPoly} {T : Finset Pair}

lemma independent_rows {p : Row} (hp : p ≠ 0) {q : Fin 3 → Row}
    (hq : ∀ i, q i ≠ 0) (hz : ∀ i, q i i = 0) : ∃ i, Independent p (q i) := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by by_contra! hh; exact hp (funext hh)
  obtain ⟨j,hj⟩ : ∃ j, q i j ≠ 0 := by by_contra! hh; exact hq i (funext hh)
  exact ⟨i,i,j,by rw [hz,mul_zero]; exact mul_ne_zero hi hj⟩

theorem two_balances (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hh : 2 ≤ hv V hi) :
    ∃ (H : Finset AddPoly) (T : Finset Pair) (C : ℝ), (∀ G ∈ H, ¬ F ∣ G) ∧
      (∀ t ∈ T, Independent t.1.1 t.2.1) ∧ 1 ≤ C ∧ Tracks V H T C := by
  classical
  choose S c _ hs hb using triple_tests hc hi hd hF hh
  obtain ⟨C,hC,hc'⟩ := finite_upper c c
  let U := Finset.univ.biUnion S
  let T := (U ×ˢ U).filter fun t => Independent t.1.1 t.2.1
  let H := U.image (fun t => t.2.1) ∪ U.image (fun t => t.2.2)
  have hu (t) (ht : t ∈ U) : ¬ F ∣ t.2.1 ∧ ¬ F ∣ t.2.2 := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    exact (hs i t hi).2.2
  refine ⟨H,T,C,?_,fun _ ht => (Finset.mem_filter.mp ht).2,hC,?_⟩
  · intro G hG
    rcases Finset.mem_union.mp hG with hG | hG
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hG
      exact (hu _ ht).1
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hG
      exact (hu _ ht).2
  intro z M hG w hw
  have hmem (i) {t} (ht : t ∈ S i) : t ∈ U := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩
  have h1 (t) (ht : t ∈ U) := hG t.2.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have h2 (t) (ht : t ∈ U) := hG t.2.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht))
  have hoff (t) (ht : t ∈ U) : |offset z t| ≤ 2*M := by
    unfold offset
    exact (abs_sub _ _).trans (by linarith [(h1 t ht).2,(h2 t ht).2])
  choose t ht he using fun i => hb i z w hw
    (fun p hp => ⟨(h1 p (hmem i hp)).1,(h2 p (hmem i hp)).1⟩)
  have hne (i) := (hs i (t i) (ht i)).1
  obtain ⟨i,hind⟩ := independent_rows (hne 0) (q := fun i => (t i).1)
    hne (fun i => (hs i _ (ht i)).2.1)
  have hU (j) := hmem j (ht j)
  exact ⟨(t 0,t i),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hU _,hU _⟩,hind⟩,
    hoff _ (hU _),hoff _ (hU _),(he _).trans (hc' _).1,(he _).trans (hc' _).1⟩

def normal (g : Fin 2 → ℝ) (w : ZSpace) : ℝ :=
  (w 0).re - ∑ i : Fin 2, g i * (w i.succ).re

def combination (g : Fin 2 → ℝ) (m : Row) (t : Pair) (s u v : ℝ) : Prop :=
  ∀ i, (Fin.cons 1 (-g) : Fin 3 → ℝ) i = s*m i + u*t.1.1 i + v*t.2.1 i

lemma normal_combination {g : Fin 2 → ℝ} {m : Row} {t : Pair} {s u v : ℝ}
    (h : combination g m t s u v) (w : ZSpace) :
    normal g w = s * (dot m w).re + u * (dot t.1.1 w).re + v * (dot t.2.1 w).re := by
  have he : normal g w = ∑ i, (Fin.cons 1 (-g) : Fin 3 → ℝ) i * (w i).re := by
    rw [normal]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,one_mul,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,
      sub_eq_add_neg]
  rw [he,dot_re,dot_re,dot_re,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; ring

lemma offset_estimate {a b u v M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |u*a + v*b| ≤ (|u|+|v|)*M := by
  refine (abs_add_le _ _).trans ?_
  rw [add_mul,abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

/-- A common pair of constants bounds all inverse slopes, translations
and errors. The index set is independent of the centre of the sheet. -/
def Lines (V : Set (Pt 3)) (H : Finset AddPoly) (g : Fin 2 → ℝ) (m : Row)
    (T : Finset Pair) (K : ℝ) : Prop :=
  ∀ (z : ZSpace) (M : ℝ), 1 ≤ M → Good H z M →
    ∃ s b : Pair → ℝ, ∀ w : ZSpace, mk z (cexp w) ∈ V →
      ∃ t ∈ T, 1/K ≤ s t ∧ |b t| ≤ K*M ∧
        |normal g w - (s t * (dot m w).re + b t)| ≤ K

lemma get_lines {C : ℝ} (hC : 1 ≤ C) (h : Tracks V H T C)
    {g : Fin 2 → ℝ} {m : Row} (ha : ∀ t ∈ T, ∃ s u v : ℝ, 0 < s ∧ combination g m t s u v) :
    ∃ K : ℝ, 1 ≤ K ∧ Lines V H g m T K := by
  classical
  choose! s u v hs hcomb using ha
  let L := fun t => |u t| + |v t|
  obtain ⟨K,hK,hK'⟩ := finite_upper (fun t : T => 1 / s t) (fun t : T => (2+C) * L t)
  refine ⟨K,hK,fun z M hM hG => ⟨s,fun t => u t * offset z t.1 + v t * offset z t.2,?_⟩⟩
  intro w hw
  obtain ⟨t,ht,h1,h2,h3,h4⟩ := h z M hG w hw
  have hk : 0 < K := by linarith
  have hlt : 0 ≤ L t := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hmt : 1 / s t ≤ K := (hK' ⟨t,ht⟩).1
  have hlu : (2+C) * L t ≤ K := (hK' ⟨t,ht⟩).2
  refine ⟨t,ht,?_,?_,?_⟩
  · rw [div_le_iff₀ hk,mul_comm]
    exact (div_le_iff₀ (hs t ht)).mp hmt
  · refine (offset_estimate (u := u t) (v := v t) h1 h2).trans ?_
    change L t * (2*M) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  · rw [normal_combination (hcomb t ht)]
    have hh := offset_estimate (u := u t) (v := v t) h3 h4
    have hh' : (|u t|+|v t|) * C ≤ K := by change L t * C ≤ K; nlinarith
    rw [abs_le] at hh ⊢
    constructor <;> linarith

end
end Eac3.RealCase

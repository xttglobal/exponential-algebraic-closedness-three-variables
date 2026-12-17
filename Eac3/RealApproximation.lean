/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealPlane

/-!
# Choosing a primitive direction with the required signs

When the lattice of algebraic characters has rank at most one, it lies
on a rational line. The real
normal lies off that line. Preserve a nonzero minor witnessing this fact,
as well as the determinant tests for the prescribed pairs of rows.
-/

noncomputable section
namespace Eac3.RealCase
open Leg

private lemma primitive_positive {v : Fin 3 → ℚ} (hv : v ≠ 0) :
    ∃ (p : Fin 3 → ℤ) (c : ℚ), Primitive p ∧ 0 < c ∧ ∀ i, v i = c * p i := by
  obtain ⟨p,c,hp,hc,he⟩ := primitive_rat hv
  rcases lt_or_gt_of_ne hc with h|h
  · refine ⟨-p,-c,fun d hd => hp d (fun i => ?_),neg_pos.mpr h,fun i => ?_⟩
    · simpa using hd i
    · simp [he]
  · exact ⟨p,c,hp,h,he⟩

private lemma inert_line {V : Set (Pt 3)} (hi : IsIrred V) (ht : V ⊆ torus 3)
    (hh : 2 ≤ hv V hi) :
    ∃ k : Fin 3 → ℤ, k ≠ 0 ∧ ∀ m ∈ Mv V hi, ∃ t : ℤ, m = t • k := by
  let _ := hi.2
  rcases hh.eq_or_lt with he|he
  · obtain ⟨k,hk,hM⟩ := MV_rank_one hi ht he.symm
    exact ⟨k,primitive_ne_zero hk,fun m => (hM m).mp⟩
  · have h3 : hv V hi = 3 := by
      have hle : hv V hi ≤ 3 := Nat.sub_le _ _
      omega
    refine ⟨1,one_ne_zero,fun m hm => ⟨0,?_⟩⟩
    rw [zero_smul]
    exact MV_eq_zero_of_h3 hi.1 ht h3 m hm

private lemma line_test {k : Fin 3 → ℤ} (hk : k ≠ 0) {x : Fin 3 → ℝ}
    (h0 : x 0 = 1) (hx : ∃ i, Irrational (x i)) :
    ∃ j, k j • x 0 - k 0 • x j ≠ 0 := by
  by_contra! h
  simp only [h0,zsmul_eq_mul,mul_one,sub_eq_zero] at h
  have hn : (k 0 : ℝ) ≠ 0 := by
    intro h0'
    apply hk
    funext i
    have he := h i
    rw [h0',zero_mul] at he
    exact Int.cast_eq_zero.mp he
  obtain ⟨i,hi⟩ := hx
  exact hi.ne_rational (k i) (k 0) ((eq_div_iff hn).mpr ((mul_comm _ _).trans (h i).symm))

theorem approximate {V : Set (Pt 3)} (hi : IsIrred V) (ht : V ⊆ torus 3)
    (hh : 2 ≤ hv V hi) (g : Fin 2 → ℝ) (hg : ∃ i, Irrational (g i))
    (S : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)))
    (hs : ∀ P ∈ S, ∃ i j, P.1 i * P.2 j ≠ P.1 j * P.2 i) :
    ∃ m : Fin 3 → ℤ, Primitive m ∧ m ∉ Mv V hi ∧
      ∀ P ∈ S, ∃ s u v : ℝ, 0 < s ∧ ∀ i, (Fin.cons 1 (-g) : Fin 3 → ℝ) i =
        s * m i + u * P.1 i + v * P.2 i := by
  classical
  let x : Fin 3 → ℝ := Fin.cons 1 (-g)
  obtain ⟨k,hk,hM⟩ := inert_line hi ht hh
  obtain ⟨i,hi'⟩ := hg
  obtain ⟨j,hj⟩ := line_test (x := x) hk rfl ⟨i.succ,by simpa [x] using hi'.neg⟩
  let a := k j • x 0 - k 0 • x j
  choose t ht' using fun P : S => plane_test P.val.1 P.val.2 (hs P P.2) x
  obtain ⟨f,hf⟩ := rational_signs (insert a (Finset.univ.image t))
  obtain ⟨r,_,hr⟩ := hf _ (Finset.mem_insert_self _ _)
  have hn : f a ≠ 0 := fun he => hj (hr.trans (by rw [he,Rat.cast_zero,mul_zero]))
  unfold a at hn
  rw [map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at hn
  have hv : (fun l => f (x l)) ≠ 0 := by
    intro h
    have he (l) : f (x l) = 0 := congrFun h l
    simp [he] at hn
  obtain ⟨m,c,hm,hc,hmc⟩ := primitive_positive hv
  refine ⟨m,hm,?_,fun P hP => ?_⟩
  · intro he
    obtain ⟨u,hu⟩ := hM m he
    simp only [hu,Pi.smul_apply,smul_eq_mul,Int.cast_mul] at hmc
    rw [hmc,hmc] at hn
    exact hn (by ring)
  · let p : S := ⟨P,hP⟩
    obtain ⟨s,hp,he⟩ := hf (t p) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem t (Finset.mem_univ p)))
    obtain ⟨u,v,hu⟩ := ht' p f s he
    refine ⟨s * c,u,v,mul_pos hp (by exact_mod_cast hc),fun l => ?_⟩
    have hh' := hu l
    rw [hmc,Rat.cast_mul,Rat.cast_intCast,← mul_assoc] at hh'
    exact hh'

end Eac3.RealCase

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.LegProfile
import Eac3.SurfaceNormal

/-!
# A primitive transverse character

Apply rational linear functionals to the three partial derivatives of
the chosen factor. Euler's identity implies that their rational images
cannot all lie on the line of an inert character, unless that character's
linear form is itself the factor. We obtain a primitive character whose
nonzero pairing with a rational direction guarantees transversality.
-/

namespace Eac3.Leg

open MvPolynomial Surface

variable {q : AddPoly} {m : Fin 3 → ℤ} {V : Set (Pt 3)}

lemma primitive_rat {v : Fin 3 → ℚ} (hv : v ≠ 0) :
    ∃ (p : Fin 3 → ℤ) (c : ℚ), Primitive p ∧ c ≠ 0 ∧ ∀ i, v i = c * p i := by
  obtain ⟨⟨d,hd⟩,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have hnum (i) : ∃ a : ℤ, (a : ℚ) = d * v i := by
    obtain ⟨a,ha⟩ := h i
    exact ⟨a,by simpa [zsmul_eq_mul] using ha⟩
  choose a ha using hnum
  let g := Finset.univ.gcd a
  have hg : g ≠ 0 := by
    intro hg
    apply hv
    funext i
    have hz : a i = 0 := Finset.gcd_eq_zero_iff.mp hg i (Finset.mem_univ i)
    exact (mul_eq_zero.mp ((ha i).symm.trans (by rw [hz,Int.cast_zero]))).resolve_left hd'
  let p := fun i => a i / g
  have hap (i) : a i = g * p i :=
    (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  refine ⟨p,(g : ℚ) / d,?_,div_ne_zero (by exact_mod_cast hg) hd',?_⟩
  · intro e he
    have hge : g * e ∣ g := by
      apply Finset.dvd_gcd
      intro i _
      rw [hap]
      exact mul_dvd_mul_left _ (he i)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg).mp (by simpa using hge))
  · intro i
    have hh := ha i
    rw [hap,Int.cast_mul] at hh
    field_simp
    linarith

lemma cross_nonzero (hq : Irreducible q) (hh : q.IsHomogeneous q.totalDegree)
    (hm : m ≠ 0) (hn : ¬ Associated q (linForm m)) :
    ∃ i j, m j • pderiv i q - m i • pderiv j q ≠ 0 := by
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra! hc
    exact hm (funext hc)
  have he (i) : (m j : AddPoly) * pderiv i q = (m i : AddPoly) * pderiv j q := by
    simpa only [zsmul_eq_mul] using sub_eq_zero.mp (h i j)
  have hd := degree_pos hq
  have hu : IsUnit ((m j : AddPoly) * (q.totalDegree : AddPoly)) := by
    have hc : IsUnit ((m j : ℂ) * (q.totalDegree : ℂ)) :=
      isUnit_iff_ne_zero.mpr (by exact mul_ne_zero (by exact_mod_cast hj) (by exact_mod_cast hd.ne'))
    simpa using hc.map (C : ℂ →+* AddPoly)
  have hdvd : linForm m ∣ q := by
    apply hu.dvd_mul_left.mp
    refine ⟨pderiv j q,?_⟩
    rw [mul_assoc,← nsmul_eq_mul,← hh.sum_X_mul_pderiv,linForm,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,he,map_intCast]
    ring
  exact hn ((hq.dvd_iff.mp hdvd).resolve_left (linForm_not_unit hm))

lemma derivative_nonzero (hq : Irreducible q) (hh : q.IsHomogeneous q.totalDegree) :
    ∃ i, pderiv i q ≠ 0 := by
  by_contra! h
  have he := hh.sum_X_mul_pderiv
  simp only [h,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at he
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (degree_pos hq).ne') hq.ne_zero) he.symm

theorem normal_character (hi : IsIrred V) (ht : V ⊆ torus 3) (hr : 2 ≤ hv V hi)
    (hq : Irreducible q) (hh : q.IsHomogeneous q.totalDegree)
    (hn : ∀ m ∈ Mv V hi, m ≠ 0 → ¬ Associated q (linForm m)) :
    ∃ (p : Fin 3 → ℤ) (c : ℚ) (f : AddPoly →ₗ[ℚ] ℚ),
      Primitive p ∧ p ∉ Mv V hi ∧ c ≠ 0 ∧ ∀ i, f (pderiv i q) = c * p i := by
  let _ := hi.2
  rcases hr.eq_or_lt with he | he
  · obtain ⟨m,hm,hM⟩ := MV_rank_one hi ht he.symm
    have hm0 := primitive_ne_zero hm
    have hm' : m ∈ Mv V hi := (hM m).mpr ⟨1,by simp⟩
    obtain ⟨i,j,hij⟩ := cross_nonzero hq hh hm0 (hn m hm' hm0)
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hij
    rw [map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at hf
    have hv : (fun k => f (pderiv k q)) ≠ 0 := by
      intro hv
      have h0 (k) : f (pderiv k q) = 0 := congrFun hv k
      simp [h0] at hf
    obtain ⟨p,c,hp,hc,hpc⟩ := primitive_rat hv
    refine ⟨p,c,f,hp,?_,hc,hpc⟩
    intro hpm
    obtain ⟨t,ht⟩ := (hM p).mp hpm
    simp only [ht,Pi.smul_apply,smul_eq_mul,Int.cast_mul] at hpc
    rw [hpc,hpc] at hf
    exact hf (by ring)
  · have h3 : hv V hi = 3 := by
      have hle : hv V hi ≤ 3 := Nat.sub_le _ _
      omega
    obtain ⟨i,hi'⟩ := derivative_nonzero hq hh
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hi'
    have hv : (fun k => f (pderiv k q)) ≠ 0 := fun h => hf (congrFun h i)
    obtain ⟨p,c,hp,hc,hpc⟩ := primitive_rat hv
    exact ⟨p,c,f,hp,fun h => primitive_ne_zero hp (MV_eq_zero_of_h3 hi.1 ht h3 p h),hc,hpc⟩

end Eac3.Leg

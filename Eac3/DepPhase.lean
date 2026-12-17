/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepFibre
import Eac3.DepSubsum

/-!
# A nonconstant phase difference on the specialized curve

A full support contains two integer differences with nonzero determinant.
Consequently, if all differences were constant on the curve then both
remaining additive coordinates would be constant as well.
-/

open MvPolynomial

namespace Eac3.Inert

variable {s : Finset Exponent} {b v : BasePoint} {P : Ideal Test}

lemma same_pair (hx : X (.inl 0) - C (addCoords b 0) ∈ P)
    (ht : X (.inr ()) - C (firstChar b) ∈ P) (hv : v ∈ zeroLocus ℂ P) :
    addCoords v 0 = addCoords b 0 ∧ firstChar v = firstChar b := by
  constructor
  · simpa [addCoords,sub_eq_zero] using mem_zeroLocus_iff.mp hv _ hx
  · simpa [firstChar,sub_eq_zero] using mem_zeroLocus_iff.mp hv _ ht

def diff (i j : Exponent) (k : Fin 2) : ℤ := (i k : ℤ) - j k

lemma support_separates (hs : fullSupport s) {y z : ℂ}
    (h : ∀ i j : s, (diff i j 0 : ℂ) * y + (diff i j 1 : ℂ) * z = 0) : y = 0 ∧ z = 0 := by
  obtain ⟨i,j,hij⟩ := hs 0 1 (by simp)
  have h0 : diff i j 0 ≠ 0 := by simpa [diff] using hij
  obtain ⟨k,l,hkl⟩ := hs (diff i j 0) (diff i j 1) (.inl h0)
  have hdet : (diff k l 0 : ℂ) * diff i j 1 - (diff k l 1 : ℂ) * diff i j 0 ≠ 0 := by
    apply sub_ne_zero.mpr
    change diff k l 0 * diff i j 1 ≠ diff k l 1 * diff i j 0 at hkl
    exact_mod_cast hkl
  constructor
  · apply (mul_eq_zero.mp (show ((diff k l 0 : ℂ) * diff i j 1 -
      (diff k l 1 : ℂ) * diff i j 0) * y = 0 from ?_)).resolve_left hdet
    linear_combination (diff i j 1 : ℂ) * h k l - (diff k l 1 : ℂ) * h i j
  · apply (mul_eq_zero.mp (show ((diff k l 0 : ℂ) * diff i j 1 -
      (diff k l 1 : ℂ) * diff i j 0) * z = 0 from ?_)).resolve_left hdet
    linear_combination (diff k l 0 : ℂ) * h i j - (diff i j 0 : ℂ) * h k l

lemma phase_difference (hs : fullSupport s) (hp : P.IsPrime) (hle : P < RingHom.ker (eval b))
    (hx : X (.inl 0) - C (addCoords b 0) ∈ P) (ht : X (.inr ()) - C (firstChar b) ∈ P) :
    ∃ i j : s, ∀ c : ℂ, phasePoly i - phasePoly j - C c ∉ P := by
  by_contra! h
  apply hle.not_ge
  intro Q hQ
  have he : Q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    apply EAC21.mem_poly_ideal.mpr
    intro v hv
    obtain ⟨h0,ht'⟩ := same_pair hx ht hv
    have hpair (i j : s) :
        (diff i j 0 : ℂ) * (addCoords v 1 - addCoords b 1) +
          (diff i j 1 : ℂ) * (addCoords v 2 - addCoords b 2) = 0 := by
      obtain ⟨c,hc⟩ := h i j
      have hb := RingHom.mem_ker.mp (hle.le hc)
      have hv' := mem_zeroLocus_iff.mp hv _ hc
      simp only [aeval_eq_eval,map_sub,eval_C,phasePoly,map_add,map_mul,eval_X] at hb hv'
      simp only [diff,addCoords,Int.cast_sub,Int.cast_natCast]
      linear_combination hv' - hb
    obtain ⟨h1,h2⟩ := support_separates hs hpair
    have hvb : v = b := by
      rw [sub_eq_zero] at h1 h2
      funext i
      cases i with
      | inl i => fin_cases i <;> assumption
      | inr i => cases i; exact ht'
    rw [hvb]
    exact hQ
  rwa [vanishingIdeal_zeroLocus_eq_radical,hp.radical] at he

end Eac3.Inert

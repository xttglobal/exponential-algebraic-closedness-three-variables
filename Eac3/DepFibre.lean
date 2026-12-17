/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.DepHeight
import Eac3.DepProjection

/-!
# A curve in the fibre of the first additive and multiplicative pair

Fixing the first additive coordinate drops the dimension from two to one.
Since the pair already satisfied a nontrivial equation and the additive
coordinate was nonconstant, the whole pair is fixed on this curve.
-/

open MvPolynomial

namespace Eac3.Inert

variable {B : Set BasePoint} {b : BasePoint}

def pairIndex : Fin 2 → SurfaceIndex := ![.inl 0,.inr ()]

lemma eval_pairIndex (x : BasePoint) (Q : MvPolynomial (Fin 2) ℂ) :
    eval x (rename pairIndex Q) = eval (xt x) Q := by
  have he : x ∘ pairIndex = xt x := by funext i; fin_cases i <;> rfl
  rw [eval_rename,he]

lemma pair_ideal (B : Set BasePoint) :
    vanishingIdeal ℂ (xt '' B) = (vanishingIdeal ℂ B).comap (rename pairIndex) := by
  ext Q
  simp only [Ideal.mem_comap,EAC21.mem_poly_ideal,Set.forall_mem_image,eval_pairIndex]

lemma first_fixed (hp : (vanishingIdeal ℂ B).IsPrime)
    (hdep : vanishingIdeal ℂ (xt '' B) ≠ ⊥)
    (hn : X (.inl 0) - C (addCoords b 0) ∉ vanishingIdeal ℂ B)
    {P : Ideal Test} (hP : P.IsPrime) (hle : vanishingIdeal ℂ B ≤ P)
    (hpt : P ≤ RingHom.ker (eval b)) (hx : X (.inl 0) - C (addCoords b 0) ∈ P) :
    X (.inr ()) - C (firstChar b) ∈ P := by
  let I := (vanishingIdeal ℂ B).comap (rename pairIndex)
  let J := P.comap (rename pairIndex)
  have hi : I.IsPrime := Ideal.comap_isPrime _ _
  have hj : J.IsPrime := Ideal.comap_isPrime _ _
  have hne : I ≠ ⊥ := by rw [pair_ideal] at hdep; exact hdep
  have hs : I < J := by
    refine lt_of_le_of_ne (Ideal.comap_mono hle) ?_
    intro h
    have hmem : X 0 - C (addCoords b 0) ∈ J := by
      rw [show J = _ from rfl,Ideal.mem_comap,map_sub,rename_X,rename_C]
      exact hx
    rw [← h] at hmem
    apply hn
    simpa [I,Ideal.mem_comap,pairIndex] using hmem
  have hh := plane_height_two hne hs
  have hmax : J.IsMaximal := by
    have hz : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ J) = 0 := by
      apply le_antisymm _ ringKrullDim_nonneg_of_nontrivial
      simpa using dim_quotient_le (a := 2) (b := 0) J (by simpa using hh) rfl
    have : Ring.KrullDimLE 0 (MvPolynomial (Fin 2) ℂ ⧸ J) :=
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hz
    exact Ideal.Quotient.maximal_of_isField _ Ring.KrullDimLE.isField_of_isDomain
  have hle' : J ≤ RingHom.ker (eval (xt b)) := by
    intro q hq
    rw [RingHom.mem_ker,← eval_pairIndex]
    exact hpt hq
  have he := hmax.eq_of_le (RingHom.ker_isPrime _).ne_top hle'
  have hm : X 1 - C (firstChar b) ∈ J := by
    rw [he]
    simp [xt]
  simpa [J,Ideal.mem_comap,pairIndex] using hm

set_option maxHeartbeats 650000 in
theorem fibre_prime (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (ha : ∀ m : Fin 3 → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ b ∈ B, dot m (addCoords b) = c)
    (hdep : vanishingIdeal ℂ (xt '' B) ≠ ⊥)
    (hb : b ∈ zeroLocus ℂ (vanishingIdeal ℂ B)) :
    ∃ P : Ideal Test, P.IsPrime ∧ vanishingIdeal ℂ B ≤ P ∧ P < RingHom.ker (eval b) ∧
      ringKrullDim (Test ⧸ P) ≤ 1 ∧ X (.inl 0) - C (addCoords b 0) ∈ P ∧
      X (.inr ()) - C (firstChar b) ∈ P := by
  let I := vanishingIdeal ℂ B
  let f := Ideal.Quotient.mk I
  let u := Ideal.Quotient.liftₐ I (aeval b) (mem_zeroLocus_iff.mp hb)
  have hu (Q : Test) : u (f Q) = eval b Q := by
    change aeval b Q = _
    rw [aeval_eq_eval]
  let x : Test := X (.inl 0) - C (addCoords b 0)
  have hn : x ∉ I := by
    intro h
    apply ha (Pi.single 0 1) (by simp) (addCoords b 0)
    intro v hv
    have he := EAC21.mem_poly_ideal.mp h v hv
    simpa [dot,Pi.single_apply,x,addCoords,sub_eq_zero] using he
  have hx : f x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hn
  have hx' : u (f x) = 0 := by simp [hu,x,addCoords]
  obtain ⟨J,hJ,hxJ,hlt,h1⟩ := curve_prime hd u hx hx'
  let P := J.comap f
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hle : I ≤ P := by
    intro Q hQ
    rw [show P = _ from rfl,Ideal.mem_comap,show f Q = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hQ]
    exact J.zero_mem
  have hlt' : P < RingHom.ker (eval b) := by
    have hm (Q : Test) : Q ∈ RingHom.ker (eval b) ↔ f Q ∈ RingHom.ker u.toRingHom := by
      rw [RingHom.mem_ker,RingHom.mem_ker,← hu]
      rfl
    refine lt_of_le_not_ge (fun Q hQ => (hm Q).mpr (hlt.le hQ)) ?_
    intro h
    apply hlt.not_ge
    intro y hy
    obtain ⟨Q,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact h ((hm Q).mpr hy)
  refine ⟨P,hP,hle,hlt',?_,hxJ,first_fixed hp hdep hn hP hle hlt'.le hxJ⟩
  let g := (Ideal.Quotient.mk J).comp f
  have he : P = RingHom.ker g := by
    ext Q
    rw [RingHom.mem_ker,show g = _ from rfl,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem]
    rfl
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  rw [he,(RingHom.quotientKerEquivOfSurjective hg).ringKrullDim]
  exact h1

end Eac3.Inert

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceHomogeneous
import Eac3.CurveImage

/-!
# A complex direction over a generic real projection

Project along the first coordinate.  If the real zero set is contained
in a proper algebraic subset of an irreducible hypersurface, a generic
real base point has a nonreal point above it.  Rotating by i or by -i
makes the last two coordinates purely imaginary and the first coordinate
have positive real part.
-/

namespace Eac3.Leg

open MvPolynomial

/-- The real zeros fail to be Zariski dense in the irreducible hypersurface. -/
def SparseReal (q : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∃ A, ¬ q ∣ A ∧ ∀ x : Fin 3 → ℂ, (∀ i, (x i).im = 0) → eval x q = 0 → eval x A = 0

lemma real_avoids {n : ℕ} {D : MvPolynomial (Fin n) ℂ} (hD : D ≠ 0) :
    ∃ b : Fin n → ℂ, (∀ i, (b i).im = 0) ∧ eval b D ≠ 0 := by
  by_contra! h
  apply hD
  apply MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro b hb
  rw [map_zero]
  apply h b
  intro i
  obtain ⟨t,ht⟩ := hb i trivial
  rw [← ht,Complex.ofReal_im]

variable {q B : MvPolynomial (Fin 3) ℂ}

private lemma tail_dense (hq : Irreducible q) (hd : 0 < q.degreeOf 0)
    (S : Set (Fin 3 → ℂ)) (he : vanishingIdeal ℂ S = Ideal.span {q}) :
    vanishingIdeal ℂ ((fun x : Fin 3 → ℂ => fun i : Fin 2 => x i.succ) '' S) = ⊥ := by
  apply eq_bot_iff.mpr
  intro p hp
  have hh : rename Fin.succ p ∈ vanishingIdeal ℂ S := by
    apply mem_vanishingIdeal_iff.mpr
    intro x hx
    rw [aeval_rename]
    exact (mem_vanishingIdeal_iff.mp hp) _ ⟨x,hx,rfl⟩
  rw [he,Ideal.mem_span_singleton] at hh
  obtain ⟨g,hg⟩ := hh
  rw [Ideal.mem_bot]
  by_cases hg0 : g = 0
  · apply rename_injective (Fin.succ : Fin 2 → Fin 3) (Fin.succ_injective 2)
    rw [hg,hg0,mul_zero,map_zero]
  have hv : (0 : Fin 3) ∈ (rename Fin.succ p).vars := by
    rw [hg,mem_vars_iff_degreeOf_ne_zero,degreeOf_mul_eq hq.ne_zero hg0]
    omega
  obtain ⟨i,_,hi⟩ := mem_vars_rename _ _ hv
  exact (Fin.succ_ne_zero i hi).elim

lemma real_tail_point (hq : Irreducible q) (hd : 0 < q.degreeOf 0) (hB : ¬ q ∣ B) :
    ∃ x : Fin 3 → ℂ, eval x q = 0 ∧ eval x B ≠ 0 ∧ ∀ i : Fin 2, (x i.succ).im = 0 := by
  let J : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {q}
  have hj : J.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq.prime
  let S := zeroLocus ℂ J
  have he : vanishingIdeal ℂ S = J :=
    (vanishingIdeal_zeroLocus_eq_radical _).trans hj.radical
  have hp : (vanishingIdeal ℂ S).IsPrime := he.symm ▸ hj
  have hb : B ∉ vanishingIdeal ℂ S := by
    rw [he,show J = Ideal.span {q} from rfl,Ideal.mem_span_singleton]
    exact hB
  have ho := dense_open_image hp (fun i : Fin 2 => X i.succ) B hb
  dsimp only at ho
  simp only [eval_X,tail_dense hq hd S he,zeroLocus_bot,Ideal.mem_bot] at ho
  obtain ⟨D,hD,h⟩ := ho
  obtain ⟨b,hbR,hbD⟩ := real_avoids hD
  obtain ⟨x,hx,hxB,hxb⟩ := h b (Set.mem_univ _) hbD
  rw [he] at hx
  have heq := mem_zeroLocus_iff.mp hx q (Ideal.subset_span (Set.mem_singleton q))
  rw [aeval_eq_eval] at heq
  exact ⟨x,heq,hxB,fun i => by rw [show x i.succ = b i from congrFun hxb i,hbR]⟩

lemma direction (hq : Irreducible q) (hd : 0 < q.degreeOf 0)
    (hhom : q.IsHomogeneous q.totalDegree) (hs : SparseReal q)
    (hB : ¬ q ∣ B) (hBh : B.IsHomogeneous B.totalDegree) :
    ∃ (w : ℂ) (b : Fin 2 → ℂ), 0 < w.re ∧ (∀ i, (b i).re = 0) ∧
      eval (Fin.cons w b) q = 0 ∧ eval (Fin.cons w b) B ≠ 0 := by
  obtain ⟨A,hA,hreal⟩ := hs
  have hn : ¬ q ∣ A * B := fun h => (hq.prime.dvd_or_dvd h).elim hA hB
  obtain ⟨x,hx,hxAB,hxim⟩ := real_tail_point hq hd hn
  rw [map_mul,mul_ne_zero_iff] at hxAB
  have hx0 : (x 0).im ≠ 0 := by
    intro he
    apply hxAB.1
    refine hreal x ?_ hx
    intro i
    exact Fin.cases he hxim i
  obtain ⟨c,hc,hpos,hpure⟩ : ∃ c : ℂ, c ≠ 0 ∧ 0 < (c * x 0).re ∧
      ∀ i : Fin 2, (c * x i.succ).re = 0 := by
    rcases hx0.lt_or_gt with h | h
    · exact ⟨Complex.I,Complex.I_ne_zero,by simp [h],fun i => by simp [hxim i]⟩
    · exact ⟨-Complex.I,neg_ne_zero.mpr Complex.I_ne_zero,by simp [h],fun i => by simp [hxim i]⟩
  let y := c • x
  refine ⟨y 0,Fin.tail y,hpos,hpure,?_⟩
  rw [Fin.cons_self_tail]
  unfold y
  rw [hhom.eval_smul,hBh.eval_smul,hx,mul_zero]
  exact ⟨rfl,mul_ne_zero (pow_ne_zero _ hc) hxAB.2⟩

end Eac3.Leg

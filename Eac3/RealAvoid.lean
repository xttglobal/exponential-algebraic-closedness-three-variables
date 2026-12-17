/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetBounds
import Eac3.LegDirection
import Eac3.LegProfile

/-!
# Avoiding countably many equations at real points

If the real locus is Zariski dense, the defining polynomial divides
its coefficientwise conjugate. At a real point where the first partial
derivative is nonzero, the local implicit root therefore stays real
on a real open neighbourhood. Elimination and the Baire theorem then
allow countably many prescribed nonzero tests on this neighbourhood.
-/

open MvPolynomial Set Filter Topology Metric
open scoped ComplexConjugate
noncomputable section
namespace Eac3.RealCase
open Leg

def complexify {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i => v i

lemma complexify_continuous {n : ℕ} : Continuous (@complexify n) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

lemma dense_test {n : ℕ} {D : MvPolynomial (Fin n) ℂ} (hd : D ≠ 0) :
    Dense {v : Fin n → ℝ | eval (complexify v) D ≠ 0} := by
  apply Metric.dense_iff.mpr
  intro x ε hε
  by_contra! h
  apply hd
  let A := fun i => Complex.ofReal '' (Ioo (x i - ε) (x i + ε))
  have hi (i) : (A i).Infinite :=
    (Set.Ioo_infinite (by linarith : x i - ε < x i + ε)).image Complex.ofReal_injective.injOn
  apply MvPolynomial.funext_set A hi
  intro y hy
  choose v hv hval using fun i => (show y i ∈ A i from hy i trivial)
  have he : complexify v = y := funext hval
  have hdist : dist x v < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(hv i).1,(hv i).2]
  rw [map_zero,← he]
  by_contra hn
  apply Set.nonempty_iff_ne_empty.mp _ h
  exact ⟨v,by rw [mem_ball,dist_comm]; exact hdist,hn⟩

variable {q : AddPoly}

lemma conjugate_dvd (hs : ¬SparseReal q) : q ∣ MvPolynomial.map (starRingEnd ℂ) q := by
  by_contra h
  apply hs
  refine ⟨_,h,fun v hv hq => ?_⟩
  have e : (starRingEnd ℂ) ∘ v = v := funext fun i => Complex.conj_eq_iff_im.mpr (hv i)
  have eq := MvPolynomial.map_eval (starRingEnd ℂ) v q
  rw [e,hq,map_zero] at eq
  exact eq.symm

lemma conjugate_root (hs : ¬SparseReal q) {v : Fin 3 → ℂ} (hv : eval v q = 0) :
    eval ((starRingEnd ℂ) ∘ v) q = 0 := by
  obtain ⟨r,hr⟩ := conjugate_dvd hs
  have eq := MvPolynomial.map_eval (starRingEnd ℂ) ((starRingEnd ℂ) ∘ v) q
  have he : (starRingEnd ℂ) ∘ ((starRingEnd ℂ) ∘ v) = v := by funext i; simp
  rw [he,hr,map_mul,hv,zero_mul] at eq
  exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp eq

lemma real_start (hd : 0 < q.degreeOf 0) (hs : ¬SparseReal q) :
    ∃ (w : ℂ) (v : Fin 2 → ℝ), w.im = 0 ∧ eval (Fin.cons w (complexify v)) q = 0 ∧
      eval (Fin.cons w (complexify v)) (pderiv 0 q) ≠ 0 := by
  have hx : ∃ x : Fin 3 → ℂ, (∀ i, (x i).im = 0) ∧
      eval x q = 0 ∧ eval x (pderiv 0 q) ≠ 0 := by
    by_contra! h
    exact hs ⟨pderiv 0 q,Sheet.not_dvd_pderiv hd,h⟩
  obtain ⟨x,hx,h,h'⟩ := hx
  let v : Fin 2 → ℝ := fun i => (x i.succ).re
  have he : Fin.cons (x 0) (complexify v) = x := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      rw [Fin.cons_succ]
      exact Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hx _))
  exact ⟨x 0,v,hx 0,by rwa [he],by rwa [he]⟩

lemma real_neighbourhood (hd : 0 < q.degreeOf 0) (hs : ¬SparseReal q) :
    ∃ v : Fin 2 → ℝ, ∀ᶠ y in 𝓝 v, ∃ w : ℂ, w.im = 0 ∧ eval (Fin.cons w (complexify y)) q = 0 := by
  obtain ⟨w,v,hw,h,h'⟩ := real_start hd hs
  let P := finSuccEquiv ℂ 2 q
  have hh : (P.map (eval (complexify v))).eval w = 0 := by rw [Sheet.eval_first]; exact h
  have hh' : (P.map (eval (complexify v))).derivative.eval w ≠ 0 := by
    rw [Polynomial.derivative_map,show P = _ from rfl,← Sheet.first_derivative,Sheet.eval_first]
    exact h'
  obtain ⟨b,hb,hba,hroot,huni⟩ := Branches.local_root P _ _ hh hh'
  have ht : Tendsto complexify (𝓝 v) (𝓝 (complexify v)) := complexify_continuous.tendsto v
  have hc : Tendsto (fun y => conj (b (complexify y))) (𝓝 v) (𝓝 w) := by
    have he := (Complex.continuous_conj.tendsto _).comp (hba.continuousAt.tendsto.comp ht)
    simpa only [Function.comp_def,hb,Complex.conj_eq_iff_im.mpr hw] using he
  refine ⟨v,?_⟩
  filter_upwards [ht.eventually hroot,(ht.prodMk_nhds hc).eventually huni] with y hyr hyu
  rw [Sheet.eval_first] at hyr
  refine ⟨b (complexify y),Complex.conj_eq_iff_im.mp (hyu ?_).symm,hyr⟩
  rw [Branches.value,Sheet.eval_first]
  have hcon := conjugate_root hs hyr
  have heq : (starRingEnd ℂ) ∘ Fin.cons (b (complexify y)) (complexify y) =
      Fin.cons (conj (b (complexify y))) (complexify y) := by
    funext i
    cases i using Fin.cases <;> simp [complexify]
  rw [heq] at hcon
  exact hcon

lemma real_avoid_countable {ι : Type} [Countable ι]
    (hq : Irreducible q) (hd : 0 < q.degreeOf 0) (hs : ¬SparseReal q)
    (B : ι → AddPoly) (hb : ∀ i, ¬q ∣ B i) :
    ∃ x : Fin 3 → ℂ, (∀ i, (x i).im = 0) ∧ eval x q = 0 ∧ ∀ i, eval x (B i) ≠ 0 := by
  obtain ⟨v,hv⟩ := real_neighbourhood hd hs
  choose D A hD he using fun i => Sheet.elim_identity hq hd (hb i)
  let S := fun i => {y : Fin 2 → ℝ | eval (complexify y) (D i) ≠ 0}
  have ho (i) : IsOpen (S i) := isOpen_ne_fun
    ((MvPolynomial.continuous_eval _).comp complexify_continuous) continuous_const
  have hden := dense_iInter_of_isOpen ho fun i => dense_test (hD i)
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (hden v) _ hv
  obtain ⟨w,hw,hw'⟩ := hy
  refine ⟨Fin.cons w (complexify y),?_,hw',fun i h0 => ?_⟩
  · intro i
    cases i using Fin.cases <;> simp [hw,complexify]
  · have hh := he i w _ hw'
    rw [h0,zero_mul] at hh
    exact mem_iInter.mp hy' i hh

end Eac3.RealCase

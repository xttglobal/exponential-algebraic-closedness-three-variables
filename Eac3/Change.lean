/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# Integer changes of coordinates and lifting from two coordinates
-/

open MvPolynomial

namespace Eac3

variable {n : ℕ}

@[simp] lemma zc_mk (z w : Fin n → ℂ) : zc (mk z w) = z := rfl
@[simp] lemma wc_mk (z w : Fin n → ℂ) : wc (mk z w) = w := rfl
lemma mk_zc_wc (x : Pt n) : mk (zc x) (wc x) = x := by
  funext i; cases i <;> rfl

lemma mk_inj {z w z' w' : Fin n → ℂ} (h : mk z w = mk z' w') : z = z' ∧ w = w' := by
  refine ⟨?_, ?_⟩
  · have := congrArg zc h; simpa using this
  · have := congrArg wc h; simpa using this

/-- `(e^z)^m = e^{m · z}`. -/
lemma wpow_cexp (m : Fin n → ℤ) (z : Fin n → ℂ) : wpow m (cexp z) = Complex.exp (dot m z) := by
  unfold wpow cexp dot
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.exp_int_mul]

/-- `φ_A(z, e^z) = (A z, e^{A z})`. -/
lemma act_exp (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℂ) :
    act A (mk z (cexp z)) = mk (fun i => dot (A i) z) (cexp (fun i => dot (A i) z)) := by
  unfold act
  congr 1
  funext i
  simp [wpow_cexp, cexp]

lemma dot_one (u : Fin n → ℂ) (i : Fin n) : dot ((1 : Matrix (Fin n) (Fin n) ℤ) i) u = u i := by
  unfold dot
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

lemma wpow_one (w : Fin n → ℂ) (i : Fin n) : wpow ((1 : Matrix (Fin n) (Fin n) ℤ) i) w = w i := by
  unfold wpow
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

lemma act_one (x : Pt n) : act 1 x = x := by
  conv_rhs => rw [← mk_zc_wc x]
  unfold act
  congr 1 <;> funext i
  · exact dot_one _ i
  · exact wpow_one _ i

lemma dot_mul (B A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℂ) (i : Fin n) :
    dot (B i) (fun k => dot (A k) z) = dot ((B * A) i) z := by
  simp only [dot, Matrix.mul_apply, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma prod_zpow_sum {ι : Type*} (a : ℂ) (ha : a ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ k ∈ s, a ^ e k = a ^ ∑ k ∈ s, e k := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ ha]

lemma prod_zpow' {ι : Type*} (s : Finset ι) (f : ι → ℂ) (b : ℤ) :
    (∏ j ∈ s, f j) ^ b = ∏ j ∈ s, f j ^ b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s hk ih => rw [Finset.prod_cons, Finset.prod_cons, mul_zpow, ih]

lemma wpow_mul (B A : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℂ) (hw : ∀ j, w j ≠ 0) (i : Fin n) :
    wpow (B i) (fun k => wpow (A k) w) = wpow ((B * A) i) w := by
  simp only [wpow, Matrix.mul_apply]
  simp_rw [prod_zpow', ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [prod_zpow_sum _ (hw j)]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma act_act (B A : Matrix (Fin n) (Fin n) ℤ) (x : Pt n) (hx : x ∈ torus n) :
    act B (act A x) = act (B * A) x := by
  unfold act
  congr 1 <;> funext i
  · simp only [zc_mk]; exact dot_mul B A (zc x) i
  · simp only [wc_mk]; exact wpow_mul B A (wc x) hx i

/-- For `A` invertible over `ℤ` and `V ⊆ Gⁿ`, infinitely many exponential
points of `φ_A(V)` give infinitely many of `V`. -/
lemma infExp_of_act (A B : Matrix (Fin n) (Fin n) ℤ) (hBA : B * A = 1) (V : Set (Pt n))
    (hV : V ⊆ torus n) (h : InfExp (act A '' V)) : InfExp V := by
  have hAB : A * B = 1 := mul_eq_one_comm.mp hBA
  let g : (Fin n → ℂ) → (Fin n → ℂ) := fun z i => dot (B i) z
  have key : ∀ u : Fin n → ℂ, (fun i => dot (A i) (fun k => dot (B k) u)) = u := by
    intro u; funext i
    rw [dot_mul, hAB, dot_one]
  have hg : Set.InjOn g {z | ExpPt (act A '' V) z} := by
    intro z _ z' _ hzz
    calc z = (fun i => dot (A i) (g z)) := (key z).symm
      _ = (fun i => dot (A i) (g z')) := by rw [hzz]
      _ = z' := key z'
  refine Set.Infinite.mono ?_ (h.image hg)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hxV, hx⟩ := hz
  have := congrArg (act B) hx
  rw [act_act B A x (hV hxV), hBA, act_one, act_exp] at this
  rw [this] at hxV
  exact hxV

/-! ### The quotient surface and the lift -/

/-- `π(z, w) = (z_1, z_2, w_1, w_2)`. -/
def proj (x : Pt 3) : Pt 2 := mk (fun i => zc x (Fin.castSucc i)) (fun i => wc x (Fin.castSucc i))

/-- Invariance of `V` along `H = {(1, 1, t)}`. -/
def HInv (V : Set (Pt 3)) : Prop :=
  ∀ x ∈ V, ∀ t : ℂ, t ≠ 0 → mk (zc x) (fun i => if i = 2 then wc x i * t else wc x i) ∈ V

/-- An exponential point `(y, e^y)` of `π(V)` lifts to one of `V` with `(z_1, z_2) = y`;
so infinitely many exponential points of `π(V)` (outside anything) give infinitely many of `V`. -/
lemma lift (V : Set (Pt 3)) (hV : V ⊆ torus 3) (hH : HInv V) (y : Fin 2 → ℂ) (hy : ExpPt (proj '' V) y) :
    ∃ z : Fin 3 → ℂ, ExpPt V z ∧ (fun i => z (Fin.castSucc i)) = y := by
  obtain ⟨x, hxV, hx⟩ := hy
  obtain ⟨hz, hw⟩ := mk_inj hx
  have hw3 : wc x 2 ≠ 0 := hV hxV 2
  have h0 : ∀ j : Fin 2, wc x (Fin.castSucc j) = Complex.exp (zc x (Fin.castSucc j)) := by
    intro j
    have a := congrFun hw j
    have b := congrFun hz j
    simp only [cexp] at a
    rw [a, ← b]
  refine ⟨zc x, ?_, hz⟩
  have := hH x hxV (Complex.exp (zc x 2) / wc x 2) (div_ne_zero (Complex.exp_ne_zero _) hw3)
  show mk (zc x) (cexp (zc x)) ∈ V
  convert this using 2
  funext i
  fin_cases i
  · show Complex.exp (zc x 0) = (if (0 : Fin 3) = 2 then _ else wc x 0)
    rw [ite_eq_right (by decide)]; exact (h0 0).symm
  · show Complex.exp (zc x 1) = (if (1 : Fin 3) = 2 then _ else wc x 1)
    rw [ite_eq_right (by decide)]; exact (h0 1).symm
  · show Complex.exp (zc x 2) = (if (2 : Fin 3) = 2 then wc x 2 * (Complex.exp (zc x 2) / wc x 2) else wc x 2)
    rw [ite_eq_left rfl, mul_div_cancel₀ _ hw3]

lemma lift_infExp (V : Set (Pt 3)) (hV : V ⊆ torus 3) (hH : HInv V) (E : Set (Fin 2 → ℂ))
    (hE : E.Infinite) (hEsub : ∀ y ∈ E, ExpPt (proj '' V) y) : InfExp V := by
  intro hfin
  apply hE
  have : E ⊆ (fun z : Fin 3 → ℂ => fun i : Fin 2 => z (Fin.castSucc i)) '' {z | ExpPt V z} := by
    intro y hy
    obtain ⟨z, hz, hzy⟩ := lift V hV hH y (hEsub y hy)
    exact ⟨z, hz, hzy⟩
  exact (hfin.image _).subset this

end Eac3

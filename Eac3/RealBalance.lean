/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealPair

/-!
# A finite list of balances for each missing coordinate

At least two summands in any vanishing sum of nonzero terms are within
a factor equal to the number of terms. Applied to a pairwise equation
this gives a bound for an integral linear form in the real logarithms.
-/

namespace Eac3.RealCase
noncomputable section

open Eac3.Leg MvPolynomial

lemma two_terms {ι : Type} {s : Finset ι} (hs : s.Nonempty) {f : ι → ℂ}
    (hn : ∀ i ∈ s, f i ≠ 0) (hz : ∑ i ∈ s, f i = 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ |logSize (f i) - logSize (f j)| ≤ Real.log s.card := by
  classical
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s (fun i => ‖f i‖) hs
  have he : ∑ j ∈ s.erase i, f j = -f i := by
    rw [Finset.sum_erase_eq_sub hi,hz,zero_sub]
  have hne : (s.erase i).Nonempty := by
    by_contra! h
    rw [h,Finset.sum_empty] at he
    exact hn _ hi (neg_eq_zero.mp he.symm)
  obtain ⟨j,hj,hm'⟩ := Finset.exists_max_image (s.erase i) (fun j => ‖f j‖) hne
  obtain ⟨hij,hj'⟩ := Finset.mem_erase.mp hj
  have hb : ‖f i‖ ≤ s.card * ‖f j‖ := by
    calc
      _ = ‖∑ j ∈ s.erase i, f j‖ := by rw [he,norm_neg]
      _ ≤ ∑ j ∈ s.erase i, ‖f j‖ := norm_sum_le _ _
      _ ≤ (s.erase i).card • ‖f j‖ := Finset.sum_le_card_nsmul _ _ _ hm'
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) (norm_nonneg _)
  have hcard : 0 < s.card := Finset.card_pos.mpr hs
  have hl := Real.log_le_log (norm_pos_iff.mpr (hn i hi)) hb
  have hh := Real.log_le_log (norm_pos_iff.mpr (hn j hj')) (hm j hj')
  rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr (hn j hj'))] at hl
  refine ⟨i,hi,j,hj',hij.symm,?_⟩
  unfold logSize
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  linarith

def difference (i j : Fin 3) (x y : Exps) : Row :=
  Pi.single i ((x.2:ℤ)-y.2) + Pi.single j ((x.1:ℤ)-y.1)

lemma difference_ne {i j : Fin 3} {x y : Exps} (hij : i ≠ j) (hne : x ≠ y) :
    difference i j x y ≠ 0 := by
  intro h
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [difference,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hij,
    Pi.single_eq_of_ne hij.symm,Pi.zero_apply,add_zero,zero_add,sub_eq_zero,Int.natCast_inj] at hi hj
  exact hne (Sigma.ext hj (heq_of_eq hi))

lemma dot_difference (i j : Fin 3) (x y : Exps) (w : ZSpace) :
    (dot (difference i j x y) w).re =
      ((x.2:ℝ)-y.2) * (w i).re + ((x.1:ℝ)-y.1) * (w j).re := by
  rw [dot_re]
  simp [difference,Pi.single_apply,add_mul,Finset.sum_add_distrib,ite_mul]

lemma log_monomial {v : ℂ} (hv : v ≠ 0) (x y : ℂ) (i j : ℕ) :
    logSize (v * Complex.exp x ^ i * Complex.exp y ^ j) =
      logSize v + i*x.re + j*y.re := by
  have hx := Real.exp_pos x.re
  have hy := Real.exp_pos y.re
  have hv' := norm_pos_iff.mpr hv
  unfold logSize
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_exp,Complex.norm_exp,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp]

abbrev Test := Row × AddPoly × AddPoly

def offset (z : ZSpace) (t : Test) : ℝ :=
  logSize (eval z t.2.2) - logSize (eval z t.2.1)

def Valid (F : AddPoly) (k : Fin 3) (t : Test) : Prop :=
  t.1 ≠ 0 ∧ t.1 k = 0 ∧ ¬ F ∣ t.2.1 ∧ ¬ F ∣ t.2.2

def Balances (V : Set (Pt 3)) (T : Finset Test) (C : ℝ) : Prop :=
  ∀ z w : ZSpace, mk z (cexp w) ∈ V →
    (∀ t ∈ T, eval z t.2.1 ≠ 0 ∧ eval z t.2.2 ≠ 0) →
    ∃ t ∈ T, |(dot t.1 w).re - offset z t| ≤ C

variable {V : Set (Pt 3)} {F : AddPoly}

set_option maxHeartbeats 750000 in
lemma pair_tests (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hm : Pi.single i 1 ∉ Mv V hi) :
    ∃ (T : Finset Test) (C : ℝ), 0 ≤ C ∧ (∀ t ∈ T, Valid F k t) ∧ Balances V T C := by
  classical
  obtain ⟨s,G,hs,hG,hrel⟩ := ordered_pair hc hi hd hF i j hm
  have htwo : ∀ x ∈ s, ∃ y ∈ s, x ≠ y := by
    intro x hx
    by_contra! h
    have hsingle : s = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => (h y hy).symm⟩
    have hvan : G x ∈ vanishingIdeal ℂ (zc '' V) := by
      rw [mem_vanishingIdeal_iff,Set.forall_mem_image]
      intro v hv
      have he := hrel v hv
      rw [hsingle,Finset.sum_singleton] at he
      rw [aeval_eq_eval]
      exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
        (pow_ne_zero _ (hc.1 hv j)))).resolve_right (pow_ne_zero _ (hc.1 hv i))
    rw [hF.2,Ideal.mem_span_singleton] at hvan
    exact hG _ hx hvan
  let p : Exps × Exps → Test := fun a => (difference i j a.1 a.2,G a.1,G a.2)
  let T := s.offDiag.image p
  have hmem {x y} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) : p (x,y) ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩)
  refine ⟨T,Real.log s.card,Real.log_natCast_nonneg _,?_,?_⟩
  · intro t ht
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hx,hy,hne⟩ := Finset.mem_offDiag.mp hxy
    exact ⟨difference_ne hij hne,by simp [p,difference,hki,hkj],hG _ hx,hG _ hy⟩
  intro z w hv hT
  have hg (x) (hx : x ∈ s) : eval z (G x) ≠ 0 := by
    obtain ⟨y,hy,hne⟩ := htwo x hx
    exact (hT _ (hmem hx hy hne)).1
  let f := fun x : Exps => eval z (G x) * Complex.exp (w i) ^ x.2 * Complex.exp (w j) ^ x.1
  have hn (x) (hx : x ∈ s) : f x ≠ 0 := mul_ne_zero
    (mul_ne_zero (hg x hx) (pow_ne_zero _ (Complex.exp_ne_zero _)))
    (pow_ne_zero _ (Complex.exp_ne_zero _))
  obtain ⟨x,hx,y,hy,hxy,he⟩ := two_terms (f := f) hs hn (hrel (mk z (cexp w)) hv)
  refine ⟨p (x,y),hmem hx hy hxy,?_⟩
  unfold f at he
  rw [log_monomial (hg _ hx),log_monomial (hg _ hy)] at he
  change |(dot (difference i j x y) w).re - (logSize (eval z (G y)) - logSize (eval z (G x)))| ≤ _
  rw [dot_difference,abs_le]
  rw [abs_le] at he
  constructor <;> linarith

lemma triple_tests (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hh : 2 ≤ hv V hi) (k : Fin 3) :
    ∃ (T : Finset Test) (C : ℝ), 0 ≤ C ∧ (∀ t ∈ T, Valid F k t) ∧ Balances V T C := by
  obtain ⟨i,j,hij,hki,hkj⟩ : ∃ i j : Fin 3, i ≠ j ∧ k ≠ i ∧ k ≠ j := by
    fin_cases k
    · exact ⟨1,2,by decide⟩
    · exact ⟨0,2,by decide⟩
    · exact ⟨0,1,by decide⟩
  rcases free_of_pair hi hc.1 hh hij with hm|hm
  · exact pair_tests hc hi hd hF hij hki hkj hm
  · exact pair_tests hc hi hd hF hij.symm hkj hki hm

end
end Eac3.RealCase

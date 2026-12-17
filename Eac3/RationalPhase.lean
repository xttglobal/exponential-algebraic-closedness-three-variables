/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalPullback

/-!
# A sheet on which the exponential grows

The base ray remains imaginary if the ramified parameter is rotated by
an integral multiple of π/e. When the pole has order a with 0 < a < e,
the nearest such rotation brings its leading coefficient strictly into
the right half-plane.
-/

open Complex MvPolynomial
noncomputable section
namespace Eac3.RationalFactor

variable {a e : ℕ} {A c : ℂ}

lemma phase_angle (ha : 0 < a) (he : a < e) (u : ℝ) :
    ∃ θ : ℝ, (∃ n : ℤ, (e:ℝ) * θ = n * Real.pi) ∧
      |u - a * θ| < Real.pi / 2 := by
  let d := (a:ℝ) * Real.pi / e
  have he' : 0 < (e:ℝ) := by exact_mod_cast (ha.trans he)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < Real.pi := by
    rw [show d = _ from rfl,div_lt_iff₀ he',mul_comm Real.pi]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast he) Real.pi_pos
  let n := round (u / d)
  let θ := (n:ℝ) * Real.pi / e
  refine ⟨θ,⟨n,mul_div_cancel₀ _ he'.ne'⟩,?_⟩
  have heq : u - a * θ = d * (u/d - n) := by
    rw [mul_sub,mul_div_cancel₀ _ hd.ne']
    unfold d θ
    ring
  rw [heq,abs_mul,abs_of_pos hd]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round (u/d)) hd.le).trans_lt (by linarith)

lemma phase_root (ha : 0 < a) (he : a < e) (hc : c ≠ 0) :
    ∃ β : ℂ, β ≠ 0 ∧ (β^e = 1 ∨ β^e = -1) ∧ 0 < (c / β^a).re := by
  obtain ⟨θ,⟨n,hn⟩,hθ⟩ := phase_angle ha he c.arg
  let β := Complex.exp ((θ:ℂ) * Complex.I)
  refine ⟨β,Complex.exp_ne_zero _,?_,?_⟩
  · apply sq_eq_one_iff.mp
    have hn' : (e:ℂ) * θ = (n:ℂ) * Real.pi := by exact_mod_cast hn
    unfold β
    rw [← Complex.exp_nat_mul,← Complex.exp_nat_mul,← mul_assoc (e:ℂ),hn']
    convert Complex.exp_int_mul_two_pi_mul_I n using 2
    push_cast
    ring
  · have hc' : c / β^a =
        (‖c‖:ℂ) * Complex.exp (((c.arg - a*θ : ℝ):ℂ) * Complex.I) := by
      unfold β
      rw [← Complex.exp_nat_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,
        sub_mul,mul_assoc (a:ℂ),Complex.exp_sub,← mul_div_assoc,
        Complex.norm_mul_exp_arg_mul_I]
    rw [hc',Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
    exact mul_pos (norm_pos_iff.mpr hc) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ))

lemma ray_properties {q : ℚ} {B : MvPolynomial (Fin 3) ℂ}
    (hA : A ≠ 0) (him : A.re = 0) (hh : B.IsHomogeneous B.totalDegree)
    (hb : eval (Fin.cons 0 ![A,A*q]) B ≠ 0)
    {β : ℂ} (hβ : β ≠ 0) (hβe : β^e = 1 ∨ β^e = -1) :
    let b := coords A e (β,(q:ℂ))
    b ≠ 0 ∧ (∀ i, (b i).re = 0) ∧ eval (Fin.cons 0 b) B ≠ 0 := by
  let b := coords A e (β,(q:ℂ))
  have h0 : b 0 ≠ 0 := div_ne_zero hA (pow_ne_zero _ hβ)
  have hb' : Fin.cons 0 b = (β^e)⁻¹ • (Fin.cons 0 ![A,A*q] : Fin 3 → ℂ) := by
    funext i
    fin_cases i <;> simp [b,coords,div_eq_mul_inv,mul_comm]
  refine ⟨fun h => h0 (congrFun h _),?_,?_⟩
  · intro i
    rcases hβe with h | h <;> fin_cases i <;> simp [coords,h,him,div_neg]
  · rw [hb',hh.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hβ))) hb

end Eac3.RationalFactor

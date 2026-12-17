/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertRates

/-!
# Ratios with no exponential growth are independent of t

An irreducible factor of the denominator containing two t-powers
would give a finite pole unless it also divides the numerator.
Cancel these factors successively. With a single power left in the
denominator, comparison at both real ends forces the same power in
the numerator. Cross multiplication gives an identity over ℂ[x].
-/

open Polynomial
noncomputable section
namespace Eac3.Inert

variable {P Q : TPoly}

lemma two_term_factor (h : Q.natTrailingDegree < Q.natDegree) :
    ∃ R : TPoly, R ∣ Q ∧ Irreducible R ∧ R.natTrailingDegree < R.natDegree := by
  induction Q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at h
  | h₂ Q hQ => rw [natDegree_eq_zero_of_isUnit hQ] at h; omega
  | h₃ Q R hQ hR ih =>
    rw [natDegree_mul hR.ne_zero hQ,natTrailingDegree_mul hR.ne_zero hQ] at h
    by_cases hr : R.natTrailingDegree < R.natDegree
    · exact ⟨R,dvd_mul_right _ _,hR.irreducible,hr⟩
    obtain ⟨p,hp,hp',hp''⟩ := ih (by omega)
    exact ⟨p,hp.trans (dvd_mul_left _ _),hp',hp''⟩

lemma constant_nonzero_of_two_terms (hp : Irreducible P)
    (h : P.natTrailingDegree < P.natDegree) : P.coeff 0 ≠ 0 := by
  intro hz
  have hd : P.natDegree = 1 := by
    obtain ⟨a,ha⟩ := X_dvd_iff.mpr hz
    have hu := (hp.isUnit_or_isUnit ha).resolve_left not_isUnit_X
    rw [ha,natDegree_mul X_ne_zero hu.ne_zero,natDegree_X,natDegree_eq_zero_of_isUnit hu,add_zero]
  exact (natTrailingDegree_ne_zero.mpr ⟨hp.ne_zero,hz⟩) (by omega)

lemma single_term_ratio (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : Q.natDegree ≤ Q.natTrailingDegree) (h : ¬ Fast P Q) :
    C Q.leadingCoeff * P = C P.leadingCoeff * Q := by
  obtain ⟨h₁,h₂⟩ := exponents_nested hp hq h
  have h₃ := natTrailingDegree_le_natDegree P
  have h₄ := natTrailingDegree_le_natDegree Q
  ext i
  rw [coeff_C_mul,coeff_C_mul]
  rcases lt_trichotomy i P.natDegree with hl|hl|hl
  · rw [coeff_eq_zero_of_lt_natTrailingDegree (p := P) (by omega),
      coeff_eq_zero_of_lt_natTrailingDegree (p := Q) (by omega),mul_zero,mul_zero]
  · rw [hl,show P.natDegree = Q.natDegree by omega]
    unfold leadingCoeff
    rw [show P.natDegree = Q.natDegree by omega,mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt hl,coeff_eq_zero_of_natDegree_lt (p := Q) (by omega),
      mul_zero,mul_zero]

theorem ratio_independent (hq : Q ≠ 0) (h : ¬Fast P Q) :
    C Q.leadingCoeff * P = C P.leadingCoeff * Q := by
  induction Q using (measure (fun R : TPoly => R.natDegree)).wf.induction generalizing P with
  | h Q ih =>
    by_cases hp : P = 0
    · simp [hp]
    rcases le_or_gt Q.natDegree Q.natTrailingDegree with he|he
    · exact single_term_ratio hp hq he h
    obtain ⟨R,⟨Q',hQ⟩,hr,hr'⟩ := two_term_factor he
    have hrd : 0 < R.natDegree := Nat.zero_lt_of_lt hr'
    have hp' : R ∣ P := by
      by_contra hbad
      obtain ⟨x,hx,hx'⟩ := pole_point hr hrd (constant_nonzero_of_two_terms hr hr') hbad
      exact h (finite_pole (x₀ := x) (by rw [hQ,map_mul,hx,zero_mul]) hx')
    obtain ⟨P',hP⟩ := hp'
    have hn : Q' ≠ 0 := right_ne_zero_of_mul (hQ ▸ hq)
    have hlt : Q'.natDegree < Q.natDegree := by
      rw [hQ,natDegree_mul hr.ne_zero hn]
      omega
    have hc : ¬Fast P' Q' := fun h' => h (by rw [hP,hQ]; exact h'.mul R)
    have heq := ih Q' hlt hn hc
    rw [hP,hQ,leadingCoeff_mul,leadingCoeff_mul,map_mul,map_mul]
    calc
      _ = C R.leadingCoeff * R * (C Q'.leadingCoeff * P') := by ring
      _ = C R.leadingCoeff * R * (C P'.leadingCoeff * Q') := by rw [heq]
      _ = _ := by ring

end Eac3.Inert

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceFactor

/-!
# Homogeneity of the chosen factor and primitive linear forms

The least degree of a nonzero term is additive under multiplication,
as is the greatest degree.  For a homogeneous product these two numbers
agree, so they agree for each factor.
-/

namespace Eac3.Surface

open MvPolynomial

variable {n : ℕ}

lemma homogeneous_divisor {P q : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hp : P.IsHomogeneous d) (hp0 : P ≠ 0) (hq : q ∣ P) :
    q.IsHomogeneous q.totalDegree := by
  obtain ⟨r,rfl⟩ := hq
  obtain ⟨hq0,hr0⟩ := mul_ne_zero_iff.mp hp0
  have hdeg := hp.totalDegree hp0
  rw [totalDegree_mul_of_isDomain hq0 hr0] at hdeg
  have hord : (d : ℕ∞) ≤ MvPowerSeries.order (↑(q * r) : MvPowerSeries (Fin n) ℂ) := by
    apply MvPowerSeries.le_order
    intro e he
    rw [MvPolynomial.coeff_coe]
    exact hp.coeff_eq_zero (fun h => by rw [h] at he; exact lt_irrefl _ he)
  rw [MvPolynomial.coe_mul, MvPowerSeries.order_mul] at hord
  have hr : r.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hr0)
  obtain ⟨b,hb⟩ := hr
  have bound (a) (ha : a ∈ q.support) : Finsupp.degree a = q.totalDegree := by
    have ha' : MvPowerSeries.order (↑q : MvPowerSeries (Fin n) ℂ) ≤ Finsupp.degree a :=
      MvPowerSeries.order_le (d := a) (by rw [MvPolynomial.coeff_coe]; exact mem_support_iff.mp ha)
    have hb' : MvPowerSeries.order (↑r : MvPowerSeries (Fin n) ℂ) ≤ Finsupp.degree b :=
      MvPowerSeries.order_le (d := b) (by rw [MvPolynomial.coeff_coe]; exact mem_support_iff.mp hb)
    have hle : d ≤ Finsupp.degree a + Finsupp.degree b := by
      exact_mod_cast (hord.trans (add_le_add ha' hb'))
    have hla : Finsupp.degree a ≤ q.totalDegree := by
      rw [Finsupp.degree_apply]; exact le_totalDegree ha
    have hlb : Finsupp.degree b ≤ r.totalDegree := by
      rw [Finsupp.degree_apply]; exact le_totalDegree hb
    omega
  have he : homogeneousComponent q.totalDegree q = q := by
    ext a
    rw [coeff_homogeneousComponent]
    by_cases ha : a ∈ q.support
    · simp [bound a ha]
    · simp [notMem_support_iff.mp ha]
  have hf := homogeneousComponent_isHomogeneous q.totalDegree q
  rwa [he] at hf

lemma homogeneous_factor {F q : MvPolynomial (Fin n) ℂ} (hi : Irreducible F)
    (hq : q ∣ topForm F) : q.IsHomogeneous q.totalDegree :=
  homogeneous_divisor (homogeneousComponent_isHomogeneous _ F) (topForm_ne_zero hi.ne_zero) hq

lemma primitive_direction {m : Fin n → ℤ} (hm : m ≠ 0) :
    ∃ p : Fin n → ℤ, Primitive p ∧ Associated (linForm m) (linForm p) := by
  let g := Finset.univ.gcd m
  have hg : g ≠ 0 := by
    intro he
    exact hm (funext fun i => Finset.gcd_eq_zero_iff.mp he i (Finset.mem_univ _))
  let p := fun i => m i / g
  have hmp : m = g • p := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  refine ⟨p,?_,hmp.symm ▸ associated_linForm_smul p hg⟩
  intro d hd
  have hgd : g * d ∣ g := by
    apply Finset.dvd_gcd
    intro i _
    rw [show m i = g * p i from congrFun hmp i]
    exact mul_dvd_mul_left _ (hd i)
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg).mp (by simpa using hgd))

end Eac3.Surface

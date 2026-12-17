/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetExtend
import Eac3.RationalChart

/-!
# A ramified analytic sheet for a rational factor

A rational angular parameter can avoid any finite homogeneous exclusion
on the coordinate hyperplane. Normalizing its first free coordinate to
i makes this a purely imaginary direction.
-/

open MvPolynomial Filter Topology Metric

noncomputable section
namespace Eac3.RationalFactor

variable {F B : MvPolynomial (Fin 3) ℂ}

lemma imaginary_direction (hb : ¬ X 0 ∣ B) {k : ℕ} (hh : B.IsHomogeneous k) :
    ∃ q : ℚ, eval (Fin.cons 0 ![Complex.I,Complex.I*q]) B ≠ 0 := by
  obtain ⟨A,hA,q,hq⟩ := rational_point B hb
  have hd : (Complex.I / A) • (Fin.cons 0 ![A,A*q] : Fin 3 → ℂ) =
      Fin.cons 0 ![Complex.I,Complex.I*q] := by
    funext i
    fin_cases i <;> simp [← mul_assoc,div_mul_cancel₀ _ hA]
  refine ⟨q,?_⟩
  rw [← hd,hh.eval_smul]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero Complex.I_ne_zero hA)) hq

lemma analytic_direction (A : ℂ) (v : ℂ) : AnalyticAt ℂ (fun z : ℂ => ![A,A*z]) v := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const
  · exact analyticAt_const.mul analyticAt_id

set_option maxHeartbeats 750000 in
lemma normalized_sheet (hf : Irreducible F) (ht : X 0 ∣ topForm F)
    (B : MvPolynomial (Fin 3) ℂ) (hb : ¬X 0 ∣ B) (hh : B.IsHomogeneous B.totalDegree) :
    ∃ (A : ℂ) (q : ℚ) (e : ℕ) (G : ℂ × ℂ → ℂ),
      A ≠ 0 ∧ A.re = 0 ∧ 0 < e ∧ eval (Fin.cons 0 ![A,A*q]) B ≠ 0 ∧
      AnalyticAt ℂ G (0,(q:ℂ)) ∧ (∀ᶠ v in 𝓝 (q:ℂ), G (0,v) = 0) ∧
      ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), p.1 ≠ 0 →
        eval (Fin.cons (G p / p.1^e) (coords A e p)) F = 0 := by
  have hq : Irreducible (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) :=
    MvPolynomial.prime_X.irreducible
  obtain ⟨C,D,_,hc,hch,hD,hdir⟩ := Sheet.full_test hf hq ht (by simp) ∅ (by simp)
  obtain ⟨q,hgood⟩ := imaginary_direction (Sheet.bad_product hq hb hc) (hh.mul hch)
  rw [map_mul,mul_ne_zero_iff] at hgood
  let A := Complex.I
  let d := fun z : ℂ => ![A,A*z]
  have hw : eval (Fin.cons 0 (d q)) (X 0) = (0 : ℂ) := by simp
  obtain ⟨hD',⟨l,hl,ha,hr,hu⟩,hp⟩ := hdir _ _ hw hgood.2
  obtain ⟨δ,r,hδ,_,hl',hi,h⟩ := Sheet.disk_data ht hD' hw hl ha hr hu hp
  obtain ⟨e,G,he,hG,hG0,hs⟩ := Sheet.extend_ramification (analytic_direction A q) hD hδ hi
    (fun t ht h0 y hy => by
      obtain ⟨h1,h2,h3,_⟩ := h t ht h0 y hy
      exact ⟨h1,h2,h3⟩)
  refine ⟨A,q,e,G,Complex.I_ne_zero,Complex.I_re,he,hgood.1,hG,?_,?_⟩
  · have hnear : ∀ᶠ v in 𝓝 (q : ℂ), d v ∈ closedBall (d q) δ :=
      (analytic_direction A q).continuousAt.eventually (closedBall_mem_nhds _ hδ)
    filter_upwards [hnear,hG0] with v hv hv'
    rw [hv']
    simpa using (hl' _ hv).2
  · filter_upwards [hs] with p hp h0
    have hpoint : (p.1^e)⁻¹ • (Fin.cons (G p) (d p.2) : Fin 3 → ℂ) =
        Fin.cons (G p / p.1^e) (coords A e p) := by
      funext i
      fin_cases i <;> simp [coords,d,div_eq_mul_inv,mul_comm]
    rw [← hpoint]
    exact hp h0

end Eac3.RationalFactor

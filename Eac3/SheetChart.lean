/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetDirection
import Eac3.RationalSlope

/-!
# Bounded and unbounded Puiseux charts at a rational factor

Once the common power of the radial parameter has been divided out,
a small change of rational slope makes the leading coefficient a unit.
The pole order of the first additive coordinate is strictly smaller
than the order of each radial denominator.
-/

open MvPolynomial Filter Topology

namespace Eac3.RationalFactor

variable {F B : MvPolynomial (Fin 3) ℂ} {A : ℂ} {q : ℚ} {e : ℕ}

lemma leading_slope {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g (0,(q:ℂ)))
    (hn : ¬ ∀ᶠ v in 𝓝 (q:ℂ), g (0,v) = 0)
    (hb : eval (Fin.cons 0 ![A,A*q]) B ≠ 0) {P : ℂ × ℂ → Prop}
    (hp : ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), P p) :
    ∃ v : ℚ, eval (Fin.cons 0 ![A,A*v]) B ≠ 0 ∧ AnalyticAt ℂ g (0,(v:ℂ)) ∧
      g (0,v) ≠ 0 ∧ ∀ᶠ p in 𝓝 ((0:ℂ),(v:ℂ)), P p := by
  have ht : Tendsto (fun z : ℂ => ((0:ℂ),z)) (𝓝[≠] (q:ℂ)) (𝓝 ((0:ℂ),(q:ℂ))) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ha : AnalyticAt ℂ (fun z : ℂ => g (0,z)) (q:ℂ) :=
    hg.comp (f := fun z : ℂ => ((0:ℂ),z)) (analyticAt_const.prod analyticAt_id)
  have hv := ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
  have hc : Continuous (fun z : ℂ => (Fin.cons 0 ![A,A*z] : Fin 3 → ℂ)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hbn := ((MvPolynomial.continuous_eval B).comp hc).continuousAt.eventually_ne
    (x := (q:ℂ)) hb
  refine rational_near (q := q) (P := fun v => eval (Fin.cons 0 ![A,A*v]) B ≠ 0 ∧
    AnalyticAt ℂ g (0,v) ∧ g (0,v) ≠ 0 ∧ ∀ᶠ p in 𝓝 ((0:ℂ),v), P p) ?_
  filter_upwards [hbn.filter_mono nhdsWithin_le_nhds,ht.eventually hg.eventually_analyticAt,
    hv,ht.eventually hp.eventually_nhds] with v h1 h2 h3 h4
  exact ⟨h1,h2,h3,h4⟩

set_option maxHeartbeats 600000 in
theorem ramified_chart (hf : Irreducible F) (ht : X 0 ∣ topForm F)
    (B : MvPolynomial (Fin 3) ℂ) (hb : ¬X 0 ∣ B) (hh : B.IsHomogeneous B.totalDegree) :
    ∃ (A : ℂ) (q : ℚ) (e : ℕ), A ≠ 0 ∧ A.re = 0 ∧ 0 < e ∧ eval (Fin.cons 0 ![A,A*q]) B ≠ 0 ∧
      ((∃ H, onSheet F A e q H) ∨ ∃ (a : ℕ) (g : ℂ × ℂ → ℂ), 0 < a ∧ a < e ∧
        AnalyticAt ℂ g (0,(q:ℂ)) ∧ g (0,(q:ℂ)) ≠ 0 ∧
        ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), p.1 ≠ 0 → eval (Fin.cons (g p / p.1^a) (coords A e p)) F = 0) := by
  obtain ⟨A,q,e,G,hA,hA',he,hb',hG,hG0,hs⟩ := normalized_sheet hf ht B hb hh
  by_cases h0 : ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), G p = 0
  · refine ⟨A,q,e,hA,hA',he,hb',Or.inl ⟨fun _ => 0,analyticAt_const,?_⟩⟩
    filter_upwards [h0,hs] with p hp h hp0
    simpa only [hp,zero_div] using h hp0
  obtain ⟨k,g,hg,heq,hn⟩ := analytic_remove_power hG h0
  have hk : 0 < k := by
    by_contra! h
    have ht' : Tendsto (fun z : ℂ => ((0:ℂ),z)) (𝓝 (q:ℂ)) (𝓝 ((0:ℂ),(q:ℂ))) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    apply hn
    filter_upwards [ht'.eventually heq,hG0] with z h1 h2
    simpa [Nat.eq_zero_of_le_zero h,h2] using h1.symm
  rcases le_or_gt e k with hle|hlt
  · refine ⟨A,q,e,hA,hA',he,hb',Or.inl
      ⟨fun p => p.1^(k-e) * g p,(analyticAt_fst.pow _).mul hg,?_⟩⟩
    filter_upwards [hs,heq] with p hp hp' hp0
    have he : G p / p.1^e = p.1^(k-e) * g p := by
      rw [hp',div_eq_iff (pow_ne_zero _ hp0),mul_right_comm,← pow_add,Nat.sub_add_cancel hle]
    rw [← he]
    exact hp hp0
  · have hu : ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), p.1 ≠ 0 →
        eval (Fin.cons (g p / p.1^(e-k)) (coords A e p)) F = 0 := by
      filter_upwards [hs,heq] with p hp hp' hp0
      have he : G p / p.1^e = g p / p.1^(e-k) := by
        rw [hp',div_eq_div_iff (pow_ne_zero _ hp0) (pow_ne_zero _ hp0),mul_comm (p.1^k),
          mul_assoc,← pow_add,Nat.add_sub_of_le hlt.le]
      rw [← he]
      exact hp hp0
    obtain ⟨v,hb'',hg',hn',hu'⟩ := leading_slope hg hn hb' hu
    exact ⟨A,v,e,hA,hA',he,hb'',Or.inr ⟨e-k,g,by omega,by omega,hg',hn',hu'⟩⟩

end Eac3.RationalFactor

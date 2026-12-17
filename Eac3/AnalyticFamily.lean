/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ConeSection

/-!
# Roots of polynomials with holomorphically varying coefficients

The parameter can now lie on a sheet of an algebraic surface. The degree
and derivative conditions only have to hold on that sheet.
-/

open MvPolynomial Set Filter Topology

namespace Eac3.Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {d : ℕ} {σ : Type}

omit [FiniteDimensional ℂ E] in
lemma analytic_eval {b : E → σ → ℂ} (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) U)
    (p : MvPolynomial σ ℂ) : AnalyticOnNhd ℂ (fun z => eval (b z) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (analyticOnNhd_const (𝕜 := ℂ) (s := U) (v := c))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (hb i)

omit [FiniteDimensional ℂ E] in
lemma analytic_value {b : E → σ → ℂ} (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) U)
    (p : Polynomial (MvPolynomial σ ℂ)) {z : E} (hz : z ∈ U) (w : ℂ) :
    AnalyticAt ℂ (fun y : E × ℂ => (p.map (eval (b y.1))).eval y.2) (z,w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add,Polynomial.eval_add]; exact hp.add hq
  | monomial j a =>
    simp only [Polynomial.map_monomial,Polynomial.eval_monomial]
    exact ((analytic_eval hb a z hz).comp (x := (z,w)) (f := Prod.fst) analyticAt_fst).mul (analyticAt_snd.pow _)

variable {p : E → Polynomial ℂ}

lemma local_root (ha : ∀ z ∈ U, ∀ w : ℂ,
      AnalyticAt ℂ (fun y : E × ℂ => (p y.1).eval y.2) (z,w))
    {x : E} (hx : x ∈ U) (w : ℂ) (hw : (p x).eval w = 0) (hs : (p x).Separable) :
    ∃ b : E → ℂ, b x = w ∧ AnalyticAt ℂ b x ∧
      (∀ᶠ y in 𝓝 x, (p y).eval (b y) = 0) ∧
      ∀ᶠ y in 𝓝 (x,w), (p y.1).eval y.2 = 0 → b y.1 = y.2 := by
  apply EAC21.implicit_scalar (ha x hx w) hw
  change deriv (fun y => (p x).eval y) w ≠ 0
  rw [Polynomial.deriv]
  exact Cone.simple_eval hs w hw

lemma covering (ho : IsOpen U) (ha : ∀ z ∈ U, ∀ w : ℂ,
      AnalyticAt ℂ (fun y : E × ℂ => (p y.1).eval y.2) (z,w))
    (hd : ∀ z ∈ U, (p z).natDegree = d) (hs : ∀ z ∈ U, (p z).Separable) :
    IsCoveringMapOn (Branches.proj fun z w => (p z).eval w = 0) U := by
  intro x hx
  obtain ⟨c,hc,he⟩ := Branches.roots_enum _ (hd x hx) (hs x hx).ne_zero
    (Cone.simple_eval (hs x hx))
  have hc' (i) := (he (c i)).mpr ⟨i,rfl⟩
  choose b hbx hb hroot _ using fun i => local_root ha hx (c i) (hc' i) (hs x hx)
  have hreg : ∀ᶠ z in 𝓝 x, ∀ i, AnalyticAt ℂ (b i) z ∧ (p z).eval (b i z) = 0 :=
    eventually_all.mpr fun i => (hb i).eventually_analyticAt.and (hroot i)
  have hsep : ∀ᶠ z in 𝓝 x, ∀ i j, b i z = b j z → i = j := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    have hne : b i x - b j x ≠ 0 := sub_ne_zero.mpr (by rw [hbx, hbx]; exact hc.ne hij)
    filter_upwards [((hb i).continuousAt.sub (hb j).continuousAt).eventually_ne hne] with z hz h
    exact (hz (sub_eq_zero.mpr h)).elim
  have hU : ∀ᶠ z in 𝓝 x, z ∈ U := ho.mem_nhds hx
  obtain ⟨W,hW,hopen,hxW⟩ := mem_nhds_iff.mp (hU.and (hreg.and hsep))
  have hcont (i) : ContinuousOn (b i) W :=
    fun y hy => ((hW hy).2.1 i).1.continuousAt.continuousWithinAt
  have hinj (y) (hy : y ∈ W) : Function.Injective fun i => b i y :=
    fun _ _ => (hW hy).2.2 _ _
  have heq (y) (hy : y ∈ W) := Branches.exhaust_of_card _ (hd y (hW hy).1)
    (hs y (hW hy).1).ne_zero _ (hinj y hy) (fun i => ((hW hy).2.1 i).2)
  exact (Branches.evenly_covered (F := fun z w => (p z).eval w = 0) x hxW hopen b hcont hinj
    heq).to_isEvenlyCovered_preimage

theorem roots (ho : IsOpen U) (hsc : IsSimplyConnected U) (hne : U.Nonempty)
    (ha : ∀ z ∈ U, ∀ w : ℂ, AnalyticAt ℂ (fun y : E × ℂ => (p y.1).eval y.2) (z,w))
    (hd : ∀ z ∈ U, (p z).natDegree = d) (hs : ∀ z ∈ U, (p z).Separable) :
    ∃ r : Fin d → E → ℂ, (∀ i, AnalyticOnNhd ℂ (r i) U) ∧
      ∀ z ∈ U, ∀ w : ℂ, (p z).eval w = 0 ↔ ∃ i, r i z = w := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,_,hb⟩ := Branches.roots_enum _ (hd x hx) (hs x hx).ne_zero (Cone.simple_eval (hs x hx))
  obtain ⟨r,hr,he⟩ := Branches.global_sections ho hsc (covering ho ha hd hs) ⟨x,hx⟩ b hb
  refine ⟨r,?_,he⟩
  intro i z hz
  have hroot (y) (hy : y ∈ U) := (he y hy _).mpr ⟨i,rfl⟩
  obtain ⟨g,_,hg,_,hu⟩ := local_root ha hz (r i z) (hroot z hz) (hs z hz)
  have hcont : ContinuousAt (fun y => (y,r i y)) z :=
    continuousAt_id.prodMk ((hr i).continuousAt (ho.mem_nhds hz))
  apply hg.congr
  filter_upwards [ho.mem_nhds hz,hcont.eventually hu] with y hy he'
  exact he' (hroot y hy)

end Eac3.Family

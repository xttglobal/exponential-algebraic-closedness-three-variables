/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceProjection
import EAC21.Parametrization

/-!
# Exponential substitution on a moving surface chart

When the height of a graph over a two-dimensional ball varies along
one coordinate, the other coordinate, the height, and the exponential
of the height satisfy no polynomial relation. On each of a family of
parallel slices the identity theorem extends an equation in the height
to the whole complex line. The infinitely many periods of the exponential
then force the polynomial to vanish.
-/

open MvPolynomial Set Filter Topology
noncomputable section
namespace Eac3.RationalFactor

abbrev Plane := Fin 2 → ℂ

def graph (H : Plane → ℂ) (y : Plane) : SurfaceIndex → ℂ :=
  Sum.elim (Fin.cons (H y) y) (fun _ => Complex.exp (H y))

def indices (j : Fin 2) : Fin 3 → SurfaceIndex := ![.inl 0,.inl j.succ,.inr ()]

lemma coordinates (H : Plane → ℂ) (y : Plane) (j : Fin 2) :
    graph H y ∘ indices j = ![H y,y j,Complex.exp (H y)] := by
  funext i
  fin_cases i <;> simp [graph,indices]

lemma period_fibre {w : ℂ} (hw : w ≠ 0) : {t | Complex.exp t = w}.Infinite := by
  let r : ℂ := 2 * Real.pi * Complex.I
  have hr : r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let f := fun k : ℕ => Complex.log w + (k : ℂ) * r
  have hf : Function.Injective f := by
    intro a b h
    exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hr (add_left_cancel h))
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨k,rfl⟩
  change Complex.exp (Complex.log w + (k:ℂ) * r) = w
  rw [Complex.exp_add,Complex.exp_log hw,show Complex.exp (k * r) = 1 from
    Complex.exp_nat_mul_two_pi_mul_I k,mul_one]

lemma period_identity (P : MvPolynomial (Fin 3) ℂ) {u : ℂ}
    (h : ∀ t, eval ![t,u,Complex.exp t] P = 0) {w : ℂ} (hw : w ≠ 0) (x : ℂ) :
    eval ![x,u,w] P = 0 := by
  let a : Fin 3 → MvPolynomial Unit ℂ := ![X (),C u,C w]
  let Q := bind₁ a P
  have he (z : Unit → ℂ) : eval z Q = eval ![z (),u,w] P := by
    have e := aeval_bind₁ z a P
    simp only [aeval_eq_eval] at e
    have he' : (fun i => eval z (a i)) = ![z (),u,w] := by
      funext i
      fin_cases i <;> simp [a]
    rw [he'] at e
    exact e
  have hQ : Q = 0 := by
    apply MvPolynomial.funext_set (fun _ => {t | Complex.exp t = w}) (fun _ => period_fibre hw)
    intro z hz
    have hz' : Complex.exp (z ()) = w := hz () trivial
    rw [he,map_zero,← hz']
    exact h _
  simpa only [hQ,map_zero] using (he fun _ => x).symm

lemma identity_on_image {T : Set ℂ} (hT : IsPreconnected T) {x y : ℂ}
    (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Set.univ) (hz : ∀ t ∈ T, f t = 0) :
    ∀ t, f t = 0 := by
  have hn : ¬ IsDiscrete T := fun hd => hne (hT.isDiscrete_iff_subsingleton.mp hd hx hy)
  rw [isDiscrete_iff_nhdsNE] at hn
  push Not at hn
  obtain ⟨z,_,hn⟩ := hn
  have hfr : ∃ᶠ v in 𝓝[≠] z, f v = 0 := by
    intro h
    apply hn.ne
    rw [← disjoint_iff, Filter.disjoint_principal_right]
    filter_upwards [h] with v hv ht
    exact hv (hz v ht)
  exact fun t => hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ z) hfr (mem_univ t)

lemma parallel_slice {U : Set Plane} (hc : Convex ℝ U) {H : Plane → ℂ} (hh : ContinuousOn H U)
    (j : Fin 2) {a b : Plane} (ha : a ∈ U) (hb : b ∈ U)
    (hu : a j = b j) (hn : H a ≠ H b) (P : MvPolynomial (Fin 3) ℂ)
    (hp : ∀ y ∈ U, eval ![H y,y j,Complex.exp (H y)] P = 0) :
    ∀ t, eval ![t,a j,Complex.exp t] P = 0 := by
  let D := U ∩ {y | y j = a j}
  have hD : Convex ℝ D := by
    refine hc.inter ?_
    intro x hx y hy u v _ _ huv
    change x j = a j at hx
    change y j = a j at hy
    change (u • x + v • y) j = a j
    rw [Pi.add_apply,Pi.smul_apply, Pi.smul_apply,hx,hy,← add_smul,huv,one_smul]
  have ha' : a ∈ D := ⟨ha,rfl⟩
  have hb' : b ∈ D := ⟨hb,hu.symm⟩
  apply identity_on_image (hD.isPreconnected.image H (hh.mono inter_subset_left))
    (mem_image_of_mem _ ha') (mem_image_of_mem _ hb') hn
  · intro t _
    have hg : AnalyticAt ℂ (fun z => ![z,a j,Complex.exp z]) t := by
      apply analyticAt_pi_iff.mpr
      intro i
      fin_cases i
      · exact analyticAt_id
      · exact analyticAt_const
      · exact analyticAt_cexp
    exact (EAC21.analyticAt_eval_base P _).comp hg
  · rintro _ ⟨y,hy,rfl⟩
    have he : y j = a j := hy.2
    rw [← he]
    exact hp y hy.1

theorem independent_slice {U : Set Plane} (ho : IsOpen U) (hc : Convex ℝ U)
    {H : Plane → ℂ} (hh : ContinuousOn H U)
    (j : Fin 2) {a b : Plane} (ha : a ∈ U) (hb : b ∈ U)
    (hu : a j = b j) (hn : H a ≠ H b) :
    (vanishingIdeal ℂ (graph H '' U)).comap (rename (indices j)) = ⊥ := by
  apply eq_bot_iff.mpr
  intro P hP
  have hp (y) (hy : y ∈ U) : eval ![H y,y j,Complex.exp (H y)] P = 0 := by
    have he := mem_vanishingIdeal_iff.mp (show rename (indices j) P ∈
      vanishingIdeal ℂ (graph H '' U) from hP) _ (mem_image_of_mem _ hy)
    rwa [aeval_rename,aeval_eq_eval,coordinates] at he
  let shift := fun (y : Plane) (u : ℂ) => y + fun _ => u - a j
  have hshift (y : Plane) : Tendsto (shift y) (𝓝 (a j)) (𝓝 y) := by
    have hm : Continuous (shift y) := by unfold shift; fun_prop
    have e : shift y (a j) = y := by funext i; simp [shift]
    simpa only [e] using hm.tendsto (a j)
  have hne : ∀ᶠ u in 𝓝 (a j), H (shift a u) ≠ H (shift b u) := by
    have ht := ((hh.continuousAt (ho.mem_nhds ha)).tendsto.comp (hshift a)).sub
      ((hh.continuousAt (ho.mem_nhds hb)).tendsto.comp (hshift b))
    exact (ht.eventually_ne (sub_ne_zero.mpr hn)).mono fun _ h => sub_ne_zero.mp h
  have he : ∀ᶠ u in 𝓝 (a j), ∀ t, eval ![t,u,Complex.exp t] P = 0 := by
    filter_upwards [(hshift a).eventually (ho.mem_nhds ha), (hshift b).eventually
      (ho.mem_nhds hb),hne] with u hau hbu hnu
    have ha' : shift a u j = u := by simp [shift]
    have hb' : shift b u j = u := by simp [shift,← hu]
    simpa only [ha'] using parallel_slice hc hh j hau hbu (ha'.trans hb'.symm) hnu P hp
  apply Ideal.mem_bot.mpr
  let z₀ : Fin 3 → ℂ := ![0,a j,1]
  apply EAC21.polynomial_zero_of_eventually (x := z₀)
  have ht : Tendsto (fun z : Fin 3 → ℂ => z 1) (𝓝 z₀) (𝓝 (a j)) :=
    (continuous_apply _).tendsto _
  have hw : ∀ᶠ z in 𝓝 z₀, z 2 ≠ 0 :=
    (continuous_apply (2 : Fin 3)).continuousAt.eventually_ne (by simp [z₀])
  filter_upwards [ht.eventually he,hw] with z hz hz'
  have hid : ![z 0,z 1,z 2] = z := by funext i; fin_cases i <;> rfl
  simpa only [hid] using period_identity P hz hz' (z 0)

end Eac3.RationalFactor

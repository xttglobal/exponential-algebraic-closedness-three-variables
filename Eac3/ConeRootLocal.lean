/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs
import EAC21.Implicit

/-!
# Simple roots of polynomial families

At a fixed parameter, the derivative condition gives one distinct root
for every unit of degree. The complex implicit function theorem gives
a local analytic function through each root, unique among nearby roots.
On shrinking the neighbourhood, these functions stay distinct and the
degree bound forces them to exhaust all roots.
-/

open MvPolynomial Set Filter Topology
noncomputable section
namespace Eac3.Branches

variable {n d : ℕ} {U : Set (Fin n → ℂ)}

abbrev Family (n : ℕ) := Polynomial (MvPolynomial (Fin n) ℂ)

def value (P : Family n) (x : (Fin n → ℂ) × ℂ) : ℂ :=
  (P.map (eval x.1)).eval x.2

lemma analytic_value (P : Family n) (x : (Fin n → ℂ) × ℂ) :
    AnalyticAt ℂ (value P) x := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : value (p+q) = value p + value q := by
      funext y
      simp [value, Polynomial.map_add]
    rw [he]
    exact hp.add hq
  | monomial k a =>
    have he : value (Polynomial.monomial k a) =
        fun y : (Fin n → ℂ) × ℂ => eval y.1 a * y.2 ^ k := by
      funext y
      rw [value, Polynomial.map_monomial, Polynomial.eval_monomial]
    rw [he]
    exact ((EAC21.analyticAt_eval_base a x.1).comp analyticAt_fst).mul (analyticAt_snd.pow _)

lemma local_root (P : Family n) (x : Fin n → ℂ) (w : ℂ)
    (hw : (P.map (eval x)).eval w = 0)
    (hs : (P.map (eval x)).derivative.eval w ≠ 0) :
    ∃ b : (Fin n → ℂ) → ℂ, b x = w ∧ AnalyticAt ℂ b x ∧
      (∀ᶠ y in 𝓝 x, (P.map (eval y)).eval (b y) = 0) ∧
      ∀ᶠ p in 𝓝 (x,w), value P p = 0 → b p.1 = p.2 := by
  apply EAC21.implicit_scalar (analytic_value P (x,w)) hw
  change deriv (fun y => (P.map (eval x)).eval y) w ≠ 0
  rwa [Polynomial.deriv]

/-- A continuous choice of a simple root is analytic. -/
lemma analytic_root {P : Family n} (ho : IsOpen U)
    (hs : ∀ z ∈ U, ∀ w : ℂ, (P.map (eval z)).eval w = 0 →
      (P.map (eval z)).derivative.eval w ≠ 0)
    {b : (Fin n → ℂ) → ℂ} (hc : ContinuousOn b U)
    (hb : ∀ x ∈ U, (P.map (eval x)).eval (b x) = 0) : AnalyticOnNhd ℂ b U := by
  intro x hx
  obtain ⟨r,_,hr,_,huniq⟩ := local_root P x (b x) (hb x hx) (hs x hx _ (hb x hx))
  have hcont : ContinuousAt (fun z => (z,b z)) x :=
    continuousAt_id.prodMk (hc.continuousAt (ho.mem_nhds hx))
  apply hr.congr
  filter_upwards [ho.mem_nhds hx, hcont.eventually huniq] with y hy he
  exact he (hb y hy)

lemma roots_enum (p : Polynomial ℂ) (hd : p.natDegree = d) (hn : p ≠ 0)
    (hs : ∀ w : ℂ, p.eval w = 0 → p.derivative.eval w ≠ 0) :
    ∃ b : Fin d → ℂ, Function.Injective b ∧
      ∀ w : ℂ, p.eval w = 0 ↔ ∃ i, b i = w := by
  classical
  have hnodup : p.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro a
    rw [Polynomial.count_roots]
    by_contra! h
    obtain ⟨hp,hp'⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hn).mp h
    exact hs a hp hp'
  let s := p.roots.toFinset
  have hcard : Fintype.card s = d := by
    rw [Fintype.card_coe, show s = p.roots.toFinset from rfl,
      Multiset.toFinset_card_of_nodup hnodup, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hd]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun w => ?_⟩
  have he : p.eval w = 0 ↔ w ∈ s :=
    ((Polynomial.mem_roots hn).symm.trans Multiset.mem_toFinset.symm)
  rw [he]
  constructor
  · intro hw
    obtain ⟨i,hi⟩ := e.surjective ⟨w,hw⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (e i).2

lemma exhaust_of_card (p : Polynomial ℂ) (hd : p.natDegree = d) (hn : p ≠ 0)
    (b : Fin d → ℂ) (hi : Function.Injective b) (hb : ∀ i, p.eval (b i) = 0) :
    ∀ w, p.eval w = 0 ↔ ∃ i, b i = w := by
  classical
  let s := Finset.univ.image b
  have hsub : s ⊆ p.roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hb i))
  have he : s = p.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le hsub
    have hc : s.card = d := by
      rw [show s = _ from rfl, Finset.card_image_of_injective _ hi, Finset.card_univ,
        Fintype.card_fin]
    rw [hc, ← hd]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  intro w
  have h : p.eval w = 0 ↔ w ∈ p.roots.toFinset :=
    (Polynomial.mem_roots hn).symm.trans Multiset.mem_toFinset.symm
  rw [h, ← he]
  simp [s]

/-- The enumerations on a neighbourhood have a fixed finite index type. -/
lemma local_enum (P : Family n) (ho : IsOpen U)
    (hd : ∀ z ∈ U, (P.map (eval z)).natDegree = d)
    (hn : ∀ z ∈ U, P.map (eval z) ≠ 0)
    (hs : ∀ z ∈ U, ∀ w : ℂ, (P.map (eval z)).eval w = 0 →
      (P.map (eval z)).derivative.eval w ≠ 0)
    {x : Fin n → ℂ} (hx : x ∈ U) :
    ∃ W : Set (Fin n → ℂ), x ∈ W ∧ IsOpen W ∧
      ∃ b : Fin d → (Fin n → ℂ) → ℂ, (∀ i, ContinuousOn (b i) W) ∧
      (∀ a ∈ W, Function.Injective fun i => b i a) ∧
      ∀ a ∈ W, ∀ w : ℂ, (P.map (eval a)).eval w = 0 ↔ ∃ i, b i a = w := by
  obtain ⟨c,hc,he⟩ := roots_enum _ (hd x hx) (hn x hx) (hs x hx)
  have hc' (i) := (he (c i)).mpr ⟨i,rfl⟩
  choose b hbx hb hroot _ using fun i => local_root P x (c i) (hc' i) (hs x hx _ (hc' i))
  have hreg : ∀ᶠ z in 𝓝 x, ∀ i, AnalyticAt ℂ (b i) z ∧ (P.map (eval z)).eval (b i z) = 0 :=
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
  refine ⟨W,hxW,hopen,b,fun i y hy => ((hW hy).2.1 i).1.continuousAt.continuousWithinAt,
    fun y hy _ _ => (hW hy).2.2 _ _,fun a ha => ?_⟩
  exact exhaust_of_card _ (hd a (hW ha).1) (hn a (hW ha).1) _
    (fun i j => (hW ha).2.2 i j) (fun i => ((hW ha).2.1 i).2)

end Eac3.Branches

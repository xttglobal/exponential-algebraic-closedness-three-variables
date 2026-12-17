/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# Covering spaces given by finitely many local graphs

The total space is the locus of a relation between a parameter and a
complex number. Local continuous enumerations with no repetitions give
a covering, including the possibility of an empty fibre. Lifting the
identity on a simply connected open set extends one enumeration at a
base point to the whole set.
-/

open Set Filter Topology

namespace Eac3.Branches

variable {X : Type} [TopologicalSpace X] {d : ℕ}

abbrev Total (F : X → ℂ → Prop) := {p : X × ℂ // F p.1 p.2}

def proj (F : X → ℂ → Prop) (p : Total F) := p.val.1

variable {F : X → ℂ → Prop} {W : Set X}

private lemma continuous_choice (b : Fin d → X → ℂ)
    (hb : ∀ i, ContinuousOn (b i) W) :
    Continuous fun p : W × Fin d => b p.2 p.1 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h : Continuous fun q : W × Fin d => b p.2 q.1 :=
    (hb p.2).comp_continuous (continuous_subtype_val.comp continuous_fst) (fun q => q.1.2)
  apply h.continuousAt.congr
  have hne : ∀ᶠ q : W × Fin d in 𝓝 p, q.2 = p.2 :=
    continuous_snd.continuousAt (isOpen_discrete {p.2} |>.mem_nhds (mem_singleton _))
  filter_upwards [hne] with q hq
  rw [hq]

/-- The inverse of an enumeration is continuous. Each index is detected
by testing equality to its graph, and there are only finitely many. -/
private lemma continuous_index {E : Type} [TopologicalSpace E]
    {z : E → X} {w : E → ℂ} (hz : Continuous z) (hw : Continuous w) (hzW : ∀ e, z e ∈ W)
    (b : Fin d → X → ℂ) (hb : ∀ i, ContinuousOn (b i) W)
    (hinj : ∀ x ∈ W, Function.Injective fun i => b i x)
    (idx : E → Fin d) (hidx : ∀ e, b (idx e) (z e) = w e) : Continuous idx := by
  apply continuous_iff_isClosed.mpr
  intro A _
  have he : idx ⁻¹' A = ⋃ i : A, {e | b i.val (z e) = w e} := by
    ext e
    rw [mem_iUnion]
    constructor
    · exact fun h => ⟨⟨idx e,h⟩,hidx e⟩
    · rintro ⟨i,hi⟩
      have h : i.val = idx e := hinj _ (hzW e) (hi.trans (hidx e).symm)
      change idx e ∈ A
      rw [← h]
      exact i.2
  rw [he]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq ((hb i.val).comp_continuous hz hzW) hw

lemma evenly_covered (x : X) (hx : x ∈ W) (ho : IsOpen W)
    (b : Fin d → X → ℂ) (hb : ∀ i, ContinuousOn (b i) W)
    (hinj : ∀ a ∈ W, Function.Injective fun i => b i a)
    (he : ∀ a ∈ W, ∀ w, F a w ↔ ∃ i, b i a = w) :
    IsEvenlyCovered (proj F) x (Fin d) := by
  let E := (proj F ⁻¹' W : Set (Total F))
  have hp : Continuous (proj F) := continuous_fst.comp continuous_subtype_val
  refine ⟨inferInstance, W, hx, ho, ho.preimage hp, ?_⟩
  have hex : ∀ p : E, ∃ i, b i p.1.val.1 = p.1.val.2 :=
    fun p => (he _ p.2 _).mp p.1.2
  choose idx hidx using hex
  have hcidx : Continuous idx :=
    continuous_index (hp.comp continuous_subtype_val)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun p => p.2) b hb hinj idx hidx
  let f : E → W × Fin d := fun p => (⟨p.1.val.1,p.2⟩,idx p)
  let g : W × Fin d → E := fun p =>
    ⟨⟨(p.1.val,b p.2 p.1), (he _ p.1.2 _).mpr ⟨p.2,rfl⟩⟩,p.1.2⟩
  have hf : Continuous f :=
    ((hp.comp continuous_subtype_val).subtype_mk fun p => p.2).prodMk hcidx
  have hg : Continuous g := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_choice b hb)
  have hl : Function.LeftInverse g f := by
    intro p
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (hidx p)))
  have hr : Function.RightInverse g f := by
    intro p
    exact Prod.ext rfl (hinj _ p.1.2 (hidx (g p)))
  exact ⟨⟨⟨f,g,hl,hr⟩,hf,hg⟩,fun _ => rfl⟩

/-- Lift the enumeration at x₀, then use uniqueness of lifts to show
that every point of every fibre is still represented. -/
theorem global_sections [LocallyPathConnectedSpace X]
    (ho : IsOpen W) (hs : IsSimplyConnected W) (hcov : IsCoveringMapOn (proj F) W)
    (x₀ : W) (b : Fin d → ℂ) (hb : ∀ w, F x₀ w ↔ ∃ i, b i = w) :
    ∃ r : Fin d → X → ℂ, (∀ i, ContinuousOn (r i) W) ∧
      ∀ x ∈ W, ∀ w, F x w ↔ ∃ i, r i x = w := by
  classical
  have := hs.simplyConnectedSpace
  have := ho.locallyPathConnectedSpace
  let incl : C(W,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let point (i : Fin d) : Total F := ⟨(x₀,b i),(hb _).mpr ⟨i,rfl⟩⟩
  have hl : ∀ i, ∃! s : C(W,Total F), s x₀ = point i ∧ proj F ∘ ⇑s = ⇑incl :=
    fun i => hcov.existsUnique_continuousMap_lifts incl (a₀ := x₀) (e₀ := point i) rfl
      (fun x => x.2)
  choose s hs' using fun i => (hl i).exists
  let r := fun i x => if h : x ∈ W then (s i ⟨x,h⟩).val.2 else (0 : ℂ)
  have hr (i) (x : W) : r i x = (s i x).val.2 := by simp [r]
  refine ⟨r,fun i => ?_,fun x hx w => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_snd.comp (continuous_subtype_val.comp (s i).continuous)).congr
      fun x => (hr i x).symm
  · let a : W := ⟨x,hx⟩
    constructor
    · intro hw
      let q : Total F := ⟨(x,w),hw⟩
      obtain ⟨t,⟨ht,hproj⟩,_⟩ :=
        hcov.existsUnique_continuousMap_lifts incl (a₀ := a) (e₀ := q) rfl (fun z => z.2)
      have hfirst : (t x₀).val.1 = x₀ := congrFun hproj x₀
      have hroot : F x₀ (t x₀).val.2 := hfirst ▸ (t x₀).2
      obtain ⟨i,hi⟩ := (hb _).mp hroot
      have he : s i = t := (hl i).unique (hs' i)
        ⟨Subtype.ext (Prod.ext hfirst hi.symm),hproj⟩
      refine ⟨i,?_⟩
      change r i a = w
      rw [hr,he,ht]
    · rintro ⟨i,rfl⟩
      have hfirst : (s i a).val.1 = x := congrFun (hs' i).2 a
      have hp := (s i a).2
      change F x (r i a)
      rw [hr, ← hfirst]
      exact hp

end Eac3.Branches

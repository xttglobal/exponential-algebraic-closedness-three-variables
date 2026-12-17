/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ProjectionStatements

/-!
# Projection dimension and the rank of the character lattice

In rank two, dropping the third pair gives a surface in two pairs of coordinates.
Freeness passes to its closure. Points outside the exceptional set lift to the threefold.
-/

open MvPolynomial

namespace Eac3

/-! ### The ideal of `π₁(V)` -/

lemma vI_zc {n : ℕ} (V : Set (Pt n)) :
    vanishingIdeal ℂ (zc '' V) = (Iv V).comap (rename (Sum.inl : Fin n → Fin n ⊕ Fin n)) := by
  ext f
  simp only [Ideal.mem_comap, Iv, mem_vanishingIdeal_iff, Set.forall_mem_image, aeval_eq_eval]
  refine forall₂_congr fun x _ => ?_
  rw [eval_rename]
  exact Iff.rfl

lemma vI_zc_prime {n : ℕ} {V : Set (Pt n)} (hI : IsIrred V) : (vanishingIdeal ℂ (zc '' V)).IsPrime := by
  rw [vI_zc]
  have := hI.2
  exact Ideal.comap_isPrime _ _

/-- `d = 0` does not occur: an irreducible `V` whose `π₁(V)` has a zero-dimensional closure lies in a hyperplane
`z₁ = a₁`, against additive freeness (Nullstellensatz: a maximal ideal of `ℂ[z]` is the ideal of a point). -/
lemma dimA_ne_zero {V : Set (Pt 3)} (hI : IsIrred V) (hf : AddFree V) :
    ringKrullDim (MvPolynomial (Fin 3) ℂ ⧸ vanishingIdeal ℂ (zc '' V)) ≠ 0 := by
  intro h0
  have hP : (vanishingIdeal ℂ (zc '' V)).IsPrime := vI_zc_prime hI
  have : Nontrivial (MvPolynomial (Fin 3) ℂ ⧸ vanishingIdeal ℂ (zc '' V)) :=
    Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  have : Ring.KrullDimLE 0 (MvPolynomial (Fin 3) ℂ ⧸ vanishingIdeal ℂ (zc '' V)) :=
    (ringKrullDimZero_iff_ringKrullDim_eq_zero).mpr h0
  have hfield : IsField (MvPolynomial (Fin 3) ℂ ⧸ vanishingIdeal ℂ (zc '' V)) :=
    Ring.KrullDimLE.isField_of_isDomain
  have hmax : (vanishingIdeal ℂ (zc '' V)).IsMaximal := Ideal.Quotient.maximal_of_isField _ hfield
  obtain ⟨x, hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton (K := ℂ)).mp hmax
  have hmem : (X 0 - C (x 0) : MvPolynomial (Fin 3) ℂ) ∈ vanishingIdeal ℂ (zc '' V) := by
    rw [hx, mem_vanishingIdeal_singleton_iff]; simp
  refine hf (Pi.single 0 1) (fun h => by have := congrFun h 0; simp at this) (x 0) ?_
  intro v hv
  have := (mem_vanishingIdeal_iff.mp hmem) (zc v) ⟨v, hv, rfl⟩
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at this
  simp [dot, Pi.single_apply, this]

lemma dimA_eq_one {V : Set (Pt 3)} (hI : IsIrred V) (hf : AddFree V)
    (h : ringKrullDim (MvPolynomial (Fin 3) ℂ ⧸ vanishingIdeal ℂ (zc '' V)) ≤ 1) : dimA (zc '' V) = 1 := by
  have h0 := dimA_ne_zero hI hf
  have hP : (vanishingIdeal ℂ (zc '' V)).IsPrime := vI_zc_prime hI
  have : Nontrivial (MvPolynomial (Fin 3) ℂ ⧸ vanishingIdeal ℂ (zc '' V)) :=
    Ideal.Quotient.nontrivial_iff.mpr hP.ne_top
  have hnn := ringKrullDim_nonneg_of_nontrivial (R := MvPolynomial (Fin 3) ℂ ⧸ vanishingIdeal ℂ (zc '' V))
  unfold dimA
  generalize ringKrullDim (MvPolynomial (Fin 3) ℂ ⧸ vanishingIdeal ℂ (zc '' V)) = d at h h0 hnn ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact absurd hnn (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have : (⊤ : ℕ∞) ≤ 1 := by exact_mod_cast h
      simp at this
    | coe k =>
      have h1 : (k : ℕ∞) ≤ 1 := by exact_mod_cast h
      have h2 : k ≤ 1 := by exact_mod_cast h1
      have h3 : k ≠ 0 := by rintro rfl; exact h0 rfl
      have : k = 1 := by omega
      subst this
      rfl

/-! ### `h = 2`: `M_V = ℤ m₁`, `m₁` primitive -/

lemma MV_rank_one {V : Set (Pt 3)} (hI : IsIrred V) (hT : V ⊆ torus 3) (h2 : hv V hI = 2) :
    ∃ m₁ : Fin 3 → ℤ, Primitive m₁ ∧ ∀ m, m ∈ Mv V hI ↔ ∃ t : ℤ, m = t • m₁ := by
  have := hI.2
  have hfr : Module.finrank ℤ (MVsub hI.1 hT) = 1 := by
    have h := h2
    unfold hv hV at h
    rw [span_MV hI.1 hT] at h
    have hle : Module.finrank ℤ (MVsub hI.1 hT) ≤ 3 := by
      have := Submodule.finrank_le (MVsub hI.1 hT); simpa using this
    omega
  let b := Module.finBasisOfFinrankEq ℤ (MVsub hI.1 hT) hfr
  set g : Fin 3 → ℤ := (b 0 : Fin 3 → ℤ) with hg
  have hgmem : g ∈ MV V := (b 0).2
  have hg0 : g ≠ 0 := by
    intro h
    apply b.ne_zero 0
    exact Subtype.ext h
  have hiff : ∀ m, m ∈ Mv V hI ↔ ∃ t : ℤ, m = t • g := by
    intro m
    constructor
    · intro hm
      refine ⟨b.repr ⟨m, hm⟩ 0, ?_⟩
      have hs := b.sum_repr ⟨m, hm⟩
      rw [Fin.sum_univ_one] at hs
      have := congrArg Subtype.val hs
      simpa [hg] using this.symm
    · rintro ⟨t, rfl⟩
      exact (MVsub hI.1 hT).smul_mem t hgmem
  refine ⟨g, ?_, hiff⟩
  intro d hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    apply hg0; funext i
    simpa using hd i
  set g' : Fin 3 → ℤ := fun i => g i / d
  have hgg : d • g' = g := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul, g']
    exact Int.mul_ediv_cancel' (hd i)
  have hg'mem : g' ∈ MV V := MV_saturated hd0 (by rw [hgg]; exact hgmem)
  obtain ⟨t, ht⟩ := (hiff g').mp hg'mem
  obtain ⟨i, hi⟩ : ∃ i, g i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hg0 (funext hcon)
  have hdt : d * t * g i = g i := by
    have := congrFun hgg i
    rw [ht] at this
    simpa [smul_eq_mul, mul_assoc] using this
  have : d * t = 1 := by
    have := mul_right_cancel₀ hi (hdt.trans (one_mul (g i)).symm)
    exact this
  exact isUnit_iff_exists_inv.mpr ⟨t, this⟩

/-! ### Powers of a single factor -/

lemma topForm_ne_zero {k : ℕ} {F : MvPolynomial (Fin k) ℂ} (hF : F ≠ 0) : topForm F ≠ 0 := by
  have hne : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact hF
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup F.support hne (fun s => s.sum fun _ e => e)
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin k) ℂ => p.coeff s) h0
  rw [topForm, coeff_homogeneousComponent, ite_eq_left] at hc
  · exact (mem_support_iff.mp hs) hc
  · rw [totalDegree, hsup, Finsupp.degree_apply]
    rfl

/-- In a UFD, a non-zero element all of whose irreducible factors are associated to `l` is `u · l^k`. -/
lemma factor_pow {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {P l : R} (hP : P ≠ 0)
    (h : ∀ q, Irreducible q → q ∣ P → Associated q l) :
    ∃ u : R, ∃ k : ℕ, IsUnit u ∧ P = u * l ^ k ∧ (k ≠ 0 → Irreducible l) := by
  have key : ∀ a : R, a ∣ P → ∃ u : R, ∃ k : ℕ, IsUnit u ∧ a = u * l ^ k ∧ (k ≠ 0 → Irreducible l) := by
    intro a
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ =>
      intro h0
      exact absurd (zero_dvd_iff.mp h0) hP
    | h₂ x hx =>
      intro _
      exact ⟨x, 0, hx, by simp, fun h => absurd rfl h⟩
    | h₃ a p _ hp ih =>
      intro hpa
      obtain ⟨u, k, hu, rfl, -⟩ := ih (dvd_of_mul_left_dvd hpa)
      have hass := h p hp.irreducible (dvd_of_mul_right_dvd hpa)
      have hl : Irreducible l := hass.irreducible hp.irreducible
      obtain ⟨v, hv⟩ := hass.symm
      -- `l * v = p`
      refine ⟨(v : R) * u, k + 1, (v.isUnit.mul hu), ?_, fun _ => hl⟩
      rw [← hv]; ring
  exact key P dvd_rfl

/-! ### The quotient surface is multiplicatively free -/

lemma wpow_proj (m : Fin 2 → ℤ) (x : Pt 3) :
    wpow m (wc (proj x)) = wpow (Fin.snoc (α := fun _ => ℤ) m 0) (wc x) := by
  have e0 : (Fin.snoc (α := fun _ => ℤ) m 0 : Fin 3 → ℤ) 0 = m 0 := rfl
  have e1 : (Fin.snoc (α := fun _ => ℤ) m 0 : Fin 3 → ℤ) 1 = m 1 := rfl
  have e2 : (Fin.snoc (α := fun _ => ℤ) m 0 : Fin 3 → ℤ) 2 = 0 := rfl
  simp [wpow, proj, Fin.prod_univ_three, Fin.prod_univ_two, e0, e1, e2]

lemma proj_mem_closG {V : Set (Pt 3)} (hT : V ⊆ torus 3) {x : Pt 3} (hx : x ∈ V) :
    proj x ∈ closG (proj '' V) :=
  ⟨proj_torus hT ⟨x, hx, rfl⟩, fun f hf => by
    have := (mem_vanishingIdeal_iff.mp hf) (proj x) ⟨x, hx, rfl⟩
    simpa using this⟩

lemma mulFree_closG {V : Set (Pt 3)} (hT : V ⊆ torus 3) (hf : MulFree V) : MulFree (closG (proj '' V)) := by
  intro m hm c hc hall
  refine hf (Fin.snoc (α := fun _ => ℤ) m 0) ?_ c hc ?_
  · intro h
    apply hm; funext i
    have := congrFun h i.castSucc
    simpa using this
  · intro x hx
    rw [← wpow_proj]
    exact hall _ (proj_mem_closG hT hx)

/-! ### The cases -/

/-- If the first two characters are algebraic, lift solutions from the quotient surface. -/
theorem case_h1_gen (hO2 : DominantAvoidance 2) (hE2 : E2Full) (hHI : HInvariance3) (hQS : QuotientSurface3)
    (hDP : DimProjLe) (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hV : HypV V) (hF : DenseIn V F)
    (hI : IsIrred V) (he1 : Pi.single 0 1 ∈ Mv V hI) (he2 : Pi.single 1 1 ∈ Mv V hI) : InfExp V := by
  have hH := hHI V F hV hF hI he1 he2
  obtain ⟨hdim, Cs, hCcl, hCsub, hCdim, hdiff, hcase⟩ := hQS V F hV hF hI he1 he2 hH
  have hcl := closG_closed _ (proj_torus hV.closed.1)
  have hirr := closG_irred hV.closed.1 hI
  have hmf := mulFree_closG hV.closed.1 hV.free.2
  set Sb := closG (proj '' V)
  suffices hinf : {z | ExpPt Sb z ∧ mk z (cexp z) ∉ Cs}.Infinite by
    refine lift_infExp V hV.closed.1 hH _ hinf ?_
    rintro y ⟨hy, hyC⟩
    exact hdiff ⟨hy, hyC⟩
  rcases hcase with hdom | ⟨G, hG, hGd⟩
  · obtain ⟨R, hRmem, hR0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hDP Cs hCdim)
    have h := hO2 Sb hcl hirr (by rw [hdim]; rfl) hdom R hR0
    refine h.mono ?_
    rintro z ⟨hz, hRz⟩
    refine ⟨hz, fun hC => hRz ?_⟩
    have := (mem_vanishingIdeal_iff.mp hRmem) z ⟨_, hC, by simp only [zc_mk]⟩
    simpa using this
  · exact hE2 G hG Sb Cs hcl hirr hdim hGd hmf hCcl hCsub hCdim

theorem case_h1 (hO2 : DominantAvoidance 2) (hE2 : E2Full) (hNF : NormalForm1) (hHI : HInvariance3)
    (hQS : QuotientSurface3) (hDP : DimProjLe) (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hV : HypV V)
    (hF : DenseIn V F) (hI : IsIrred V) (h1 : hv V hI = 1) : InfExp V := by
  obtain ⟨A, B, hBA, F', hcl', hI', hdim', hd', he1, he2⟩ := hNF V F hV hF hI h1
  have hV' : HypV (act A '' V) :=
    ⟨hcl', hI', free_act hBA hV.closed.1 hV.free, rotund_act hBA hV.closed.1 hV.rotund, hdim'⟩
  exact infExp_of_act A B hBA V hV.closed.1
    (case_h1_gen hO2 hE2 hHI hQS hDP (act A '' V) F' hV' hd' hI' he1 he2)

/-- The case of trivial character lattice. -/
theorem case_h3 (hTrivial : TrivialLatticeCase) (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hV : HypV V) (hF : DenseIn V F)
    (hI : IsIrred V) (h3 : hv V hI = 3) : InfExp V := by
  have := hI.2
  exact hTrivial V F hI hV.closed hV.free hV.rotund hV.dim3 hF (h2_of_free hF hV.free.1)
    (MV_eq_zero_of_h3 hI.1 hV.closed.1 h3)

/-- The projection is a surface and the character lattice has rank one. -/
def RankOneCase : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ), HypV V → DenseIn V F →
    ∀ hI : IsIrred V, hv V hI = 2 → InfExp V

/-- `d = 2`: the split on `h ∈ {1, 2, 3}`. -/
theorem case_d2 (hDN : DimNotAlg3) (hO2 : DominantAvoidance 2) (hE2 : E2Full) (hNF : NormalForm1) (hHI : HInvariance3)
    (hQS : QuotientSurface3) (hDP : DimProjLe) (hRankOne : RankOneCase) (hTrivial : TrivialLatticeCase)
    (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hV : HypV V) (hF : DenseIn V F) : InfExp V := by
  have hI := hV.irred
  have := hI.2
  rcases h_cases hI.1 hV.closed.1 (hDN V F hV hF hI) with h1 | h2 | h3
  · exact case_h1 hO2 hE2 hNF hHI hQS hDP V F hV hF hI h1
  · exact hRankOne V F hV hF hI h2
  · exact case_h3 hTrivial V F hV hF hI h3

/-- Irreducible, free, rotund, dimension 3: the split on `d = dim π₁(V) ∈ {1, 2, 3}`. -/
theorem eac_dim3 (hPC : ProjPrimeCases) (hDN : DimNotAlg3) (hO2 : DominantAvoidance 2) (hO3 : DominantAvoidance 3)
    (hMM : MantovaMasser) (hE2 : E2Full) (hNF : NormalForm1) (hHI : HInvariance3) (hQS : QuotientSurface3)
    (hDP : DimProjLe) (hRankOne : RankOneCase) (hTrivial : TrivialLatticeCase)
    (V : Set (Pt 3)) (hV : HypV V) : InfExp V := by
  have hI := hV.irred
  rcases hPC _ (vI_zc_prime hI) with h0 | ⟨F, hF, hJ⟩ | h1
  · -- Dominant additive projection, with R = 1
    refine Set.Infinite.mono ?_ (hO3 V hV.closed hI (by rw [hV.dim3]; rfl) h0 1 one_ne_zero)
    rintro z ⟨hz, -⟩
    exact hz
  · -- d = 2
    exact case_d2 hDN hO2 hE2 hNF hHI hQS hDP hRankOne hTrivial V F hV ⟨hF, hJ⟩
  · -- d = 1 (d = 0 excluded by freeness): Mantova–Masser
    exact hMM V hV.closed hI hV.dim3 hV.free.1 (dimA_eq_one hI hV.free.1 h1)

end Eac3

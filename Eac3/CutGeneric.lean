/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.ReductionR
import Eac3.Dimension

/-!
# Generic points of subsets of a torus

`Generic σ W p` says that the polynomial relations of the tuple p over a copy
of the complex numbers in a larger field are exactly the relations on W.
The choice of embedding of the constants will change in the dimension cut.
-/

open MvPolynomial

noncomputable section

namespace Eac3.Cut

variable {n : ℕ} {Ω : Type} [Field Ω]

abbrev Tuple (n : ℕ) (Ω : Type) := Fin n ⊕ Fin n → Ω

def Generic (σ : ℂ →+* Ω) (W : Set (Pt n)) (p : Tuple n Ω) : Prop :=
  ∀ q : Poly n, q ∈ Iv W ↔ eval₂Hom σ p q = 0

def InTorus (p : Tuple n Ω) : Prop := ∀ i : Fin n, p (.inr i) ≠ 0

def addChar (m : Fin n → ℤ) (p : Tuple n Ω) : Ω :=
  ∑ i, (m i : Ω) * p (.inl i)

def mulChar (m : Fin n → ℤ) (p : Tuple n Ω) : Ω :=
  ∏ i, p (.inr i) ^ m i

def matrixAct (M : Matrix (Fin n) (Fin n) ℤ) (p : Tuple n Ω) : Tuple n Ω :=
  Sum.elim (fun i => addChar (M i) p) (fun i => mulChar (M i) p)

variable {σ : ℂ →+* Ω} {p : Tuple n Ω} {W : Set (Pt n)}

lemma mem_Iv {q : Poly n} : q ∈ Iv W ↔ ∀ x ∈ W, eval x q = 0 := by
  simp [Iv, aeval_eq_eval]

lemma Generic.ker (h : Generic σ W p) : Iv W = RingHom.ker (eval₂Hom σ p) := by
  ext q
  exact h q

lemma Generic.inTorus (h : Generic σ W p) (hw : W ⊆ torus n) (hne : W.Nonempty) : InTorus p := by
  rintro i hi
  obtain ⟨x,hx⟩ := hne
  have hq := (h (X (.inr i))).mpr (by simpa using hi)
  exact hw hx i (by simpa [wc] using mem_Iv.mp hq x hx)

lemma Generic.irred (h : Generic σ W p) : IsIrred W := by
  constructor
  · by_contra hne
    have h1 : (1 : Poly n) ∈ Iv W := mem_Iv.mpr fun x hx => (hne ⟨x, hx⟩).elim
    simpa using (h 1).mp h1
  · rw [h.ker]
    exact RingHom.ker_isPrime _

/-- Retain just the points of the affine locus with nonzero torus coordinates. -/
def locus (σ : ℂ →+* Ω) (p : Tuple n Ω) : Set (Pt n) :=
  torus n ∩ zeroLocus ℂ (RingHom.ker (eval₂Hom σ p))

lemma locus_closed (σ : ℂ →+* Ω) (p : Tuple n Ω) : IsClosedG (locus σ p) := by
  refine ⟨Set.inter_subset_left, fun x hx hx' => ⟨hx, mem_zeroLocus_iff.mpr ?_⟩⟩
  intro q hq
  rw [aeval_eq_eval]
  apply hx'
  exact mem_vanishingIdeal_iff.mpr fun _ hy => mem_zeroLocus_iff.mp hy.2 q hq

lemma generic_locus (σ : ℂ →+* Ω) (hp : InTorus p) : Generic σ (locus σ p) p := by
  intro q
  let I := RingHom.ker (eval₂Hom σ p)
  constructor
  · intro hq
    let g : Poly n := ∏ i : Fin n, X (.inr i)
    have hI : g * q ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := by
      apply mem_vanishingIdeal_iff.mpr
      intro x hx
      rw [map_mul]
      by_cases hxt : x ∈ torus n
      · rw [mem_vanishingIdeal_iff.mp hq x ⟨hxt, hx⟩, mul_zero]
      · have h0 : ∃ i : Fin n, x (.inr i) = 0 := by
          simpa [torus, wc] using hxt
        obtain ⟨i,hi⟩ := h0
        rw [show aeval x g = 0 by
          simp only [g, map_prod, aeval_X]
          exact Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
    have hprime : I.IsPrime := RingHom.ker_isPrime _
    rw [vanishingIdeal_zeroLocus_eq_radical, hprime.radical] at hI
    refine (hprime.mem_or_mem hI).resolve_left ?_
    change eval₂Hom σ p g ≠ 0
    simp only [g, map_prod, eval₂Hom_X']
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  · intro hq
    exact mem_vanishingIdeal_iff.mpr fun _ hx => mem_zeroLocus_iff.mp hx.2 q hq

/-- A common numerator and a denominator that is nonzero both on the torus
and at p. This lets us substitute integer powers into polynomial relations. -/
def FractionAt (σ : ℂ →+* Ω) (p : Tuple n Ω) (f : Pt n → ℂ) (u : Ω) : Prop :=
  ∃ a b : Poly n,
    (∀ x ∈ torus n, eval x b ≠ 0 ∧ eval x a = f x * eval x b) ∧
    eval₂Hom σ p b ≠ 0 ∧ eval₂Hom σ p a = u * eval₂Hom σ p b

namespace FractionAt

variable {f g : Pt n → ℂ} {u v : Ω}

lemma const (σ : ℂ →+* Ω) (p : Tuple n Ω) (c : ℂ) :
    FractionAt σ p (fun _ => c) (σ c) := by
  exact ⟨C c, 1, by simp⟩

lemma coord (σ : ℂ →+* Ω) (p : Tuple n Ω) (i : Fin n ⊕ Fin n) :
    FractionAt σ p (fun x => x i) (p i) := by
  exact ⟨X i, 1, by simp⟩

lemma add (hf : FractionAt σ p f u) (hg : FractionAt σ p g v) :
    FractionAt σ p (fun x => f x + g x) (u + v) := by
  obtain ⟨a,b,h,hn,ha⟩ := hf
  obtain ⟨c,d,h',hn',hc⟩ := hg
  refine ⟨a*d + c*b, b*d, fun x hx => ?_, ?_, ?_⟩
  · simp only [map_add, map_mul, (h x hx).2, (h' x hx).2]
    exact ⟨mul_ne_zero (h x hx).1 (h' x hx).1, by ring⟩
  · rw [map_mul]
    exact mul_ne_zero hn hn'
  · rw [map_add, map_mul, map_mul, map_mul, ha, hc]
    ring

lemma mul (hf : FractionAt σ p f u) (hg : FractionAt σ p g v) :
    FractionAt σ p (fun x => f x * g x) (u * v) := by
  obtain ⟨a,b,h,hn,ha⟩ := hf
  obtain ⟨c,d,h',hn',hc⟩ := hg
  refine ⟨a*c, b*d, fun x hx => ?_, ?_, ?_⟩
  · simp only [map_mul, (h x hx).2, (h' x hx).2]
    exact ⟨mul_ne_zero (h x hx).1 (h' x hx).1, by ring⟩
  · rw [map_mul]
    exact mul_ne_zero hn hn'
  · rw [map_mul, map_mul, ha, hc]
    ring

lemma pow (hf : FractionAt σ p f u) (j : ℕ) :
    FractionAt σ p (fun x => f x ^ j) (u ^ j) := by
  induction j with
  | zero => simpa using const σ p 1
  | succ j ih => simpa [pow_succ] using ih.mul hf

lemma zpow_coord (σ : ℂ →+* Ω) (hp : InTorus p) (i : Fin n) (m : ℤ) :
    FractionAt σ p (fun x => wc x i ^ m) (p (.inr i) ^ m) := by
  cases m with
  | ofNat j => simpa [wc] using (coord σ p (.inr i)).pow j
  | negSucc j =>
    have hi : FractionAt σ p (fun x => (wc x i)⁻¹) (p (.inr i))⁻¹ := by
      refine ⟨1, X (.inr i), fun x hx => ?_, ?_, ?_⟩
      · simp only [eval_X, map_one]
        exact ⟨hx i, (inv_mul_cancel₀ (hx i)).symm⟩
      · simpa using hp i
      · rw [map_one, eval₂Hom_X', inv_mul_cancel₀ (hp i)]
    simpa [inv_pow] using hi.pow (j+1)

lemma sum {ι : Type} (s : Finset ι) (F : ι → Pt n → ℂ) (U : ι → Ω)
    (h : ∀ i, FractionAt σ p (F i) (U i)) :
    FractionAt σ p (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, U i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const σ p 0
  | cons a s ha ih => simpa only [Finset.sum_cons] using (h a).add ih

lemma prod {ι : Type} (s : Finset ι) (F : ι → Pt n → ℂ) (U : ι → Ω)
    (h : ∀ i, FractionAt σ p (F i) (U i)) :
    FractionAt σ p (fun x => ∏ i ∈ s, F i x) (∏ i ∈ s, U i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using const σ p 1
  | cons a s ha ih => simpa only [Finset.prod_cons] using (h a).mul ih

lemma addChar (σ : ℂ →+* Ω) (p : Tuple n Ω) (m : Fin n → ℤ) :
    FractionAt σ p (fun x => dot m (zc x)) (Cut.addChar m p) := by
  unfold dot Cut.addChar
  apply sum _ (fun i x => (m i : ℂ) * zc x i)
  intro i
  simpa [zc] using (const σ p (m i : ℂ)).mul (coord σ p (.inl i))

lemma mulChar (σ : ℂ →+* Ω) (hp : InTorus p) (m : Fin n → ℤ) :
    FractionAt σ p (fun x => wpow m (wc x)) (Cut.mulChar m p) := by
  unfold wpow Cut.mulChar
  exact prod _ (fun i x => wc x i ^ m i) _ (fun i => zpow_coord σ hp i (m i))

lemma poly (q : Poly n) (F : Pt n → Pt n) (U : Tuple n Ω)
    (h : ∀ i, FractionAt σ p (fun x => F x i) (U i)) :
    FractionAt σ p (fun x => eval (F x) q) (eval₂Hom σ U q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using const σ p c
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a i ha => simpa using ha.mul (h i)

lemma zero_iff (hf : FractionAt σ p f u) (hw : W ⊆ torus n) (h : Generic σ W p) :
    (∀ x ∈ W, f x = 0) ↔ u = 0 := by
  obtain ⟨a,b,h',hn,ha⟩ := hf
  rw [← mul_eq_zero_iff_right hn, ← ha, ← h, mem_Iv]
  exact forall_congr' fun x => forall_congr' fun hx => by
    rw [(h' x (hw hx)).2, mul_eq_zero_iff_right (h' x (hw hx)).1]

lemma eq_const_iff (hf : FractionAt σ p f u) (hw : W ⊆ torus n) (h : Generic σ W p) (c : ℂ) :
    (∀ x ∈ W, f x = c) ↔ u = σ c := by
  simpa [map_neg, ← sub_eq_add_neg, sub_eq_zero] using
    (hf.add (const σ p (-c))).zero_iff hw h

end FractionAt

lemma Generic.act (h : Generic σ W p) (hw : W ⊆ torus n) (hp : InTorus p)
    (M : Matrix (Fin n) (Fin n) ℤ) :
    Generic σ (Eac3.act M '' W) (matrixAct M p) := by
  intro q
  rw [mem_Iv, Set.forall_mem_image]
  apply FractionAt.zero_iff _ hw h
  apply FractionAt.poly
  rintro (i|i)
  · exact FractionAt.addChar σ p (M i)
  · exact FractionAt.mulChar σ hp (M i)

lemma Generic.map (h : Generic σ W p) {L : Type} [Field L] (f : Ω →+* L) :
    Generic (f.comp σ) W (fun i => f (p i)) := by
  intro q
  rw [← MvPolynomial.map_eval₂Hom, map_eq_zero_iff f f.injective, h]

/-- Coordinates of the tautological point in the function field. -/
def genericTuple (W : Set (Pt n)) [(Iv W).IsPrime] : Tuple n (FF W) :=
  fun i => algebraMap (Rg W) (FF W) (Ideal.Quotient.mk _ (X i))

lemma generic_quotient (W : Set (Pt n)) [(Iv W).IsPrime] :
    Generic (algebraMap ℂ (FF W)) W (genericTuple W) := by
  let f := (algebraMap (Rg W) (FF W)).comp (Ideal.Quotient.mk (Iv W))
  have hf : eval₂Hom (algebraMap ℂ (FF W)) (genericTuple W) = f := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval₂Hom_C]
      exact IsScalarTower.algebraMap_apply ℂ (Rg W) (FF W) c
    · intro i
      rw [eval₂Hom_X']
      rfl
  intro q
  rw [hf, RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective (Rg W) (FF W)),
    Ideal.Quotient.eq_zero_iff_mem]

lemma Generic.dim (h : Generic σ W p) {K : Type} [Field K] [Algebra K Ω]
    (e : ℂ ≃+* K) (he : σ = (algebraMap K Ω).comp e.toRingHom) :
    Eac3.dim W = ((Algebra.trdeg K (Algebra.adjoin K (Set.range p))).toNat : WithBot ℕ∞) := by
  let A := Algebra.adjoin K (Set.range p)
  let f := eval₂Hom σ p
  have hr : f.range = A.toSubring := by
    ext y
    change (∃ q, f q = y) ↔ y ∈ Algebra.adjoin K (Set.range p)
    rw [Algebra.adjoin_range_eq_range_aeval]
    change (∃ q, f q = y) ↔ (∃ q : MvPolynomial _ K, aeval p q = y)
    have heval (q : Poly n) : aeval p (MvPolynomial.map e.toRingHom q) = f q := by
      rw [aeval_def, eval₂_map]
      simp only [f, he]
      rfl
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨_, heval q⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨r,rfl⟩ := MvPolynomial.map_surjective e.toRingHom e.surjective q
      exact ⟨r, (heval r).symm⟩
  let : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range p)
  unfold Eac3.dim
  rw [h.ker]
  exact (RingHom.quotientKerEquivRange f).ringKrullDim.trans <|
    (RingEquiv.subringCongr hr).ringKrullDim.trans (dim_eq_trdeg K A)

lemma Generic.dim_base [Algebra ℂ Ω] (h : Generic (algebraMap ℂ Ω) W p) :
    Eac3.dim W = ((Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range p))).toNat : WithBot ℕ∞) :=
  h.dim (RingEquiv.refl _) rfl

end Eac3.Cut

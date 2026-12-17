/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetFactor

/-!
# Uniform upper and lower bounds on a hypersurface

An elimination identity expresses a nonzero polynomial in the last
coordinates as a multiple of any given nonzero function on the surface.
The leading form of that polynomial controls the reciprocal along the
entire sheet. The bounds work for complex radii as well as real radii.
-/

open MvPolynomial Filter Topology

namespace Eac3.Sheet

variable {n : ℕ} {F G q : MvPolynomial (Fin (n + 1)) ℂ}

lemma elim_resultant {A : Type} [CommRing A] [IsDomain A] [IsGCDMonoid A]
    (P Q : Polynomial A) (hp : Irreducible P) (hn : P.natDegree ≠ 0) (hg : ¬P ∣ Q) :
    P.resultant Q ≠ 0 := by
  let K := FractionRing A
  let f := algebraMap A K
  have hpr := hp.isPrimitive hn
  have hpf : Irreducible (P.map f) := hpr.irreducible_iff_irreducible_map_fraction_map.mp hp
  have hc : IsCoprime (P.map f) (Q.map f) := hpf.coprime_iff_not_dvd.mpr fun h =>
    hg (hpr.dvd_of_fraction_map_dvd_fraction_map h)
  have hi : Function.Injective f := IsFractionRing.injective _ _
  have hres := Polynomial.resultant_ne_zero _ _ hc
  rw [Polynomial.natDegree_map_eq_of_injective hi, Polynomial.natDegree_map_eq_of_injective hi,
    Polynomial.resultant_map_map] at hres
  exact fun h => hres (by rw [h,map_zero])

lemma elim_identity (hf : Irreducible F) (hd : 0 < degreeOf 0 F) (hg : ¬F ∣ G) :
    ∃ (D : MvPolynomial (Fin n) ℂ) (A : MvPolynomial (Fin (n+1)) ℂ), D ≠ 0 ∧
      ∀ w b, eval (Fin.cons w b) F = 0 →
        eval b D = eval (Fin.cons w b) G * eval (Fin.cons w b) A := by
  let e := MvPolynomial.finSuccEquiv ℂ n
  have hp : Irreducible (e F) := (MulEquiv.irreducible_iff e).mpr hf
  have hn : (e F).natDegree ≠ 0 := by
    rw [show e = _ from rfl,natDegree_finSuccEquiv]
    exact hd.ne'
  have hres := elim_resultant (e F) (e G) hp hn (mt (map_dvd_iff e).mp hg)
  obtain ⟨p,r,_,_,he⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant (e F) (e G) le_rfl le_rfl (Or.inl hn)
  refine ⟨(e F).resultant (e G),e.symm r,hres,?_⟩
  intro w b h
  have hh := congrArg (fun R : Polynomial (MvPolynomial (Fin n) ℂ) => (R.map (eval b)).eval w) he
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,
    show e = _ from rfl,eval_first,h,zero_mul,zero_add,eval_first] at hh
  rw [← eval_first (e.symm r),show MvPolynomial.finSuccEquiv ℂ n = e from rfl,e.apply_symm_apply]
  exact hh.symm

lemma scaled_upper (p : MvPolynomial (Fin n) ℂ) (b : Fin n → ℂ) :
    ∀ᶠ x : ℂ × (Fin n → ℂ) in 𝓝 (0,b), x.1 ≠ 0 →
      ‖eval (x.1⁻¹ • x.2) p‖ ≤ ‖x.1⁻¹‖ ^ (p.totalDegree + 1) := by
  have h := (continuous_fst.mul (continuous_scaled p)).norm.tendsto (0,b)
  have he : ∀ᶠ x : ℂ × (Fin n → ℂ) in 𝓝 (0,b), ‖x.1 * scaled p x.1 x.2‖ < 1 :=
    h.eventually_lt_const (by simp)
  filter_upwards [he] with x hx ht
  rw [scaled_eq p ht, norm_mul, norm_mul, norm_pow, ← mul_assoc, ← pow_succ'] at hx
  rw [norm_inv, inv_pow, ← one_div (‖x.1‖ ^ (p.totalDegree + 1)), le_div_iff₀ (by positivity),mul_comm]
  exact hx.le

lemma scaled_lower {p : MvPolynomial (Fin n) ℂ} {b : Fin n → ℂ}
    (hb : eval b (topForm p) ≠ 0) :
    ∀ᶠ x : ℂ × (Fin n → ℂ) in 𝓝 (0,b), x.1 ≠ 0 →
      1 ≤ ‖eval (x.1⁻¹ • x.2) p‖ * ‖x.1⁻¹‖ := by
  have he : ∀ᶠ x : ℂ × (Fin n → ℂ) in 𝓝 (0,b), ‖x.1‖ < ‖scaled p x.1 x.2‖ :=
    (isOpen_lt continuous_fst.norm (continuous_scaled p).norm).eventually_mem
      (by simpa [scaled_zero] using norm_pos_iff.mpr hb)
  have he' : ∀ᶠ x : ℂ × (Fin n → ℂ) in 𝓝 (0,b), ‖x.1‖ < 1 :=
    (isOpen_lt continuous_fst.norm (continuous_const (y := (1 : ℝ)))).eventually_mem (by simp)
  filter_upwards [he,he'] with x hx hx' ht
  rw [scaled_eq p ht,norm_mul,norm_pow] at hx
  rw [norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr ht),one_mul]
  exact hx.le.trans (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hx'.le))

lemma smul_cons (a w : ℂ) (b : Fin n → ℂ) :
    a • Fin.cons w b = (Fin.cons (a * w) (a • b) : Fin (n + 1) → ℂ) := by
  funext i
  cases i using Fin.cases <;> rfl

lemma first_bound (hf : Irreducible F) (hd : 0 < degreeOf 0 F)
    (hdeg : 0 < degreeOf 0 q) (hg : ¬F ∣ G) :
    ∃ (B : MvPolynomial (Fin (n + 1)) ℂ) (N : ℕ), ¬ q ∣ B ∧ B.IsHomogeneous B.totalDegree ∧
      ∀ w b, eval (Fin.cons w b) B ≠ 0 →
        ∀ᶠ z : ℂ × ((Fin n → ℂ) × ℂ) in 𝓝 (0,b,w), z.1 ≠ 0 →
          let y := z.1⁻¹ • (Fin.cons z.2.2 z.2.1 : Fin (n+1) → ℂ)
          eval y F = 0 → (‖z.1⁻¹‖^N)⁻¹ ≤ ‖eval y G‖ ∧ ‖eval y G‖ ≤ ‖z.1⁻¹‖^N := by
  obtain ⟨D,A,hD,he⟩ := elim_identity hf hd hg
  have hb := not_dvd_tail hdeg (topForm_ne_zero hD)
  refine ⟨rename Fin.succ (topForm D), max (A.totalDegree+1+1) (G.totalDegree+1), hb,
    self_homogeneous (homogeneousComponent_isHomogeneous _ D).rename_isHomogeneous
      (fun h => hb (by rw [h]; exact dvd_zero _)),?_⟩
  intro w b h
  rw [tail_eval] at h
  let p : ℂ × ((Fin n → ℂ) × ℂ) := (0,b,w)
  let u := fun z : ℂ × ((Fin n → ℂ) × ℂ) =>
    (z.1,(Fin.cons z.2.2 z.2.1 : Fin (n+1) → ℂ))
  have hu : Continuous u := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_snd.snd
    | succ i =>
      simp only [Fin.cons_succ]
      exact (continuous_apply i).comp continuous_snd.fst
  have ht : ∀ᶠ z in 𝓝 p, ‖z.1‖ < 1 :=
    (isOpen_lt continuous_fst.norm (continuous_const (y := (1 : ℝ)))).eventually_mem (by simp [p])
  have hv := (continuous_fst.prodMk continuous_snd.fst).tendsto p
  filter_upwards [(hu.tendsto p).eventually (scaled_upper G _),
    (hu.tendsto p).eventually (scaled_upper A _),hv.eventually (scaled_lower h),ht]
    with z hG hA hD' ht' hz
  intro y hy
  have h1 : 1 ≤ ‖z.1⁻¹‖ := by
    rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr hz)]
    exact ht'.le
  refine ⟨?_,(hG hz).trans (pow_le_pow_right₀ h1 (le_max_right _ _))⟩
  have hden : eval (z.1⁻¹ • z.2.1) D = eval y G * eval y A := by
    unfold y at hy ⊢
    rw [smul_cons] at hy ⊢
    exact he _ _ hy
  have hlo := hD' hz
  rw [hden,norm_mul,mul_assoc] at hlo
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  apply hlo.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply le_trans _ (pow_le_pow_right₀ h1 (le_max_left (A.totalDegree+1+1) _))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (hA hz) (norm_nonneg _)

lemma combine_bounds (hf : Irreducible F) (hd : 0 < degreeOf 0 F) (hq : Irreducible q)
    (hdeg : 0 < degreeOf 0 q) (H : Finset (MvPolynomial (Fin (n+1)) ℂ))
    (hh : ∀ G ∈ H, ¬F ∣ G) :
    ∃ (B : MvPolynomial (Fin (n + 1)) ℂ) (N : ℕ), ¬ q ∣ B ∧ B.IsHomogeneous B.totalDegree ∧
      ∀ w b, eval (Fin.cons w b) B ≠ 0 →
        ∀ᶠ z : ℂ × ((Fin n → ℂ) × ℂ) in 𝓝 (0,b,w), z.1 ≠ 0 →
          let y := z.1⁻¹ • (Fin.cons z.2.2 z.2.1 : Fin (n+1) → ℂ)
          eval y F = 0 → ∀ G ∈ H,
            (‖z.1⁻¹‖^N)⁻¹ ≤ ‖eval y G‖ ∧ ‖eval y G‖ ≤ ‖z.1⁻¹‖^N := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨1,0,fun h => hq.not_isUnit (isUnit_of_dvd_one h),by simpa using (isHomogeneous_one (σ := Fin (n+1)) (R := ℂ)),
      fun _ _ _ => .of_forall fun _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert G H hG ih =>
    obtain ⟨B,N,hb,hbh,hu⟩ := ih fun p hp => hh p (Finset.mem_insert_of_mem hp)
    obtain ⟨C,M,hc,hch,hv⟩ := first_bound hf hd hdeg (hh G (Finset.mem_insert_self _ _))
    have hn := bad_product hq hb hc
    refine ⟨B*C,max M N,hn,self_homogeneous (hbh.mul hch)
      (fun h => hn (by rw [h]; exact dvd_zero _)),?_⟩
    intro w b h
    rw [map_mul,mul_ne_zero_iff] at h
    have ht : ∀ᶠ z : ℂ × ((Fin n → ℂ) × ℂ) in 𝓝 (0,b,w), ‖z.1‖ < 1 :=
      (isOpen_lt continuous_fst.norm (continuous_const (y := (1 : ℝ)))).eventually_mem (by simp)
    filter_upwards [hu w b h.1,hv w b h.2,ht] with z hz hz' ht' ht0
    intro y hy p hp
    have h1 : 1 ≤ ‖z.1⁻¹‖ := by
      rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr ht0)]
      exact ht'.le
    have up (k : ℕ) (hk : k ≤ max M N)
        (h : (‖z.1⁻¹‖^k)⁻¹ ≤ ‖eval y p‖ ∧ ‖eval y p‖ ≤ ‖z.1⁻¹‖^k) :
        (‖z.1⁻¹‖^(max M N))⁻¹ ≤ ‖eval y p‖ ∧ ‖eval y p‖ ≤ ‖z.1⁻¹‖^(max M N) := by
      have hle := pow_le_pow_right₀ h1 hk
      exact ⟨((inv_le_inv₀ (by positivity) (by positivity)).mpr hle).trans h.1,h.2.trans hle⟩
    rcases Finset.mem_insert.mp hp with rfl|hp
    · exact up M (le_max_left _ _) (hz' ht0 hy)
    · exact up N (le_max_right _ _) (hz ht0 hy _ hp)

end Eac3.Sheet

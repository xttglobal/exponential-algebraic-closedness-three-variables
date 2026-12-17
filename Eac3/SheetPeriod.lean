/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SheetLift

/-!
# Killing the monodromy of a simple algebraic root

Translation of the logarithmic variable by 2πi preserves the polynomial.
At one point two translates of a root therefore have the same value.
Local uniqueness and analytic continuation give a global period.
-/

open Set Filter Topology MvPolynomial

noncomputable section

namespace Eac3.Sheet

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def shift (j : ℤ) (p : ℂ × E) := (p.1 + j * (2 * Real.pi * Complex.I), p.2)

omit [NormedSpace ℂ E] [NormedAddCommGroup E] in
lemma shift_add (i j : ℤ) (p : ℂ × E) : shift i (shift j p) = shift (i + j) p := by
  simp only [shift, Int.cast_add]
  congr 1
  ring

lemma analytic_shift (j : ℤ) (p : ℂ × E) : AnalyticAt ℂ (shift j) p :=
  (analyticAt_fst.add analyticAt_const).prod analyticAt_snd

variable {n : ℕ} {U : Set (Fin n → ℂ)} {W : Set (ℂ × E)} {P : Branches.Family n}
variable {φ : ℂ × E → Fin n → ℂ} {f : ℂ × E → ℂ}

/-- The root has a finite period on the logarithmic cover, uniformly in
all the other parameters. -/
lemma finite_period (hP : Simple P U) (ho : IsOpen W) (hc : IsPreconnected W) (hne : W.Nonempty)
    (hw : ∀ j : ℤ, MapsTo (shift j) W W)
    (hm : MapsTo φ W U) (hφ : AnalyticOnNhd ℂ φ W) (hper : ∀ j : ℤ, ∀ p, φ (shift j p) = φ p)
    (hf : AnalyticOnNhd ℂ f W) (hr : ∀ p ∈ W, (P.map (eval (φ p))).eval (f p) = 0) :
    ∃ e : ℕ, 0 < e ∧ ∀ j : ℤ, ∀ p ∈ W, f (shift (j * e) p) = f p := by
  obtain ⟨x,hx⟩ := hne
  let a := fun i : ℕ => f (shift i x)
  have ha : ¬Function.Injective a := by
    intro h
    apply (Set.infinite_range_of_injective h)
    apply (Polynomial.finite_setOfPred_isRoot (hP _ (hm hx)).2.1).subset
    rintro _ ⟨i,rfl⟩
    have he := hr _ (hw i hx)
    rw [hper] at he
    exact he
  obtain ⟨i,k,hik,hne⟩ := Function.not_injective_iff.mp ha
  obtain ⟨i,k,he,hlt⟩ : ∃ i k, a i = a k ∧ i < k := by
    rcases hne.lt_or_gt with h|h
    · exact ⟨i,k,hik,h⟩
    · exact ⟨k,i,hik.symm,h⟩
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  let y := shift i x
  have hy : y ∈ W := hw i hx
  have hxy : f (shift e y) = f y := by
    unfold y
    rw [shift_add, add_comm, ← Nat.cast_add]
    exact he.symm
  have hfe : AnalyticOnNhd ℂ (f ∘ shift e) W :=
    hf.comp (fun p _ => analytic_shift _ p) (hw e)
  have one : ∀ p ∈ W, f (shift e p) = f p := by
    suffices EqOn (f ∘ shift e) f W from fun _ hp => this hp
    apply hfe.eqOn_of_preconnected_of_eventuallyEq hf hc hy
    apply locally_unique hP (hm hy) (hφ _ hy).continuousAt (hfe _ hy).continuousAt
      (hf _ hy).continuousAt _ _ hxy
    · filter_upwards [ho.mem_nhds hy] with p hp
      have h := hr _ (hw e hp)
      rwa [hper] at h
    · exact Filter.eventually_of_mem (ho.mem_nhds hy) hr
  refine ⟨e,by omega,fun j p hp => ?_⟩
  induction j using Int.induction_on with
  | zero => simp [shift]
  | succ j ih =>
    rw [add_mul,one_mul,add_comm,← shift_add,one _ (hw _ hp),ih]
  | pred j ih =>
    rw [← one _ (hw _ hp), shift_add, show (e : ℤ) + (-↑j - 1) * e = -↑j * e by ring, ih]

/-- On taking the e-th root of the disk coordinate the chosen branch
is analytic on the whole punctured cylinder, including the logarithm cut. -/
lemma descend_period {e : ℕ} (ho : IsOpen W) (hf : AnalyticOnNhd ℂ f W)
    (hper : ∀ j : ℤ, ∀ p ∈ W, f (shift (j * e) p) = f p)
    {p : ℂ × E} (hp : p.1 ≠ 0) (hw : ((e : ℂ) * Complex.log p.1,p.2) ∈ W) :
    AnalyticAt ℂ (fun z : ℂ × E => f ((e : ℂ) * Complex.log z.1,z.2)) p := by
  let L := fun z : ℂ × E => Complex.log (z.1 / p.1) + Complex.log p.1
  let B := fun z : ℂ × E => ((e : ℂ) * L z,z.2)
  have ha : AnalyticAt ℂ L p :=
    (analyticAt_fst.div_const.clog (by rw [div_self hp]; exact Complex.one_mem_slitPlane)).add
      analyticAt_const
  have hb : AnalyticAt ℂ B p := (analyticAt_const.mul ha).prod analyticAt_snd
  have hx : B p ∈ W := by simpa [B,L,div_self hp] using hw
  apply ((hf _ hx).comp hb).congr
  filter_upwards [hb.continuousAt (ho.mem_nhds hx),continuousAt_fst.eventually_ne hp] with z hz hz'
  have he : Complex.exp (Complex.log z.1) = Complex.exp (L z) := by
    rw [Complex.exp_log hz', show L z = _ from rfl, Complex.exp_add,
      Complex.exp_log (div_ne_zero hz' hp), Complex.exp_log hp, div_mul_cancel₀ _ hp]
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have eq : ((e : ℂ) * Complex.log z.1,z.2) = shift (j * e) (B z) := by
    rw [hj]
    simp only [shift, B, Int.cast_mul, Int.cast_natCast]
    congr 1
    ring
  rw [eq, hper j _ hz]
  rfl

end Eac3.Sheet

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertAnalytic

/-!
# Analytic continuation through every point of a good fibre

Take the product of the two lists of coordinate branches. To pass through
a specified point, first lift one linear combination of the two coordinates
which distinguishes that point from all the other candidates. A finite
list of combinations suffices uniformly over the base. The identity
theorem then selects a compatible pair on the whole parameter domain.
-/

open MvPolynomial Set
noncomputable section
namespace Eac3.Inert

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

variable {B : Set BasePoint}

lemma xt_candidates (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) :
    ∃ (m n : ℕ) (D : XTPoly), D ≠ 0 ∧
      ∀ (U : Set ℂ), IsOpen U → Convex ℝ U → U.Nonempty →
      ∀ g : ℂ → Fin 2 → ℂ, AnalyticOnNhd ℂ g U → (∀ u ∈ U, eval (g u) D ≠ 0) →
      ∃ x : Fin m × Fin n → ℂ → BasePoint, (∀ i, AnalyticOnNhd ℂ (x i) U) ∧
        (∀ i u, xt (x i u) = g u) ∧
        ∀ u ∈ U, {b ∈ zeroLocus ℂ (vanishingIdeal ℂ B) | xt b = g u}.Nonempty ∧
          ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), xt b = g u → ∃ i, x i u = b := by
  obtain ⟨m,D,hD,hm,hy⟩ := xt_analytic_values hp hd he (X (.inl 1))
  obtain ⟨n,E,hE,_,hz⟩ := xt_analytic_values hp hd he (X (.inl 2))
  refine ⟨m,n,D*E,mul_ne_zero hD hE,fun U ho hc hne g hg h => ?_⟩
  simp only [map_mul,mul_ne_zero_iff] at h
  obtain ⟨y,hy,hy'⟩ := hy U ho hc hne g hg (fun u hu => (h u hu).1)
  obtain ⟨z,hz,hz'⟩ := hz U ho hc hne g hg (fun u hu => (h u hu).2)
  let x := fun i : Fin m × Fin n => fun u => xtAssemble (g u) (y i.1 u) (z i.2 u)
  refine ⟨x,fun i => analytic_assemble hg (hy i.1) (hz i.2),fun _ _ => xt_assemble _ _ _,
    fun u hu => ⟨?_,?_⟩⟩
  · let i : Fin m := ⟨0,hm⟩
    obtain ⟨b,hb,hb',_⟩ := (hy' u hu _).mpr ⟨i,rfl⟩
    exact ⟨b,hb,hb'⟩
  intro b hb hb'
  obtain ⟨i,hi⟩ := (hy' u hu _).mp ⟨b,hb,hb',eval_X _⟩
  obtain ⟨j,hj⟩ := (hz' u hu _).mp ⟨b,hb,hb',eval_X _⟩
  refine ⟨(i,j),?_⟩
  change xtAssemble (g u) (y i u) (z j u) = b
  rw [hi,hj,← hb',assemble_xt]

theorem xt_sheets (hp : (vanishingIdeal ℂ B).IsPrime)
    (hd : ringKrullDim (Test ⧸ vanishingIdeal ℂ B) = 2)
    (he : vanishingIdeal ℂ (xt '' B) = ⊥) :
    ∃ D : XTPoly, D ≠ 0 ∧
      (∀ p, eval p D ≠ 0 →
        {b ∈ zeroLocus ℂ (vanishingIdeal ℂ B) | xt b = p}.Finite ∧
        {b ∈ zeroLocus ℂ (vanishingIdeal ℂ B) | xt b = p}.Nonempty) ∧
      ∀ (U : Set ℂ), IsOpen U → Convex ℝ U →
      ∀ g : ℂ → Fin 2 → ℂ, AnalyticOnNhd ℂ g U → (∀ u ∈ U, eval (g u) D ≠ 0) →
      ∀ u ∈ U, ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ B), xt b = g u →
        ∃ f : ℂ → BasePoint, AnalyticOnNhd ℂ f U ∧ f u = b ∧
          ∀ z ∈ U, f z ∈ zeroLocus ℂ (vanishingIdeal ℂ B) ∧ xt (f z) = g z := by
  classical
  obtain ⟨m,n,D,hD,hcands⟩ := xt_candidates hp hd he
  let I := Fin m × Fin n
  let J := Fin (Fintype.card I + 1)
  choose d E hE _ hcode using fun k : J => xt_analytic_values hp hd he (xtCode k)
  have hprod : (∏ k, E k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hE k
  refine ⟨D * ∏ k, E k,mul_ne_zero hD hprod,?_,?_⟩
  · intro p h
    rw [map_mul,mul_ne_zero_iff] at h
    obtain ⟨x,_,_,hx⟩ := hcands univ isOpen_univ (convex_univ) univ_nonempty (fun _ => p)
      analyticOnNhd_const (fun _ _ => h.1)
    obtain ⟨hne,hcov⟩ := hx 0 (mem_univ _)
    refine ⟨(Set.finite_range (fun i => x i 0)).subset ?_,hne⟩
    exact fun b hb => hcov b hb.1 hb.2
  intro U ho hc g hg h u hu b hb hb'
  have hne : U.Nonempty := ⟨u,hu⟩
  simp only [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at h
  obtain ⟨x,hx,hx',hx''⟩ := hcands U ho hc hne g hg fun t ht => (h t ht).1
  obtain ⟨k,hk⟩ := choose_code (fun i => x i u) (fun i => hx' i u) b hb'
  obtain ⟨r,hr,hr'⟩ := hcode k U ho hc hne g hg fun t ht => (h t ht).2 k (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := (hr' u hu (eval b (xtCode k))).mp ⟨b,hb,hb',rfl⟩
  have hcov (t) (ht : t ∈ U) :
      ∃ i, x i t ∈ zeroLocus ℂ (vanishingIdeal ℂ B) ∧ eval (x i t) (xtCode k) = r j t := by
    obtain ⟨b',h1,h2,h3⟩ := (hr' t ht _).mpr ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := (hx'' t ht).2 b' h1 h2
    exact ⟨i,hi.symm ▸ h1,by rw [hi]; exact h3⟩
  obtain ⟨i,hi,hi'⟩ := select_xt ho hc hu hx _ (hr j) hcov
  exact ⟨x i,hx i,hk i (hi'.trans hj),fun z hz => ⟨hi z hz,hx' i z⟩⟩

end Eac3.Inert

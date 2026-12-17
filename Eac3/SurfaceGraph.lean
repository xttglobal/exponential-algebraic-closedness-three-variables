/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.AnalyticFamily
import Eac3.SurfaceSeparate

/-!
# Selecting a graph over a parametrized surface

On a connected open set, among finitely many analytic candidates one
must satisfy all equations throughout if at every point one of them does.
The first torus coordinate is specified as part of the parameter.
-/

open MvPolynomial Set

namespace Eac3.Surface

variable {V : Set (Pt 3)} {n : ℕ} {U : Set (Fin n → ℂ)}

lemma select_graph {n m : ℕ} {ι : Type} [Finite ι] {W : Set (Pt m)}
    {T : Set (Fin n → ℂ)} (hc : IsClosedG W) (ho : IsOpen T) (hcv : Convex ℝ T)
    (hne : T.Nonempty) (x : ι → (Fin n → ℂ) → Pt m)
    (hx : ∀ i j, AnalyticOnNhd ℂ (fun z => x i z j) T)
    (ht : ∀ i, ∀ z ∈ T, x i z ∈ torus m) (hcov : ∀ z ∈ T, ∃ i, x i z ∈ W) :
    ∃ i, ∀ z ∈ T, x i z ∈ W := by
  classical
  let := Fintype.ofFinite ι
  by_contra! h
  have bad (i) : ∃ p ∈ Iv W, ∃ z ∈ T, eval (x i z) p ≠ 0 := by
    obtain ⟨z,hz,hbad⟩ := h i
    by_contra! hh
    exact hbad (hc.2 (x i z) (ht i z hz) (fun q hq => hh q hq z hz))
  choose p hp he using bad
  let f := fun i z => eval (x i z) (p i)
  have hf (i) : AnalyticOnNhd ℂ (f i) T := Family.analytic_eval (hx i) (p i)
  have hcover (z) (hz : z ∈ T) : ∃ i ∈ Finset.univ, f i z = 0 := by
    obtain ⟨i,hi⟩ := hcov z hz
    exact ⟨i,Finset.mem_univ _,eval_mem_of_mem_Iv (hp i) hi⟩
  obtain ⟨i,-,hfi⟩ := analytic_finite_cover ho hcv.isPreconnected hne f hf Finset.univ hcover
  obtain ⟨z,hz,hn⟩ := he i
  exact hn (hfi z hz)

def complete (b : SurfaceIndex → ℂ) (w : Fin 2 → ℂ) : Pt 3 :=
  mk (fun i => b (.inl i)) (Fin.cons (b (.inr ())) w)

lemma complete_proj (x : Pt 3) : complete (surfaceProj x) (fun j => wc x j.succ) = x := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => simp [complete,mk,wc]

lemma proj_complete (b : SurfaceIndex → ℂ) (w : Fin 2 → ℂ) :
    surfaceProj (complete b w) = b := by
  funext i
  cases i with
  | inl i => rfl
  | inr j => cases j; rfl

lemma graph_log (hc : IsClosedG V) (ho : IsOpen U) (hcv : Convex ℝ U) (hne : U.Nonempty)
    (b : (Fin n → ℂ) → SurfaceIndex → ℂ) (hb : ∀ i, AnalyticOnNhd ℂ (fun z => b z i) U)
    (himage : ∀ z ∈ U, ∃ x ∈ V, surfaceProj x = b z)
    (P : Fin 2 → Polynomial (MvPolynomial SurfaceIndex ℂ)) (d : Fin 2 → ℕ)
    (hrel : ∀ x ∈ V, ∀ i : Fin 2, ((P i).map (eval (surfaceProj x))).IsRoot (wc x i.succ))
    (hreg : ∀ z ∈ U, ∀ i, let q := (P i).map (eval (b z));
      q.natDegree = d i ∧ q ≠ 0 ∧ q.Separable ∧ q.coeff 0 ≠ 0) :
    ∃ G : (Fin n → ℂ) → Fin 2 → ℂ, (∀ z ∈ U, DifferentiableAt ℂ G z) ∧
      ∀ z ∈ U, complete (b z) (cexp (G z)) ∈ V := by
  have hsc : IsSimplyConnected U := by
    have := hcv.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace U)
  choose r hr he using fun i => Family.roots (d := d i) (p := fun z => (P i).map (eval (b z)))
    ho hsc hne (fun _ hz => Family.analytic_value hb (P i) hz)
    (fun z hz => (hreg z hz i).1) (fun z hz => (hreg z hz i).2.2.1)
  have hnz : ∀ z ∈ U, ∀ i j, r i j z ≠ 0 := by
    intro z hz i j h
    apply (hreg z hz i).2.2.2
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact (he i z hz 0).mpr ⟨j,h⟩
  let x := fun (c : ∀ i, Fin (d i)) z => complete (b z) (fun i => r i (c i) z)
  have hcov (z) (hz : z ∈ U) : ∃ c, x c z ∈ V := by
    obtain ⟨a,ha,hproj⟩ := himage z hz
    have hroot := hrel a ha
    rw [hproj] at hroot
    choose c hc' using fun i => (he i z hz (wc a i.succ)).mp (hroot i)
    refine ⟨c,?_⟩
    unfold x
    rwa [← hproj, show (fun i => r i (c i) z) = (fun i : Fin 2 => wc a i.succ) from funext hc',
      complete_proj]
  have hx : ∀ c j, AnalyticOnNhd ℂ (fun z => x c z j) U := by
    rintro c (j | j)
    · exact hb (.inl j)
    cases j using Fin.cases with
    | zero => exact hb (.inr ())
    | succ i => simpa only [x,complete,mk,Sum.elim_inr,Fin.cons_succ] using hr i (c i)
  have ht : ∀ c, ∀ z ∈ U, x c z ∈ torus 3 := by
    intro c z hz i
    cases i using Fin.cases with
    | zero =>
      obtain ⟨a,ha,hproj⟩ := himage z hz
      change b z (.inr ()) ≠ 0
      rw [← hproj]
      exact hc.1 ha 0
    | succ i =>
      simp only [x,complete,mk,wc,Sum.elim_inr,Fin.cons_succ]
      exact hnz z hz i _
  obtain ⟨c,hc'⟩ := select_graph hc ho hcv hne x hx ht hcov
  choose g hg hexp using fun i => analytic_log_on_convex ho hcv hne (hr i (c i))
    (fun z hz => hnz z hz i (c i))
  refine ⟨fun z i => g i z, fun z hz => differentiableAt_pi.mpr fun i =>
    (hg i z hz).differentiableAt, ?_⟩
  intro z hz
  have heq : cexp (fun i => g i z) = fun i => r i (c i) z := funext fun i => hexp i z hz
  rw [heq]
  exact hc' z hz

end Eac3.Surface

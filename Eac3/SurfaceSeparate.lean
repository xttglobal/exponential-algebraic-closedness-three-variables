/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.SurfaceTranscendence

/-!
# Polynomial control of the remaining torus coordinates

The projection onto the additive surface and one character contains a
nonempty open subset. Each other coordinate satisfies a polynomial whose
coefficients are polynomials on this projection. The degree is fixed and
the roots are simple and nonzero outside a further proper closed subset.
-/

open MvPolynomial

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

namespace Eac3.Surface

variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}

lemma proj_surj (hc : IsClosedG V) (hi : IsIrred V) :
    ∃ D ∉ vanishingIdeal ℂ (surfaceProj '' V),
      ∀ y ∈ zeroLocus ℂ (vanishingIdeal ℂ (surfaceProj '' V)), eval y D ≠ 0 →
        ∃ x ∈ V, surfaceProj x = y := by
  let d : Poly 3 := ∏ i : Fin 3, X (.inr i)
  have ht (x : Pt 3) : eval x d ≠ 0 ↔ x ∈ torus 3 := by
    simp [d, Finset.prod_ne_zero_iff, torus, wc]
  have hd : d ∉ Iv V := by
    obtain ⟨x,hx⟩ := hi.1
    exact fun h => (ht x).mpr (hc.1 hx) (eval_mem_of_mem_Iv h hx)
  let p : SurfaceIndex → Poly 3 := fun i => X (idx i)
  have ho := dense_open_image hi.2 p d hd
  have he : (fun x : Pt 3 => fun i => eval x (p i)) = surfaceProj := by
    funext x i
    simp only [p,eval_X]
    cases i <;> rfl
  dsimp only at ho
  rw [he] at ho
  obtain ⟨D,hD,ho⟩ := ho
  refine ⟨D,hD,fun y hy hn => ?_⟩
  obtain ⟨x,hx,hx',he'⟩ := ho y hy hn
  refine ⟨x,hc.2 x ((ht x).mp hx') ?_, (congrFun he x).symm.trans he'⟩
  intro q hq
  simpa only [aeval_eq_eval] using (mem_zeroLocus_iff.mp hx) q hq

lemma specialize [(Iv V).IsPrime] (i : Fin 3) (p : Polynomial (MvPolynomial SurfaceIndex ℂ))
    (h : p.eval₂ (aeval (R := ℂ) (tuple V)).toRingHom (wF V i) = 0) :
    ∀ x ∈ V, (p.map (eval (surfaceProj x))).IsRoot (wc x i) := by
  let u : MvPolynomial SurfaceIndex ℂ →+* Poly 3 := (rename idx).toRingHom
  let q := p.eval₂ u (X (.inr i))
  have hq : q ∈ Iv V := by
    apply (generic_eval V q).mpr
    let g := (aeval (R := ℂ) (Cut.genericTuple V)).toRingHom
    have hg : g.comp u = (aeval (R := ℂ) (tuple V)).toRingHom :=
      RingHom.ext fun r => aeval_rename idx (Cut.genericTuple V) r
    change g (p.eval₂ u _) = 0
    rw [Polynomial.hom_eval₂, hg]
    have he : g (X (.inr i)) = wF V i := aeval_X _ _
    rwa [he]
  intro x hx
  have h' := Cut.mem_Iv.mp hq x hx
  have hx' : x ∘ idx = surfaceProj x := by funext j; cases j <;> rfl
  have hg : (eval x).comp u = eval (surfaceProj x) := by
    rw [← hx']
    exact RingHom.ext fun r => eval_rename idx x r
  unfold q at h'
  rw [Polynomial.hom_eval₂, hg, eval_X] at h'
  rw [Polynomial.IsRoot.def, Polynomial.eval_map]
  exact h'

lemma sep_coord (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3)
    (hF : DenseIn V F) (hm : Pi.single 0 1 ∉ Mv V hi) (i : Fin 3) :
    ∃ (P : Polynomial (MvPolynomial SurfaceIndex ℂ)) (D : MvPolynomial SurfaceIndex ℂ) (k : ℕ),
      D ∉ vanishingIdeal ℂ (surfaceProj '' V) ∧
      (∀ x ∈ V, (P.map (eval (surfaceProj x))).IsRoot (wc x i)) ∧
      ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ (surfaceProj '' V)), eval b D ≠ 0 →
        let q := P.map (eval b)
        q.natDegree = k ∧ q ≠ 0 ∧ q.Separable ∧ q.coeff 0 ≠ 0 := by
  have := hi.2
  let g := aeval (R := ℂ) (tuple V)
  let A := g.range
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap ℂ A).injective
  let f : MvPolynomial SurfaceIndex ℂ →+* A := g.rangeRestrict.toRingHom
  have hf : Function.Surjective f := g.rangeRestrict_surjective
  have hg : Function.Injective A.val.toRingHom := fun _ _ h => Subtype.ext h
  obtain ⟨p,d,hd',-,hrel,hreg⟩ := Separate.relation_of_trdeg (n := 3) A.val hg
    (by simpa using trdeg_tuple hi hd hF hm) (Separate.trdeg_FF (V := V) (by simpa using hd))
    (wF_ne_zero V hi.1 hc.1 i)
  obtain ⟨P,hP⟩ := Polynomial.map_surjective f hf p
  obtain ⟨D,hD⟩ := hf d
  refine ⟨P,D,p.natDegree,?_,specialize i P ?_,?_⟩
  · rw [proj_rel]
    intro h
    exact hd' (hD ▸ (show f D = 0 from Subtype.ext h))
  · rw [← hP, Polynomial.eval₂_map] at hrel
    exact hrel
  intro b hb hDb
  have hk : RingHom.ker f ≤ RingHom.ker (eval b) := by
    intro r hr
    have hmem := (proj_rel (V := V) r).mpr
      (congrArg A.val (show f r = 0 from hr) |>.trans (map_zero _))
    exact RingHom.mem_ker.mpr (by simpa only [aeval_eq_eval] using mem_zeroLocus_iff.mp hb r hmem)
  let l := f.liftOfSurjective hf ⟨eval b,hk⟩
  have hl : l.comp f = eval b := f.liftOfSurjective_comp hf ⟨eval b,hk⟩
  have hl' : l d ≠ 0 := by rw [← hD,← RingHom.comp_apply,hl]; exact hDb
  have he : P.map (eval b) = p.map l := by rw [← hP,Polynomial.map_map,hl]
  rw [he]
  exact hreg l hl'

end Eac3.Surface

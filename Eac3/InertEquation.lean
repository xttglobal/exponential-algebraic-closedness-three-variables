/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertDimension

/-!
# Specialization of the fibre equation

The same denominator works for every defining equation. Thus any nonzero
pair solving the chosen equation over a good base point gives a point of
the original variety.
-/

open MvPolynomial

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

namespace Eac3.Inert

open Surface

variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}

lemma eval_at_base [(Iv V).IsPrime] (b : SurfaceIndex → ℂ)
    (l : base V →+* ℂ) (hl : l.comp (restrictBase V) = eval b)
    (w : Fin 2 → ℂ) (q : Poly 3) :
    eval₂Hom l w (MvPolynomial.map (restrictBase V) (separate q)) =
      eval (complete b w) q := by
  rw [eval₂Hom_map_hom,hl]
  exact eval_separate (RingHom.id ℂ) b w q

lemma lift_equation [(Iv V).IsPrime] (hc : IsClosedG V)
    (P : MvPolynomial (Fin 2) (base V)) (r : base V)
    (hdiv : ∀ Q, fibreMap V Q = 0 → P ∣ C r * Q)
    (b : SurfaceIndex → ℂ) (l : base V →+* ℂ) (hl : l.comp (restrictBase V) = eval b)
    (hr : l r ≠ 0) (w : Fin 2 → ℂ) (ht : complete b w ∈ torus 3)
    (he : eval₂Hom l w P = 0) : complete b w ∈ V := by
  apply hc.2 _ ht
  intro q hq
  have hq' := (generic_eval V q).mp hq
  rw [← reduce_equation] at hq'
  obtain ⟨p,hp⟩ := hdiv _ hq'
  have h := congrArg (eval₂Hom l w) hp
  rw [map_mul,map_mul,he,zero_mul,eval₂Hom_C,eval_at_base b l hl] at h
  exact (mul_eq_zero.mp h).resolve_left hr

theorem plane_lift (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∈ Mv V hi) :
    letI := hi.2
    ∃ (P : MvPolynomial (Fin 2) (base V)) (D : MvPolynomial SurfaceIndex ℂ),
      P ≠ 0 ∧ fibreMap V P = 0 ∧ D ∉ vanishingIdeal ℂ (surfaceProj '' V) ∧
      ∀ b ∈ zeroLocus ℂ (vanishingIdeal ℂ (surfaceProj '' V)), eval b D ≠ 0 →
        ∃ l : base V →+* ℂ, l.comp (restrictBase V) = eval b ∧
          ∀ w : Fin 2 → ℂ, complete b w ∈ torus 3 → eval₂Hom l w P = 0 → complete b w ∈ V := by
  have := hi.2
  obtain ⟨P,hP,hne,r,hr,hdiv⟩ := generic_fibre hi hd hF hm
  obtain ⟨D,hD⟩ := restrict_surjective V r
  refine ⟨P,D,hne,hP,?_,?_⟩
  · rw [proj_rel]
    intro h
    exact hr (hD ▸ (show restrictBase V D = 0 from Subtype.ext h))
  intro b hb hn
  obtain ⟨l,hl⟩ := Leg.eval_base b hb
  change l.comp (restrictBase V) = eval b at hl
  have hl' : l r ≠ 0 := by rwa [← hD,← RingHom.comp_apply,hl]
  exact ⟨l,hl,lift_equation hc P r hdiv b l hl hl'⟩

end Eac3.Inert

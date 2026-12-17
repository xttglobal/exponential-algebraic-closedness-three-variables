/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.PrimeDimension
import EAC21.Generic

/-!
# One equation for a threefold over a surface

Use the dimension of the image of a polynomial map to compute the height
of its kernel. The generic equation theorem of EAC21 then chooses a single
polynomial and one base denominator for the whole ideal.
-/

open MvPolynomial

namespace Eac3.Inert

lemma height_one {R : Type} [CommRing R] [IsDomain R] (I : Ideal R) [I.IsPrime]
    (hR : ringKrullDim R = 4) (h : ringKrullDim (R ⧸ I) = 3) : I.height = 1 := by
  have h1 := EAC21.height_add_dimension_le I
  rw [h,hR] at h1
  have hn : I ≠ ⊥ := by
    intro he
    rw [he, (RingEquiv.quotientBot R).ringKrullDim,hR] at h
    norm_num at h
  refine le_antisymm ?_ (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hn))
  have hle : I.height + 3 ≤ (4 : ℕ∞) := WithBot.coe_le_coe.mp h1
  rw [show (4 : ℕ∞) = 1 + 3 by norm_num] at hle
  exact (ENat.add_le_add_iff_right (by simp : (3 : ℕ∞) ≠ ⊤)).mp hle

lemma plane_equation {A K : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Field K]
    (ι : A →+* K) (hι : Function.Injective ι) (w : Fin 2 → K)
    (ha : ringKrullDim A = 2) (hr : ringKrullDim (eval₂Hom ι w).range = 3) :
    ∃ P : MvPolynomial (Fin 2) A, eval₂Hom ι w P = 0 ∧ P ≠ 0 ∧
      ∃ r : A, r ≠ 0 ∧ ∀ Q, eval₂Hom ι w Q = 0 → P ∣ C r * Q := by
  let f := eval₂Hom ι w
  have hd : ringKrullDim (MvPolynomial (Fin 2) A) = 4 := by
    rw [ringKrullDim_of_isNoetherianRing_of_finite,ha,Nat.card_eq_fintype_card,Fintype.card_fin]
    norm_num
  have hq := (RingHom.quotientKerEquivRange f).ringKrullDim.trans hr
  have hp : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hbase (a : A) (h : C a ∈ RingHom.ker f) : a = 0 := by
    change f (C a) = 0 at h
    exact hι (by rwa [map_zero,← eval₂Hom_C ι w a])
  obtain ⟨P,hP,hp',-,r,hr',hclear⟩ := EAC21.generic_equation _ hp
    (height_one _ hd hq) hbase
  exact ⟨P,hP,fun he => hp'.ne_zero (by rw [he,map_zero]),r,hr',hclear⟩

end Eac3.Inert

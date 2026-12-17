/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Bounding a coefficient by a largest root

Viète's formula bounds the size of each coefficient in terms of the
leading coefficient, a binomial coefficient and a power of the largest
root modulus.  We use it in the reverse direction to exhibit a large root.
-/

namespace Eac3.Leg

open Polynomial

lemma norm_esymm_le (s : Multiset ℂ) (n : ℕ) (r : ℝ) (h : ∀ x ∈ s, ‖x‖ ≤ r) :
    ‖s.esymm n‖ ≤ (s.card.choose n : ℝ) * r ^ n := by
  rw [Multiset.esymm]
  apply (norm_multiset_sum_le _).trans
  let S := s.powersetCard n
  have hb (x : Multiset ℂ) (hx : x ∈ S) : ‖x.prod‖ ≤ r ^ n := by
    obtain ⟨hle,hcard⟩ := Multiset.mem_powersetCard.mp hx
    rw [Multiset.norm_prod]
    have hu := Multiset.prod_map_le_prod_map₀ (s := x) norm (fun _ => r)
      (fun _ _ => norm_nonneg _) (fun a ha => h a (Multiset.subset_of_le hle ha))
    simpa [Multiset.map_const,hcard] using hu
  have hm := Multiset.sum_map_le_sum_map (s := S) (fun x => ‖x.prod‖) (fun _ => r^n) hb
  rw [Multiset.map_map]
  simpa [S,Multiset.map_const,Multiset.card_powersetCard] using hm

lemma max_root_bound {p : ℂ[X]} (hd : 0 < p.natDegree) :
    ∃ w : ℂ, p.IsRoot w ∧ ∀ j ≤ p.natDegree,
      ‖p.coeff j‖ ≤ ‖p.leadingCoeff‖ * ((p.natDegree.choose (p.natDegree - j) : ℝ) *
        ‖w‖ ^ (p.natDegree - j)) := by
  classical
  have hp : p ≠ 0 := by intro h; simp [h] at hd
  have hs := IsAlgClosed.splits p
  have hn : p.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0
    rw [hs.natDegree_eq_card_roots,h0,Multiset.card_zero] at hd
    exact Nat.lt_irrefl _ hd
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image _ norm hn
  have hmax' : ∀ z ∈ p.roots, ‖z‖ ≤ ‖w‖ := fun z hz =>
    hmax z (Multiset.mem_toFinset.mpr hz)
  refine ⟨w,(mem_roots hp).mp (Multiset.mem_toFinset.mp hw),fun j hj => ?_⟩
  rw [coeff_eq_esymm_roots_of_splits hs hj,norm_mul,norm_mul,norm_pow,norm_neg,
    norm_one,one_pow,mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [← hs.natDegree_eq_card_roots] using
    norm_esymm_le p.roots (p.natDegree - j) ‖w‖ hmax'

end Eac3.Leg

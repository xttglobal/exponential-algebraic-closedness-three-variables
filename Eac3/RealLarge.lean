/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealDirection
import Eac3.RealPatch
import Eac3.RealLift
import Eac3.SheetReal
import Eac3.SurfaceHomogeneous

/-!
# Large patches with a common real irrational gradient

Choose a direction avoiding countably many families of tests before
choosing the integral character. The real displacement of the sheet
centre and all logarithmic coefficient bounds remain small compared
with the available radius, even after a logarithmic loss.
-/

open MvPolynomial Metric Set Filter Topology
noncomputable section
namespace Eac3.RealCase
open Leg

set_option maxHeartbeats 950000

lemma patch_rate {d : ℝ → ℝ}
    (hd : Tendsto (fun R => |d R| * Real.log R / R) atTop (𝓝 0))
    (N : ℕ) (D : ℝ) :
    Tendsto (fun R => (D+1)*(((N:ℝ)+1)*Real.log R + |d R|)*Real.log R / R)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun R : ℝ => Real.log R ^ 2 / R) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop ((2:ℕ) : ℝ) (s := 1) one_pos).tendsto_div_nhds_zero
  have h := ((hlog.const_mul ((N:ℝ)+1)).add hd).const_mul (D+1)
  simp only [mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun _ => ?_)
  ring

lemma enlarge_patch {F : AddPoly} {H : Finset AddPoly} {Y : YSpace → ZSpace} {a : YSpace}
    {U : Set YSpace} {m M ε : ℝ} (h : Patch F H Y a U m ε) (hM : m ≤ M) :
    Patch F H Y a U M ε :=
  ⟨h.1,h.2.1,fun G hG =>
    ⟨(h.2.2 G hG).1,(h.2.2 G hG).2.1.trans hM,(h.2.2 G hG).2.2⟩⟩

theorem large_patches {ι : Type} [Countable ι] [Nonempty ι] {F q : Leg.AddPoly}
    (hF : Irreducible F) (hq : Irreducible q) (hd : q ∣ topForm F) (hdeg : 0 < degreeOf 0 q)
    (hs : ¬ Leg.SparseReal q) (hn : ∀ m, m ≠ 0 → ¬ Associated q (linForm m))
    (H : ι → Finset Leg.AddPoly) (hH : ∀ i, ∀ G ∈ H i, ¬ F ∣ G) :
    ∃ g : Fin 2 → ℝ, (∃ i, Irrational (g i)) ∧
      ∀ i : ι, ∀ (D ε η T : ℝ), 0 < D → 0 < ε → 0 < η →
      ∃ (a : YSpace) (L : YSpace → ℂ) (r M : ℝ),
        (∀ j, (a j).re = 0) ∧ T+r < ‖a‖ ∧ 1 ≤ M ∧ D*M < r ∧ |(L a).re| ≤ M ∧
        Patch F (H i) (sheet L) a (ball a r) M ε ∧ AnalyticOnNhd ℂ L (ball a r) ∧
        (∀ u ∈ ball a r, ∀ v ∈ ball a r,
          ‖L u - L v - ∑ j : Fin 2, (g j : ℂ)*(u j - v j)‖ ≤ η*‖u-v‖) := by
  choose B hB hhom hsheet using fun i => real_sheet hF hq hd hdeg (H i) (hH i)
  obtain ⟨idx,hidx⟩ := exists_surjective_nat ι
  obtain ⟨a,w,g,ha,ha',hw,hq',hreg,hder,hg,hg'⟩ :=
    real_direction hq (Surface.homogeneous_factor hF hd) hdeg hs hn (B ∘ idx)
      (fun n => hB (idx n)) (fun n => hhom (idx n))
  refine ⟨g,hg',fun i D ε η T hD hε hη => ?_⟩
  obtain ⟨n,hn'⟩ := hidx i
  have hb : eval (Fin.cons w a) (B i) ≠ 0 := by rw [← hn']; exact hreg n
  obtain ⟨δ,N,L,hδ,hrate,hsol,hlim⟩ := hsheet i a w hq' hb hder hw
  obtain ⟨ρ,hρ,hρ'⟩ := hlim η hη
  obtain ⟨c,hc,hpatch⟩ := patch_of_powers (F := F) (H := H i) (N := N) hδ hε
  have han := norm_pos_iff.mpr ha
  let d := fun R : ℝ => (L R ((R:ℂ) • a)).re
  let M := fun R : ℝ => ((N:ℝ)+1)*Real.log R + |d R|
  let r := fun R : ℝ => (D+1)*M R
  have hsmall : Tendsto (fun R => r R * Real.log R / R) atTop (𝓝 0) :=
    patch_rate (d := d) hrate N D
  let t := min c (min δ (min ρ (‖a‖/2)))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨R,hsol',hinc,hpatch',hr,hR,hlog,hlarge⟩ :=
    (hsol.and (hρ'.and (hpatch.and ((hsmall.eventually_lt_const ht).and
      ((eventually_gt_atTop (0:ℝ)).and
      ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))).and
      (eventually_gt_atTop (T/(‖a‖/2))))))))).exists
  have hM : 1 ≤ M R := by
    unfold M
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (by linarith : 0 ≤ Real.log R),
      abs_nonneg (d R)]
  have hr0 : 0 < r R := by unfold r; positivity
  have hrate' := (div_lt_iff₀ hR).mp hr
  have hsub : r R ≤ t * R :=
    (le_mul_of_one_le_right hr0.le hlog).trans hrate'.le
  have h₁ : r R ≤ δ*R := hsub.trans (mul_le_mul_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) hR.le)
  have h₂ : r R ≤ ρ*R := hsub.trans (mul_le_mul_of_nonneg_right
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)) hR.le)
  have h₃ : r R ≤ ‖a‖/2*R := hsub.trans (mul_le_mul_of_nonneg_right
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)) hR.le)
  refine ⟨(R:ℂ) • a,L R,r R,M R,?_,?_,hM,?_,?_,?_,hsol'.1.mono (ball_subset_ball h₁),?_⟩
  · intro j
    simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,ha',mul_zero,
      zero_mul,sub_zero]
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    linarith [(div_lt_iff₀ (half_pos han)).mp hlarge]
  · unfold r
    nlinarith
  · change |d R| ≤ M R
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (by linarith))
  · have hbound := hrate'.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le)
    exact enlarge_patch
      (hpatch' _ (sheet (L R)) (r R) hr0 hbound (sheet_analytic hsol'.1) hsol'.2)
      (le_add_of_nonneg_right (abs_nonneg _))
  · intro u hu v hv
    simp only [hg]
    exact hinc u (ball_subset_ball h₂ hu) v (ball_subset_ball h₂ hv)

end Eac3.RealCase

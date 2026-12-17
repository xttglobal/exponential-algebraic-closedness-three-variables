/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Analytic division by a coordinate

Subtract the power series obtained by setting the first coordinate to
zero. In each term replace the entries one at a time. Multilinearity gives
a factor of the first coordinate in every difference. The new coefficient
norms are bounded by the old ones times the degree, so the resulting
series has positive radius.
-/

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Eac3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Division

def kill : (ℂ × E) →L[ℂ] (ℂ × E) :=
  (ContinuousLinearMap.inr ℂ ℂ E).comp (ContinuousLinearMap.snd ℂ ℂ E)

lemma kill_apply (x : ℂ × E) : kill x = (0,x.2) := rfl

lemma norm_kill : ‖(kill : (ℂ × E) →L[ℂ] (ℂ × E))‖ ≤ 1 := by
  refine (kill (E := E)).opNorm_le_bound zero_le_one ?_
  intro x
  simp only [kill_apply, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), one_mul]
  exact le_max_right _ _

def entry {n : ℕ} (i : Fin (n+1)) (j : Fin n) : (ℂ × E) →L[ℂ] (ℂ × E) :=
  if (i.succAbove j).val < i.val then ContinuousLinearMap.id ℂ (ℂ × E) else kill

def series (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) :
    FormalMultilinearSeries ℂ (ℂ × E) ℂ :=
  fun n => ∑ i : Fin (n+1),
    (((p (n+1)).curryMid i) (1,0)).compContinuousLinearMap (entry i)

lemma series_bound (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (n : ℕ) :
    ‖series p n‖ ≤ ((n:ℝ) + 1) * ‖p (n+1)‖ := by
  unfold series
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (n+1), ‖p (n+1)‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hn : ∏ j, ‖(entry i j : (ℂ × E) →L[ℂ] (ℂ × E))‖ ≤ 1 := by
        refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (g := fun _ => (1:ℝ)) ?_).trans (by simp)
        intro j _
        unfold entry
        split
        · exact ContinuousLinearMap.norm_id_le
        · exact norm_kill
      refine (mul_le_of_le_one_right (norm_nonneg _) hn).trans ?_
      simpa [ContinuousMultilinearMap.norm_curryMid, Prod.norm_def] using
        (((p (n+1)).curryMid i).le_opNorm (1,0))
    _ = _ := by simp

lemma positive (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (hp : 0 < p.radius) :
    0 < (series p).radius := by
  obtain ⟨r,hr,hrp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,hC,hb⟩ := p.norm_mul_pow_le_of_lt_radius hrp
  have hr' := ENNReal.coe_pos.mp hr
  have hr'' : 0 < (r:ℝ) := hr'
  refine lt_of_lt_of_le (b := ↑(r/2 : ℝ≥0)) (by positivity) ?_
  refine (series p).le_radius_of_bound (C / (r:ℝ)) ?_
  intro n
  have h : (n:ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  rw [le_div_iff₀ hr'']
  push_cast
  calc
    _ ≤ (2 ^ n * ‖p (n+1)‖) * ((r:ℝ) / 2) ^ n * (r:ℝ) := by
      gcongr
      exact (series_bound p n).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    _ = ‖p (n+1)‖ * (r:ℝ) ^ (n+1) := by
      rw [div_pow, pow_succ]
      field_simp
    _ ≤ C := hb _

def partialTuple {n : ℕ} (x : ℂ × E) (k : ℕ) : Fin (n+1) → ℂ × E :=
  fun j => if j.val < k then x else kill x

lemma series_apply (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (n : ℕ) (x : ℂ × E) :
    x.1 * series p n (fun _ => x) =
      p (n+1) (fun _ => x) - p (n+1) (fun _ => kill x) := by
  let f (k : ℕ) := p (n+1) (partialTuple x k)
  have step (i : Fin (n+1)) :
      x.1 * ((((p (n+1)).curryMid i) (1,0)).compContinuousLinearMap
        (entry i)) (fun _ => x) = f (i.val + 1) - f i.val := by
    let v : Fin n → ℂ × E := fun j => entry i j x
    have hu : i.insertNth x v = partialTuple x (i.val + 1) := by
      apply Fin.insertNth_eq_iff.mpr
      constructor
      · simp [partialTuple]
      · funext j
        have h := i.succAbove_ne j
        have he : (i.succAbove j).val < i.val + 1 ↔ (i.succAbove j).val < i.val := by omega
        simp only [v,entry,Fin.removeNth,partialTuple,he]
        split <;> rfl
    have hl : i.insertNth (kill x) v = partialTuple x i.val := by
      apply Fin.insertNth_eq_iff.mpr
      constructor
      · simp [partialTuple]
      · funext j
        simp only [v,entry,Fin.removeNth,partialTuple]
        split <;> rfl
    have he : x - kill x = x.1 • ((1,0) : ℂ × E) := by
      ext <;> simp [kill_apply]
    have hd := congrArg (fun L : (ℂ × E) [×n]→L[ℂ] ℂ => L v)
      ((map_sub ((p (n+1)).curryMid i) x (kill x)).symm.trans
        ((congrArg _ he).trans (map_smul _ _ _)))
    simp only [sub_apply, smul_apply,
      ContinuousMultilinearMap.curryMid_apply, hu, hl, smul_eq_mul] at hd
    exact hd.symm
  unfold series
  rw [sum_apply, Finset.mul_sum]
  refine (Finset.sum_congr rfl (fun i _ => step i)).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1)-f k), Finset.sum_range_sub]
  have h1 : partialTuple (n := n) x (n+1) = fun _ => x := by funext j; simp [partialTuple,j.isLt]
  have h0 : partialTuple (n := n) x 0 = fun _ => kill x := by funext j; simp [partialTuple]
  simp only [f,h1,h0]

end Division

theorem analytic_div {b : E} {f : ℂ × E → ℂ} (hf : AnalyticAt ℂ f (0,b))
    (hz : ∀ᶠ v in 𝓝 b, f (0,v) = 0) :
    ∃ g : ℂ × E → ℂ, AnalyticAt ℂ g (0,b) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ),b), f p = p.1 * g p := by
  obtain ⟨p,hp⟩ := hf
  let c : ℂ × E := (0,b)
  let q := Division.series p
  have hq := q.hasFPowerSeriesOnBall (Division.positive p hp.radius_pos)
  have hsub : AnalyticAt ℂ (fun x => x - c) c := analyticAt_id.sub analyticAt_const
  have hg : AnalyticAt ℂ q.sum (c-c) := by rw [sub_self]; exact hq.analyticAt
  refine ⟨fun x => q.sum (x-c),hg.comp (f := fun x => x-c) hsub,?_⟩
  have hproj : Tendsto (fun x : ℂ × E => (0,x.2)) (𝓝 c) (𝓝 c) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd
  have htrans : Tendsto (fun x => x-c) (𝓝 c) (𝓝 0) := by
    simpa using (hsub.continuousAt.tendsto)
  filter_upwards [hp.eventually_hasSum_sub, hproj.eventually hp.eventually_hasSum_sub,
    htrans.eventually hq.eventually_hasSum_sub, continuousAt_snd.tendsto.eventually hz]
    with x hx hy hq' hz'
  have h := (hasSum_nat_add_iff' 1).mpr (hx.sub hy)
  have h0 : p 0 (fun _ => x-c) = p 0 (fun _ => (0,x.2)-c) :=
    congrArg _ (funext fun i => Fin.elim0 i)
  dsimp only [c] at h0
  simp only [Finset.sum_range_one,h0, sub_self, sub_zero,hz'] at h
  simp only [sub_zero] at hq'
  apply h.unique
  apply (hq'.mul_left x.1).congr_fun
  intro n
  have he := Division.series_apply p n (x-c)
  have hfirst : (x-c).1 = x.1 := by simp [c]
  rw [hfirst] at he
  have he' : Division.kill (x-c) = ((0,x.2) : ℂ × E) - (0,b) := by
    apply Prod.ext
    · change (0 : ℂ) = 0 - 0
      simp
    · rfl
  rw [he'] at he
  exact he.symm

end Eac3

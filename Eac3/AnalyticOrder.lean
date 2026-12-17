/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.AnalyticDiv

/-!
# The first nonzero coefficient in one coordinate

For a nonzero analytic germ in a radial parameter and other variables,
divide out the largest common power of the parameter. If every power
divided it, then every one-dimensional restriction would vanish
identically, by the one-variable theorem on the order of a zero.
-/

open Filter Topology Metric
noncomputable section
namespace Eac3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {b : E} {f : ℂ × E → ℂ}

theorem analytic_div_all (hf : AnalyticAt ℂ f (0,b))
    (h : ∀ n : ℕ, ∃ g : ℂ × E → ℂ, AnalyticAt ℂ g (0,b) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ),b), f p = p.1 ^ n * g p) :
    ∀ᶠ p in 𝓝 ((0:ℂ),b), f p = 0 := by
  obtain ⟨r,hr,hrf⟩ := Metric.eventually_nhds_iff.mp hf.eventually_analyticAt
  let c : ℂ × E := (0,b)
  filter_upwards [ball_mem_nhds c (half_pos hr)] with x hx
  let L := fun t : ℂ => c + t • (x-c)
  have h0 : L 0 = c := by simp [L]
  have h1 : L 1 = x := by simp [L]
  have hL : ∀ t, AnalyticAt ℂ L t := fun _ => by unfold L; fun_prop
  have ha : AnalyticOnNhd ℂ (f ∘ L) (ball 0 2) := by
    intro t ht
    refine (hrf (y := L t) ?_).comp (hL t)
    change dist (c + t • (x-c)) c < r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,← dist_eq_norm]
    rw [mem_ball,dist_zero_right] at ht
    rw [mem_ball] at hx
    nlinarith [mul_lt_mul_of_pos_right ht (half_pos hr),mul_le_mul_of_nonneg_left hx.le (norm_nonneg t)]
  have hz : (0:ℂ) ∈ ball (0:ℂ) 2 := mem_ball_self (by norm_num)
  have htop : analyticOrderAt (f ∘ L) 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro n
    obtain ⟨g,hg,he⟩ := h n
    have hg' : AnalyticAt ℂ (g ∘ L) 0 := by
      apply AnalyticAt.comp _ (hL 0)
      rwa [h0]
    refine (natCast_le_analyticOrderAt (ha 0 hz)).mpr
      ⟨fun t => x.1 ^ n * (g ∘ L) t, analyticAt_const.mul hg', ?_⟩
    have hT : Tendsto L (𝓝 0) (𝓝 c) := by simpa only [h0] using (hL 0).continuousAt.tendsto
    filter_upwards [hT.eventually he] with t ht
    rw [Function.comp_apply,ht]
    have he' : (L t).1 = t * x.1 := by simp [L,c]
    rw [he',mul_pow,sub_zero,smul_eq_mul,mul_assoc]
    rfl
  have he := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isPreconnected_ball hz (analyticOrderAt_eq_top.mp htop)
  simpa only [Function.comp_apply,h1] using he (show (1:ℂ) ∈ ball (0:ℂ) 2 by
    rw [mem_ball, dist_zero_right, norm_one]; norm_num)

theorem analytic_remove_power (hf : AnalyticAt ℂ f (0,b))
    (hn : ¬ ∀ᶠ p in 𝓝 ((0 : ℂ),b), f p = 0) :
    ∃ (k : ℕ) (g : ℂ × E → ℂ), AnalyticAt ℂ g (0,b) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ),b), f p = p.1 ^ k * g p) ∧
      ¬ ∀ᶠ v in 𝓝 b, g (0,v) = 0 := by
  by_contra h
  apply hn
  apply analytic_div_all hf
  intro n
  induction n with
  | zero => exact ⟨f,hf,Eventually.of_forall fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,he⟩ := ih
    have hz : ∀ᶠ v in 𝓝 b, g (0,v) = 0 := by
      by_contra h'
      exact h ⟨n,g,hg,he,h'⟩
    obtain ⟨q,hq,hgq⟩ := analytic_div hg hz
    refine ⟨q,hq,?_⟩
    filter_upwards [he,hgq] with p hp hgp
    rw [hp,hgp,pow_succ,mul_assoc]

end Eac3

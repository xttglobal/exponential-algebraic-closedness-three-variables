/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Defs

/-!
# Holomorphic logarithms on open convex sets

The covering lift gives a continuous logarithm. Near each point its
increment agrees with the principal logarithm of a ratio near one.
-/

open Set Filter Topology
namespace Eac3

variable {n : ℕ} {U : Set (Fin n → ℂ)}

/-- A nonvanishing analytic function admits a single analytic logarithm
throughout a nonempty open convex set. -/
theorem analytic_log_on_convex (ho : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    {g : (Fin n → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g U) (hn : ∀ z ∈ U, g z ≠ 0) :
    ∃ f, AnalyticOnNhd ℂ f U ∧ ∀ z ∈ U, Complex.exp (f z) = g z := by
  have hs : IsSimplyConnected U := by
    have := hc.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace U)
  have hzero : 0 ∉ g '' U := by
    rintro ⟨x,hx,h⟩
    exact hn x hx h
  obtain ⟨f,hf,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs ho hg.continuousOn hzero
  change ∀ ⦃z⦄, z ∈ U → Complex.exp (f z) = g z at he
  refine ⟨f,?_,fun z hz => he hz⟩
  intro z hz
  have ha : AnalyticAt ℂ (fun x => Complex.log (g x / g z) + f z) z := by
    apply AnalyticAt.add _ analyticAt_const
    exact (hg z hz).div_const.clog (by rw [div_self (hn z hz)]; exact Complex.one_mem_slitPlane)
  apply ha.congr
  have hcont : ContinuousAt (fun x => (f x - f z).im) z :=
    Complex.continuous_im.continuousAt.comp ((hf.continuousAt (ho.mem_nhds hz)).sub continuousAt_const)
  have hnear : ∀ᶠ x in 𝓝 z, (f x - f z).im ∈ Ioo (-Real.pi) Real.pi :=
    hcont (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [ho.mem_nhds hz, hnear] with x hx hh
  rw [← he hx, ← he hz, ← Complex.exp_sub, Complex.log_exp hh.1 hh.2.le, sub_add_cancel]

end Eac3

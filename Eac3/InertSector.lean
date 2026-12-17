/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertSweep
import Eac3.InertRadial

/-!
# Uniform estimates in sectors at the two real ends

On a disk with centre R and radius R/2, exp z dominates every fixed
power of |z| uniformly as R tends to positive infinity. On the reflected
disk apply the same estimate to the reversed polynomial.
-/

open MvPolynomial Filter Topology Bornology
noncomputable section
namespace Eac3.Inert

lemma sweep_norm : Tendsto (fun p : ℝ × ℂ => ‖p.2‖) sweep atTop :=
  tendsto_norm_atTop_iff_cobounded.mpr sweep_snd

lemma x_sector {P : XPoly} (hp : P ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    ∀ᶠ p in sweep, ‖p.2‖⁻¹ ≤ ‖eval ![p.2*v] P‖ ∧
      ‖eval ![p.2*v] P‖ ≤ ‖p.2‖^(P.totalDegree+1) := by
  have ht : Tendsto (fun p : ℝ × ℂ => (p.2⁻¹,![v])) sweep (𝓝 (0,![v])) :=
    (tendsto_inv₀_cobounded.comp sweep_snd).prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (Sheet.scaled_lower (nonzero_one_variable hp hv)),
    ht.eventually (Sheet.scaled_upper P ![v]),sweep_norm.eventually (eventually_gt_atTop 0)]
    with p hl hh h
  have hn : p.2⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.mp h)
  specialize hl hn
  specialize hh hn
  have heq : p.2 • ![v] = ![p.2*v] := by funext i; fin_cases i; rfl
  simp only [inv_inv,heq] at hl hh
  exact ⟨(inv_le_iff_one_le_mul₀ h).mpr hl,hh⟩

lemma sector_eval {P : TPoly} (hp : P ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    Moderate (fun z => (P.map (eval ![z*v])).eval (Complex.exp z)) := by
  let N := P.support.sup (fun j => (P.coeff j).totalDegree) + 1
  let M : ℝ := (N:ℝ)+1
  have hM : 1 ≤ M := by unfold M; simp
  refine ⟨2*(M+P.natDegree),by linarith [Nat.cast_nonneg (α := ℝ) P.natDegree],?_⟩
  filter_upwards [sweep_bounds,sweep_norm.eventually (eventually_ge_atTop 2),
    sweep_norm.eventually (eventually_ge_atTop (P.support.card:ℝ)),
    sweep_norm.eventually (RationalFactor.exp_pole (a := 1) one_pos (by norm_num : (0:ℝ) < 1/4) N),
    (eventually_all_finset P.support).mpr fun j hj => x_sector (Polynomial.mem_support_iff.mp hj) hv]
    with p hs h2 hc ht h
  obtain ⟨hR,hR',hz,hz'⟩ := hs
  have h1 : 1 ≤ ‖p.2‖ := by linarith
  have h0 : 0 < ‖p.2‖ := by linarith
  have hb (j) (hj : j ∈ P.support) : (‖p.2‖^N)⁻¹ ≤ ‖eval ![p.2*v] (P.coeff j)‖ ∧
      ‖eval ![p.2*v] (P.coeff j)‖ ≤ ‖p.2‖^N := by
    have hn := le_self_pow₀ h1 (by unfold N; omega : N ≠ 0)
    have hd := Finset.le_sup (f := fun j => (P.coeff j).totalDegree) hj
    exact ⟨((inv_le_inv₀ (by positivity) h0).mpr hn).trans (h j hj).1,
      (h j hj).2.trans (pow_le_pow_right₀ h1 (Nat.succ_le_succ hd))⟩
  let q := P.map (eval ![p.2*v])
  have heq : q.support = P.support := by
    ext j
    rw [Polynomial.mem_support_iff,show q = _ from rfl,Polynomial.coeff_map]
    constructor
    · exact fun hj => Polynomial.mem_support_iff.mpr (fun h0 => hj (by rw [h0,map_zero]))
    · exact fun hj => norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hb j hj).1)
  have hd : q.natDegree = P.natDegree := by rw [Leg.deg_support,heq,← Leg.deg_support]
  have hq : q ≠ 0 := Polynomial.support_nonempty.mp (heq.symm ▸ Polynomial.support_nonempty.mpr hp)
  have ht' : ‖p.2‖^(2*N+2) ≤ ‖Complex.exp p.2‖ := by
    rw [Complex.norm_exp]
    exact ht.trans (Real.exp_le_exp.mpr (by rw [pow_one]; linarith))
  have hh := Leg.growth h2 hq (by rwa [heq]) (fun j hj => by
    rw [show q = _ from rfl,Polynomial.coeff_map]
    exact hb j (heq ▸ hj)) ht'
  rw [hd,Complex.norm_exp,Real.log_exp] at hh
  refine ⟨hh.1,?_⟩
  change |Real.log ‖q.eval (Complex.exp p.2)‖| ≤ _
  have hlog := (Real.log_le_self h0.le).trans hz'
  have hu := mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ M)
  have hu' := mul_le_mul_of_nonneg_left (hz.trans hz') (Nat.cast_nonneg (α := ℝ) P.natDegree)
  have hl' : 0 ≤ (P.natDegree : ℝ)*p.2.re :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  unfold M at *
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hh.2).1,(abs_le.mp hh.2).2]

lemma at_infinity {P : XTPoly} (hP : P ≠ 0) {x : ℂ → ℂ}
    (hx : x = id ∨ x = (fun z => -z)) : Moderate (fun z => eval (expPair (x z)) P) := by
  let Q := expandT P
  have hQ : Q ≠ 0 := (map_ne_zero_iff expandT expandT.injective).mpr hP
  rcases hx with rfl|rfl
  · simpa only [id_eq,mul_one,eval_expandT,expPair,Q] using
      sector_eval hQ (v := 1) one_ne_zero
  obtain ⟨C,hC,hu⟩ := sector_eval (mt Polynomial.reverse_eq_zero.mp hQ)
    (v := -1) (neg_ne_zero.mpr one_ne_zero)
  refine ⟨C + 2 * Q.natDegree,by linarith [Nat.cast_nonneg (α := ℝ) Q.natDegree],?_⟩
  filter_upwards [hu,sweep_bounds] with p h hs
  simp only [mul_neg,mul_one] at h
  let := invertibleOfNonzero (Complex.exp_ne_zero (-p.2))
  have he := Polynomial.eval₂_reverse_mul_pow (eval ![-p.2]) (Complex.exp (-p.2)) Q
  rw [invOf_eq_inv,← Complex.exp_neg,neg_neg,← Polynomial.eval_map,← Polynomial.eval_map,
    show Q = expandT P from rfl,eval_expandT] at he
  rw [expPair,← he]
  have ht := pow_ne_zero Q.natDegree (Complex.exp_ne_zero (-p.2))
  refine ⟨mul_ne_zero h.1 ht,?_⟩
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h.1) (norm_ne_zero_iff.mpr ht),
    norm_pow,Real.log_pow,Complex.norm_exp,Real.log_exp,Complex.neg_re]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (expandT P).natDegree)]
  have hle := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hs.2.2.2)
    (Nat.cast_nonneg (α := ℝ) Q.natDegree)
  unfold Q at *
  linarith [h.2]

end Eac3.Inert

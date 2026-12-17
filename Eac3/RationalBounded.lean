/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalSlope
import Eac3.RationalCone
import Eac3.SurfaceSection
import Eac3.ConeContraction

/-!
# Exponential points from any bounded branch

The analytic branch supplies the first additive coordinate and its
exponential. On the cone the remaining two torus coordinates have an
analytic logarithm with logarithmic growth of its real part. Apply the
two-dimensional contraction argument and restore the omitted coordinates.
-/

open Set Filter Topology Metric MvPolynomial
noncomputable section
namespace Eac3.RationalFactor

variable {V : Set (Pt 3)} {F : MvPolynomial (Fin 3) ℂ}

def reduced (V : Set (Pt 3)) : Set (Pt 2) :=
  {x | ∃ h, mk (Fin.cons h (zc x)) (Fin.cons (Complex.exp h) (wc x)) ∈ V}

lemma restore (D : ConeData (reduced V) 1) : InfExp V := by
  intro hf
  apply D.infinite
  refine (hf.image (fun z : Fin 3 → ℂ => (fun i : Fin 2 => z i.succ))).subset ?_
  rintro y ⟨⟨h,hh⟩,_⟩
  change mk (Fin.cons h y) (Fin.cons (Complex.exp h) (cexp y)) ∈ V at hh
  refine ⟨Fin.cons h y,?_,by funext i; simp⟩
  have e : cexp (Fin.cons h y) = Fin.cons (Complex.exp h) (cexp y) := by
    funext i
    cases i using Fin.cases <;> simp [cexp]
  change mk (Fin.cons h y) (cexp (Fin.cons h y)) ∈ V
  rwa [e]

lemma real_bound {t R Q : ℝ} {N : ℕ} (ht : 1 ≤ t) (hR : 1 ≤ R)
    (hQ : 1 ≤ Q) (hb : Q ≤ R * t^N) :
    Real.log (Q^2+1) ≤ (Real.log (R^2+1) + (↑(N*2:ℕ) : ℝ)) * (1 + Real.log t) := by
  apply Cone.log_upper hR ht
  rw [Real.exp_log (by positivity),add_mul,one_mul,pow_mul]
  calc
    _ ≤ (R * t^N)^2 + (t^N)^2 :=
      add_le_add (pow_le_pow_left₀ (by linarith) hb _) (one_le_pow₀ (one_le_pow₀ ht))
    _ = _ := by rw [mul_pow]

lemma graph_analytic {x : Plane} {h : Plane → ℂ} (ha : AnalyticAt ℂ h x) (i : SurfaceIndex) :
    AnalyticAt ℂ (fun y => graph h y i) x := by
  rcases i with i | ⟨⟩
  · cases i using Fin.cases with
    | zero => simpa only [graph,Sum.elim_inl,Fin.cons_zero] using ha
    | succ i =>
      simp only [graph,Sum.elim_inl,Fin.cons_succ]
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt x
  · exact ha.cexp

theorem bounded_sheet (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = 3) (hF : DenseIn V F)
    (hm : Pi.single 0 1 ∉ Mv V hi) (h2 : H2m F (Pi.single 0 1))
    {A : ℂ} {e : ℕ} {q : ℚ} {H : ℂ × ℂ → ℂ}
    (hA : A ≠ 0) (he : 0 < e) (h : onSheet F A e q H) : InfExp V := by
  obtain ⟨S,hS,sec⟩ := surface_section hc hi hd hF hm
  obtain ⟨v,C,N,hC,hv⟩ := choose_slope hi hF hm h2 hA he h hS
  obtain ⟨a,s,hl,ha,hs,hb⟩ := chart_cone hA he hv
  let p := fun y : Plane => (s y,y 1 / y 0)
  let h₀ := H ∘ p
  have hp (y) (hy : y ∈ Cone.region a) : coords A e (p y) = y :=
    inverse_formula hA (hb y hy).1 (hb y hy).2.2.1
  have hap (y) (hy : y ∈ Cone.region a) : AnalyticAt ℂ p y := by
    have hy' (i : Fin 2) : AnalyticAt ℂ (fun z : Plane => z i) y :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _
    exact (hs y hy).prod ((hy' 1).div (hy' 0) (hb y hy).1)
  have ha₀ (y) (hy : y ∈ Cone.region a) : AnalyticAt ℂ h₀ y :=
    (hb y hy).2.2.2.1.comp (f := p) (hap y hy)
  have hF₀ (y) (hy : y ∈ Cone.region a) : eval (fun i => graph h₀ y (.inl i)) F = 0 := by
    have h' : eval (Fin.cons (H (p y)) (coords A e (p y))) F = 0 := (hb y hy).2.2.2.2.1
    rw [hp y hy] at h'
    exact h'
  have hbound (y) (hy : y ∈ Cone.region a) (P) (hP : P ∈ S) :
      bound C N (s y) (eval (graph h₀ y) P) := by
    have heq : lifted A e H (p y) = graph h₀ y := by
      unfold lifted graph
      rw [hp y hy]
      rfl
    rw [← heq]
    exact (hb y hy).2.2.2.2.2.2 P hP
  have hn (y) (hy : y ∈ Cone.region a) (P) (hP : P ∈ S) : eval (graph h₀ y) P ≠ 0 := by
    intro hz
    have h' := (hbound y hy P hP).1
    norm_num [hz] at h'
  obtain ⟨G,hG,hsec,hlog⟩ := sec _ (Cone.region_open a) (Cone.region_convex a)
    (Cone.region_nonempty a) (graph h₀) (fun i y hy => graph_analytic (ha₀ y hy) i) hF₀ hn
  let M := max 1 ((‖a‖+2)/‖A‖)
  let R := C * M^N
  have hM : 1 ≤ M := le_max_left _ _
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hM)
  have hlog' : 0 ≤ Real.log (R^2+1) := Real.log_nonneg (by nlinarith)
  apply restore
  refine { a := a, ha := hl, ha1 := ha, γ := 1, hγ := one_pos, hγ1 := le_rfl
           q := Real.log (R^2+1) + (↑(N*2:ℕ) : ℝ), hq := by positivity
           U := Cone.region a, G := G, hd := hG, hcone := Cone.in_region a
           hsec := fun y hy => ⟨⟨h₀ y,hsec y hy⟩,by simp⟩
           hre := ?_ }
  intro t ht y hy i
  have hy' := Cone.in_region a t ht hy
  have hsn := (hb y hy').2.1
  have hsl := (hb y hy').2.2.2.2.2.1
  have hlow : 1 ≤ ‖s y‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hsn)).mpr hsl
  have hQ := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n := N) hlow)
  refine (hlog y hy' _ hQ (fun P hP => hbound y hy' P hP) i).trans ?_
  apply real_bound ht hR hQ
  have hyb : y ∈ ball (t • a) (2*t) := by
    rw [Complex.coe_smul] at hy
    exact closedBall_subset_ball (by linarith) hy
  have hu : ‖s y‖⁻¹ ≤ M * t := inverse_bound he hsn hsl (hb y hy').2.2.1 ht hyb
  calc
    _ ≤ C * (M*t)^N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu _) (by linarith)
    _ = _ := by rw [mul_pow,← mul_assoc]

end Eac3.RationalFactor

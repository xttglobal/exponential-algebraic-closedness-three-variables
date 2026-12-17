/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.CurveDensity

/-!
# The constant-character case over a curve

Suppose the character with row m is constant. The relative prime ideal
has height at most one. Enlarge the set of points by letting the base
point vary independently and multiplying the torus point by exp(t v)
for a fixed v with m · v = 0. The enlarged set still has a prime ideal,
by irreducibility in the first two parameters and the identity theorem
in t. This ideal still contains the nonzero character equation, so it
must equal the original relative ideal.
-/

open MvPolynomial Filter Topology
noncomputable section
namespace Eac3.Curve

variable {n : ℕ} {V : Set (Pt n)}

/-- On a prime locus, two polynomial tests that each succeed somewhere
succeed simultaneously somewhere. -/
lemma joint_test {σ : Type} {S : Set (σ → ℂ)} (hp : (vanishingIdeal ℂ S).IsPrime)
    (P Q : MvPolynomial σ ℂ) {x y : σ → ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (hP : eval x P ≠ 0) (hQ : eval y Q ≠ 0) : ∃ z ∈ S, eval z P ≠ 0 ∧ eval z Q ≠ 0 := by
  by_contra! h
  apply hp.mul_notMem (fun h' => hP (EAC21.mem_poly_ideal.mp h' x hx))
    (fun h' => hQ (EAC21.mem_poly_ideal.mp h' y hy))
  apply EAC21.mem_poly_ideal.mpr
  intro z hz
  rw [map_mul, mul_eq_zero]
  exact or_iff_not_imp_left.mpr (h z hz)

def orbitPoint (z : Fin n → ℂ) (x : Pt n) (v : Fin n → ℂ) (t : ℂ) :
    EAC21.Ambient (Fin n) := (z, EAC21.expMap (wc x) (t • v))

def sweep (V : Set (Pt n)) (v : Fin n → ℂ) : Set (EAC21.Ambient (Fin n)) :=
  {p | ∃ z ∈ base V, ∃ x ∈ V, ∃ t, orbitPoint z x v t = p}

lemma pair_subset_sweep (V : Set (Pt n)) (v : Fin n → ℂ) : pair '' V ⊆ sweep V v := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨zc x,EAC21.subset_zarClosure _ ⟨x,hx,rfl⟩,x,hx,0,?_⟩
  apply Prod.ext
  · rfl
  funext i
  simp [orbitPoint, EAC21.expMap, pair]

lemma sweep_subset (h : IsClosedG V) (v : Fin n → ℂ) :
    sweep V v ⊆ base V ×ˢ EAC21.torus (Fin n) := by
  rintro _ ⟨z,hz,x,hx,t,rfl⟩
  exact ⟨hz,EAC21.expMap_mem_torus (h.1 hx) _⟩

private lemma polynomial_z (P : Poly n) (x : Pt n) (v : Fin n → ℂ) (t : ℂ) :
    ∃ Q : MvPolynomial (Fin n) ℂ,
      ∀ z, eval z Q = EAC21.polyAt P (orbitPoint z x v t) := by
  let p : Fin n ⊕ Fin n → MvPolynomial (Fin n) ℂ :=
    Sum.elim (fun i => C (EAC21.expMap (wc x) (t • v) i)) X
  refine ⟨bind₁ p P,fun z => ?_⟩
  have h := aeval_bind₁ z p P
  simp only [aeval_eq_eval] at h
  rw [h]
  have he : (fun i => eval z (p i)) = EAC21.coords (orbitPoint z x v t) := by
    funext i
    cases i <;> simp [p, EAC21.coords, orbitPoint]
  rw [he]
  rfl

private lemma polynomial_x (P : Poly n) (z v : Fin n → ℂ) (t : ℂ) :
    ∃ Q : Poly n, ∀ x, eval x Q = EAC21.polyAt P (orbitPoint z x v t) := by
  let p : Fin n ⊕ Fin n → Poly n :=
    Sum.elim (fun i => X (Sum.inr i) * C (Complex.exp ((t • v) i))) (fun i => C (z i))
  refine ⟨bind₁ p P,fun x => ?_⟩
  have h := aeval_bind₁ x p P
  simp only [aeval_eq_eval] at h
  rw [h]
  have he : (fun i => eval x (p i)) = EAC21.coords (orbitPoint z x v t) := by
    funext i
    cases i <;> simp [p, EAC21.coords, orbitPoint, EAC21.expMap, wc]
  rw [he]
  rfl

private lemma analytic_t (P : Poly n) (z : Fin n → ℂ) (x : Pt n) (v : Fin n → ℂ) :
    AnalyticOnNhd ℂ (fun t => EAC21.polyAt P (orbitPoint z x v t)) Set.univ := by
  intro t _
  have ha : AnalyticAt ℂ (orbitPoint z x v) t := by
    have hb : AnalyticAt ℂ (fun s : ℂ => s • v) t := analyticAt_id.smul analyticAt_const
    exact analyticAt_const.prod ((EAC21.analyticAt_expMap (wc x) _).comp hb)
  exact (EAC21.analyticAt_polyAt P _).comp ha

private lemma simultaneous (hi : IsIrred V) (v : Fin n → ℂ) (P Q : Poly n)
    (hP : P ∉ vanishingIdeal ℂ (EAC21.coords '' sweep V v))
    (hQ : Q ∉ vanishingIdeal ℂ (EAC21.coords '' sweep V v)) :
    ∃ p ∈ sweep V v, EAC21.polyAt P p ≠ 0 ∧ EAC21.polyAt Q p ≠ 0 := by
  rw [EAC21.mem_poly_ideal] at hP hQ
  push Not at hP hQ
  obtain ⟨_,⟨_,⟨z,hz,x,hx,t,rfl⟩,rfl⟩,hp⟩ := hP
  obtain ⟨_,⟨_,⟨z',hz',x',hx',t',rfl⟩,rfl⟩,hq⟩ := hQ
  change EAC21.polyAt P (orbitPoint z x v t) ≠ 0 at hp
  change EAC21.polyAt Q (orbitPoint z' x' v t') ≠ 0 at hq
  obtain ⟨R,hR⟩ := polynomial_z P x v t
  obtain ⟨R',hR'⟩ := polynomial_z Q x' v t'
  rw [← hR] at hp
  rw [← hR'] at hq
  obtain ⟨a,ha,haP,haQ⟩ := joint_test (base_prime hi) R R' hz hz' hp hq
  rw [hR] at haP
  rw [hR'] at haQ
  obtain ⟨L,hL⟩ := polynomial_x P a v t
  obtain ⟨L',hL'⟩ := polynomial_x Q a v t'
  rw [← hL] at haP
  rw [← hL'] at haQ
  obtain ⟨b,hb,hbP,hbQ⟩ := joint_test hi.2 L L' hx hx' haP haQ
  rw [hL] at hbP
  rw [hL'] at hbQ
  by_contra! hall
  have he : (fun s => EAC21.polyAt Q (orbitPoint a b v s)) =ᶠ[𝓝 t] fun _ => (0 : ℂ) := by
    filter_upwards [((analytic_t P a b v) t (Set.mem_univ _)).continuousAt.eventually_ne hbP]
      with s hs
    exact hall _ ⟨a,ha,b,hb,s,rfl⟩ hs
  have heq := (analytic_t Q a b v).eq_of_eventuallyEq (fun _ _ => analyticAt_const) he
  exact hbQ (congrFun heq t')

lemma sweep_prime (hi : IsIrred V) (v : Fin n → ℂ) :
    (vanishingIdeal ℂ (EAC21.coords '' sweep V v)).IsPrime := by
  apply Ideal.isPrime_iff.mpr
  constructor
  · exact ne_top_of_le_ne_top (pair_prime hi).ne_top
      (vanishingIdeal_anti_mono (Set.image_mono (pair_subset_sweep V v)))
  intro P Q h
  by_contra! h'
  obtain ⟨p,hp,hP,hQ⟩ := simultaneous hi v P Q h'.1 h'.2
  have he := EAC21.mem_poly_ideal.mp h _ (Set.mem_image_of_mem EAC21.coords hp)
  rw [map_mul] at he
  exact mul_ne_zero hP hQ he

lemma character_nontrivial {B : Set (Fin n → ℂ)} [IsDomain (EAC21.BaseRing B)]
    {W : Set (EAC21.Ambient (Fin n))} (hW : W ⊆ B ×ˢ EAC21.torus (Fin n))
    {m : Fin n → ℤ} (hm : m ≠ 0) {c : ℂ} (h : ∀ p ∈ W, EAC21.charRow m p.2 = c) :
    EAC21.relativeIdeal B W ≠ ⊥ := by
  obtain ⟨a,b,hab⟩ := EAC21.Torus.split_row m
  have he : EAC21.diffRow a b = m := by
    funext i
    have hi := congrFun hab i
    rw [EAC21.Torus.intExp_apply, Pi.add_apply, EAC21.Torus.intExp_apply] at hi
    exact sub_eq_of_eq_add hi
  have hne : b ≠ a := by
    rintro rfl
    apply hm
    rw [← he]
    funext i
    simp [EAC21.diffRow]
  let r := Ideal.Quotient.mk (vanishingIdeal ℂ B) (C c)
  let Q : EAC21.FibreRing B := monomial a 1 - monomial b r
  have hQ : Q ∈ EAC21.relativeIdeal B W := by
    apply EAC21.mem_relativeIdeal.mpr
    intro z w hw
    have htor := (hW hw).2
    have hchar : EAC21.charRow m w = c := h (z.val,w) hw
    rw [← he,EAC21.charRow_diff a b htor,div_eq_iff (EAC21.weight_ne_zero b htor)] at hchar
    unfold Q
    rw [map_sub, EAC21.fibreEval_monomial, EAC21.fibreEval_monomial,
      map_one, one_mul, show EAC21.baseEval z r = c from (EAC21.baseEval_mk z _).trans (eval_C _),
      hchar, sub_self]
  intro hbot
  rw [hbot, Ideal.mem_bot] at hQ
  unfold Q at hQ
  rw [sub_eq_zero, monomial_eq_monomial_iff] at hQ
  exact hQ.elim (fun h => hne h.1.symm) (fun h => one_ne_zero h.1)

lemma sweep_character {m : Fin n → ℤ} {c : ℂ} (hc : ∀ x ∈ V, wpow m (wc x) = c)
    {v : Fin n → ℂ} (hv : dot m v = 0) :
    ∀ p ∈ sweep V v, EAC21.charRow m p.2 = c := by
  rintro _ ⟨z,hz,x,hx,t,rfl⟩
  have ht : EAC21.addRow m (t • v) = 0 := by
    calc
      _ = t * dot m v := by
        simp only [EAC21.addRow, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by rw [hv, mul_zero]
  change EAC21.charRow m (EAC21.expMap (wc x) (t • v)) = c
  rw [EAC21.charRow_expMap, ht, Complex.exp_zero, mul_one]
  exact hc x hx

lemma height_one_minimal {R : Type} [CommRing R] [IsDomain R] {I J : Ideal R}
    [I.IsPrime] [J.IsPrime] (h : J ≤ I) (hn : J ≠ ⊥) (hi : I.height ≤ 1) : J = I := by
  apply h.eq_or_lt.resolve_right
  intro hlt
  have h1 : 1 ≤ J.height := le_trans le_add_self
    (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hn))
  have h2 : 1 + 1 ≤ (1 : ℕ∞) :=
    (add_le_add_left h1 _).trans ((Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hi)
  norm_num at h2

/-- A constant torus character imposes the only relative equation, up
to choosing the component through a given torus point. -/
theorem sweep_subset_pair (hc : IsClosedG V) (hi : IsIrred V) (hd : dim V = n)
    (hb : dimA (zc '' V) = 1) {m : Fin n → ℤ} (hm : m ≠ 0)
    {c : ℂ} (hchar : ∀ x ∈ V, wpow m (wc x) = c) {v : Fin n → ℂ} (hv : dot m v = 0) :
    sweep V v ⊆ pair '' V := by
  have := base_prime hi
  have hs := sweep_subset hc v
  have hp := pair_closed hc
  have hi' := (EAC21.relative_prime_iff hp.1).mpr (pair_prime hi)
  have hj' := (EAC21.relative_prime_iff hs).mpr (sweep_prime hi v)
  have hheight := EAC21.codim_of_curve_dimension hp.1 hi' ((base_dim V).trans hb)
    (by rw [Fintype.card_fin, pair_dim, hd])
  have hle : EAC21.relativeIdeal (base V) (sweep V v) ≤
      EAC21.relativeIdeal (base V) (pair '' V) := by
    intro P hP
    exact EAC21.mem_relativeIdeal.mpr fun z w hzw =>
      EAC21.mem_relativeIdeal.mp hP z w (pair_subset_sweep V v hzw)
  have he := height_one_minimal hle (character_nontrivial hs hm (sweep_character hchar hv)) hheight
  rintro ⟨z,w⟩ hw
  apply (hp.mem_iff_ideal ⟨z,(hs hw).1⟩ (hs hw).2).mpr
  intro P hP
  rw [← he] at hP
  exact EAC21.mem_relativeIdeal.mp hP ⟨z,(hs hw).1⟩ w hw

end Eac3.Curve

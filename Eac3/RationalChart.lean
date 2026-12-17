/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RationalDensity
import Eac3.AnalyticDiv
import Eac3.SheetAlgebra
import Eac3.SheetScale

/-!
# Coordinates near a rational factor

Write the last two additive coordinates as A/s^e and Av/s^e.
Choose a rational direction on the coordinate line outside the
zero set of any factor coprime to the first coordinate.
-/

open MvPolynomial Filter Topology
noncomputable section
namespace Eac3.RationalFactor

def coords (A : ℂ) (e : ℕ) (p : ℂ × ℂ) : Plane :=
  ![A / p.1^e,A * p.2 / p.1^e]

def onSheet (F : MvPolynomial (Fin 3) ℂ) (A : ℂ) (e : ℕ) (q : ℚ)
    (H : ℂ × ℂ → ℂ) : Prop :=
  AnalyticAt ℂ H (0,(q:ℂ)) ∧
    ∀ᶠ p in 𝓝 ((0:ℂ),(q:ℂ)), p.1 ≠ 0 → eval (Fin.cons (H p) (coords A e p)) F = 0

lemma rational_point (Q : MvPolynomial (Fin 3) ℂ) (hn : ¬ X 0 ∣ Q) :
    ∃ A : ℂ, A ≠ 0 ∧ ∃ q : ℚ, eval (Fin.cons 0 ![A,A*q]) Q ≠ 0 := by
  let P := finSuccEquiv ℂ 2 Q
  have hp : P.coeff 0 ≠ 0 := by
    intro h
    apply hn
    apply (map_dvd_iff (finSuccEquiv ℂ 2)).mp
    rw [finSuccEquiv_X_zero,Polynomial.X_dvd_iff]
    exact h
  let R := X (0 : Fin 2) * P.coeff 0
  have hr : R ≠ 0 := mul_ne_zero (X_ne_zero _) hp
  have he : ∃ a b : ℚ, eval ![(a:ℂ),(b:ℂ)] R ≠ 0 := by
    by_contra! h
    apply hr
    apply MvPolynomial.funext_set (fun _ => Set.range (fun q : ℚ => (q:ℂ)))
      (fun _ => Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ)))
    intro y hy
    obtain ⟨a,ha⟩ := hy 0 trivial
    obtain ⟨b,hb⟩ := hy 1 trivial
    have hy' : ![(a:ℂ),(b:ℂ)] = y := by funext i; fin_cases i <;> assumption
    rw [map_zero,← hy']
    exact h _ _
  obtain ⟨a,b,hab⟩ := he
  rw [show R = _ from rfl,map_mul,eval_X,mul_ne_zero_iff] at hab
  have ha : (a:ℂ) ≠ 0 := hab.1
  refine ⟨a,ha,b/a,?_⟩
  rw [Rat.cast_div,mul_div_cancel₀ _ ha,← Sheet.eval_first,← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_map]
  exact hab.2

end Eac3.RationalFactor

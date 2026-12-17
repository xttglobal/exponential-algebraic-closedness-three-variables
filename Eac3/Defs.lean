/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Definitions: exponential points, free, rotund, the invariant h

Points of `Cⁿ × Cⁿ` are functions `Fin n ⊕ Fin n → ℂ`; `Sum.inl i` is the additive coordinate `z_i`,
`Sum.inr i` the multiplicative coordinate `w_i`. `Gⁿ = Cⁿ × (C*)ⁿ` is the open subset `torus n` where every
`w_i ≠ 0`.

* A subset `V ⊆ Gⁿ` is Zariski closed in `Gⁿ` (`IsClosedG`) iff `V = Gⁿ ∩ Z(I(V))`, where `I(V)` is the ideal of
  polynomials in `ℂ[z, w]` vanishing on `V` (mathlib's `MvPolynomial.vanishingIdeal`). This is the same as
  `V = Gⁿ ∩ Z(S)` for some set of polynomials `S`, since such an `S` is contained in `I(V)`.
* `V` is irreducible (`IsIrred`) iff it is non-empty and `I(V)` is prime: the standard criterion
  (a closed set is irreducible iff its ideal is prime).
* `dim S` for any subset `S ⊆ Cⁿ × Cⁿ` is the Krull dimension (mathlib's `ringKrullDim`) of the coordinate ring
  `ℂ[z, w] / I(S)` of its Zariski closure. This is the standard dimension of an affine algebraic set, and the
  dimension of a set is that of its closure.
-/

open MvPolynomial

namespace Eac3

/-- Points of `Cⁿ × Cⁿ`. -/
abbrev Pt (n : ℕ) := Fin n ⊕ Fin n → ℂ
/-- Polynomials in the coordinates `z, w` of `Cⁿ × Cⁿ`. -/
abbrev Poly (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℂ

/-- The additive coordinates `z`. -/
def zc {n : ℕ} (x : Pt n) : Fin n → ℂ := fun i => x (Sum.inl i)
/-- The multiplicative coordinates `w`. -/
def wc {n : ℕ} (x : Pt n) : Fin n → ℂ := fun i => x (Sum.inr i)
/-- The point `(z, w)`. -/
def mk {n : ℕ} (z w : Fin n → ℂ) : Pt n := Sum.elim z w

/-- `Gⁿ = Cⁿ × (C*)ⁿ`. -/
def torus (n : ℕ) : Set (Pt n) := {x | ∀ i, wc x i ≠ 0}

/-- The ideal of polynomials vanishing on `S`. -/
noncomputable def Iv {n : ℕ} (S : Set (Pt n)) : Ideal (Poly n) := vanishingIdeal ℂ S

/-- Zariski closed in `Gⁿ`. -/
def IsClosedG {n : ℕ} (V : Set (Pt n)) : Prop :=
  V ⊆ torus n ∧ ∀ x ∈ torus n, (∀ f ∈ Iv V, eval x f = 0) → x ∈ V

/-- Irreducible: non-empty with prime ideal. -/
def IsIrred {n : ℕ} (V : Set (Pt n)) : Prop := V.Nonempty ∧ (Iv V).IsPrime

/-- Dimension of (the Zariski closure of) a subset: Krull dimension of its coordinate ring. -/
noncomputable def dim {n : ℕ} (S : Set (Pt n)) : WithBot ℕ∞ := ringKrullDim (Poly n ⧸ Iv S)

/-- Dimension of (the Zariski closure of) a subset of `Cᵏ`. -/
noncomputable def dimA {k : ℕ} (S : Set (Fin k → ℂ)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Fin k) ℂ ⧸ vanishingIdeal ℂ S)

/-- The character `w^m = ∏ w_i^{m_i}`. -/
noncomputable def wpow {n : ℕ} (m : Fin n → ℤ) (w : Fin n → ℂ) : ℂ := ∏ i, w i ^ m i

/-- `m · z`. -/
noncomputable def dot {n : ℕ} (m : Fin n → ℤ) (z : Fin n → ℂ) : ℂ := ∑ i, (m i : ℂ) * z i

/-- `(e^{z_1}, …, e^{z_n})`. -/
noncomputable def cexp {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => Complex.exp (z i)

/-- `(z, e^z) ∈ V`: `z` gives an exponential point of `V`. -/
def ExpPt {n : ℕ} (V : Set (Pt n)) (z : Fin n → ℂ) : Prop := mk z (cexp z) ∈ V

/-- `V` has infinitely many exponential points (distinct exponential points have distinct `z`). -/
def InfExp {n : ℕ} (V : Set (Pt n)) : Prop := {z | ExpPt V z}.Infinite

/-- Additively free: `π₁(V)` lies in no hyperplane `m · z = c`, `m ∈ ℤⁿ \ 0`. -/
def AddFree {n : ℕ} (V : Set (Pt n)) : Prop :=
  ∀ m : Fin n → ℤ, m ≠ 0 → ∀ c : ℂ, ¬ ∀ x ∈ V, dot m (zc x) = c

/-- Multiplicatively free: `π₂(V)` lies in no coset `w^m = c`, `m ∈ ℤⁿ \ 0`, `c ∈ C*`. -/
def MulFree {n : ℕ} (V : Set (Pt n)) : Prop :=
  ∀ m : Fin n → ℤ, m ≠ 0 → ∀ c : ℂ, c ≠ 0 → ¬ ∀ x ∈ V, wpow m (wc x) = c

def Free {n : ℕ} (V : Set (Pt n)) : Prop := AddFree V ∧ MulFree V

/-- `M · (z, w) = (M z, w^M)`, `(w^M)_i = ∏_j w_j^{M_ij}`. -/
noncomputable def act {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (x : Pt n) : Pt n :=
  mk (fun i => dot (M i) (zc x)) (fun i => wpow (M i) (wc x))

/-- Rank of an integer matrix (over `ℚ`). -/
noncomputable def rk {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℕ := (M.map (Int.cast : ℤ → ℚ)).rank

/-- Rotund: `dim M · V ≥ rk M` for every `M ∈ Matₙ(ℤ)`. -/
def Rotund {n : ℕ} (V : Set (Pt n)) : Prop :=
  ∀ M : Matrix (Fin n) (Fin n) ℤ, ((rk M : ℕ∞) : WithBot ℕ∞) ≤ dim (act M '' V)

/-- An arbitrary set containing a closed irreducible free rotund subvariety.
For closed sets this is equivalent to having a free rotund irreducible component. -/
def FreeRotund {n : ℕ} (V : Set (Pt n)) : Prop :=
  ∃ W ⊆ V, IsClosedG W ∧ IsIrred W ∧ Free W ∧ Rotund W

/-! ### Surfaces in `C³`, top forms -/

/-- The top form of `F`: its homogeneous part of top degree. -/
noncomputable def topForm {k : ℕ} (F : MvPolynomial (Fin k) ℂ) : MvPolynomial (Fin k) ℂ :=
  homogeneousComponent F.totalDegree F

/-- The linear form `m · ξ`. -/
noncomputable def linForm {k : ℕ} (m : Fin k → ℤ) : MvPolynomial (Fin k) ℂ := ∑ i, C (m i : ℂ) * X i

/-- `m` is primitive. -/
def Primitive {k : ℕ} (m : Fin k → ℤ) : Prop := ∀ d : ℤ, (∀ i, d ∣ m i) → IsUnit d

/-- `π₁(V)` is Zariski dense in the hypersurface `{F = 0}`, `F` irreducible: `I(π₁ V) = (F)`. -/
def DenseIn {n : ℕ} (V : Set (Pt n)) (F : MvPolynomial (Fin n) ℂ) : Prop :=
  Irreducible F ∧ vanishingIdeal ℂ (zc '' V) = Ideal.span {F}

/-- The zero set of `F`. -/
def Zer {k : ℕ} (F : MvPolynomial (Fin k) ℂ) : Set (Fin k → ℂ) := {z | eval z F = 0}

/-- `X = {F = 0}` lies in no hyperplane `m · z = c`. -/
def H2m {k : ℕ} (F : MvPolynomial (Fin k) ℂ) (m : Fin k → ℤ) : Prop := ∀ c : ℂ, ¬ ∀ z ∈ Zer F, dot m z = c

/-! ### The function field, `M_V` and `h` -/

section FunctionField

variable {n : ℕ} (V : Set (Pt n)) [(Iv V).IsPrime]

/-- Polynomial coordinate ring of the affine closure of `V`. -/
abbrev Rg := Poly n ⧸ Iv V
/-- The function field `ℂ(V)`. -/
abbrev FF := FractionRing (Rg V)

noncomputable def zF (i : Fin n) : FF V := algebraMap (Rg V) (FF V) (Ideal.Quotient.mk _ (X (Sum.inl i)))
noncomputable def wF (i : Fin n) : FF V := algebraMap (Rg V) (FF V) (Ideal.Quotient.mk _ (X (Sum.inr i)))

/-- `K = ℂ(X)` inside `ℂ(V)`: the subfield generated by the additive coordinates, `X` the closure of `π₁(V)`. -/
noncomputable def Kf : IntermediateField ℂ (FF V) := IntermediateField.adjoin ℂ (Set.range (zF V))

/-- `L` = the algebraic closure of `K` in `ℂ(V)`. -/
noncomputable def Lf : IntermediateField (Kf V) (FF V) := algebraicClosure (Kf V) (FF V)

/-- The character `w^m` as an element of `ℂ(V)`. -/
noncomputable def wpowF (m : Fin n → ℤ) : FF V := ∏ i, wF V i ^ m i

/-- `M_V = {m ∈ ℤⁿ : w^m|_V ∈ L}`. -/
def MV : Set (Fin n → ℤ) := {m | wpowF V m ∈ Lf V}

/-- `h = n − rank M_V`. -/
noncomputable def hV : ℕ := n - Module.finrank ℤ (Submodule.span ℤ (MV V))

end FunctionField

end Eac3

/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.Field
import Eac3.Transport
import Eac3.ReductionR
import Eac3.Quotient

/-! # Statements of the dimension reductions and projection cases -/

open MvPolynomial

namespace Eac3

lemma primitive_ne_zero {k : ℕ} {m : Fin k → ℤ} (hm : Primitive m) : m ≠ 0 := by
  rintro rfl
  have := hm 2 (fun _ => dvd_zero 2)
  rw [Int.isUnit_iff] at this
  omega

/-- A free rotund threefold. -/
structure HypV (V : Set (Pt 3)) : Prop where
  closed : IsClosedG V
  irred : IsIrred V
  free : Free V
  rotund : Rotund V
  dim3 : dim V = 3

/-! ## Exponential points -/

/-- With dominant additive projection, infinitely many solutions avoid any nonzero polynomial in the additive coordinates. -/
def DominantAvoidance (n : ℕ) : Prop :=
  ∀ V : Set (Pt n), IsClosedG V → IsIrred V → dim V = (n : WithBot ℕ∞) →
    vanishingIdeal ℂ (zc '' V) = ⊥ →
    ∀ R : MvPolynomial (Fin n) ℂ, R ≠ 0 → {z | ExpPt V z ∧ eval z R ≠ 0}.Infinite

/-- The curve projection case of Mantova and Masser in dimension three. -/
def MantovaMasser : Prop :=
  ∀ V : Set (Pt 3), IsClosedG V → IsIrred V → dim V = 3 → AddFree V → dimA (zc '' V) = 1 → InfExp V

/-- The surface projection case with trivial character lattice. -/
def TrivialLatticeCase : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hI : IsIrred V),
    IsClosedG V → Free V → Rotund V → dim V = 3 → DenseIn V F →
    (∀ m : Fin 3 → ℤ, m ≠ 0 → H2m F m) → (∀ m ∈ Mv V hI, m = 0) → InfExp V

/-- A factor of the top form distinct from the line of the character generator. -/
def OtherFactorCase : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hI : IsIrred V) (m₁ : Fin 3 → ℤ),
    IsClosedG V → Free V → Rotund V → dim V = 3 → DenseIn V F →
    (∀ m : Fin 3 → ℤ, m ≠ 0 → H2m F m) → Primitive m₁ →
    (∀ m, m ∈ Mv V hI ↔ ∃ t : ℤ, m = t • m₁) →
    (∃ q, Irreducible q ∧ q ∣ topForm F ∧ ¬ Associated q (linForm m₁)) →
    InfExp V

/-- The top form is a power of the linear form of the algebraic character. -/
def TheoremT : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ) (hI : IsIrred V) (c : ℂ) (k : ℕ),
    IsClosedG V → Free V → Rotund V → dim V = 3 → DenseIn V F →
    c ≠ 0 → 2 ≤ k → topForm F = C c * X 0 ^ k →
    (∀ m, m ∈ Mv V hI ↔ ∃ t : ℤ, m = t • (Pi.single 0 1 : Fin 3 → ℤ)) →
    InfExp V

/-- The two-coordinate curve case of EAC21, with avoidance of a proper closed subset. -/
def E2Full : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℂ, CurveOK G →
    ∀ S Cs : Set (Pt 2), IsClosedG S → IsIrred S → dim S = 2 → DenseIn S G → MulFree S →
    IsClosedG Cs → Cs ⊆ S → dim Cs ≤ 1 →
    {z | ExpPt S z ∧ mk z (cexp z) ∉ Cs}.Infinite

/-! ## Dimension and changes of coordinates -/

/-- The additive projection is dense, lies over a hypersurface or has dimension at most one. -/
def ProjPrimeCases : Prop :=
  ∀ J : Ideal (MvPolynomial (Fin 3) ℂ), J.IsPrime →
    J = ⊥ ∨ (∃ F, Irreducible F ∧ J = Ideal.span {F}) ∨ ringKrullDim (MvPolynomial (Fin 3) ℂ ⧸ J) ≤ 1

/-- At least one character is transcendental over the function field of the surface. -/
def DimNotAlg3 : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ), HypV V → DenseIn V F → ∀ hI : IsIrred V,
    ¬ ∀ i, @wpowF 3 V hI.2 (Pi.single i 1) ∈ @Lf 3 V hI.2

/-- A change of basis makes the first two characters algebraic. -/
def NormalForm1 : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ), HypV V → DenseIn V F → ∀ hI : IsIrred V, hv V hI = 1 →
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧ ∃ F' : MvPolynomial (Fin 3) ℂ,
      IsClosedG (act A '' V) ∧ ∃ hI' : IsIrred (act A '' V), dim (act A '' V) = 3 ∧
      DenseIn (act A '' V) F' ∧
      Pi.single 0 1 ∈ Mv (act A '' V) hI' ∧ Pi.single 1 1 ∈ Mv (act A '' V) hI'

/-- A change of basis makes the generator the first character and carries its power to the corresponding pure power. -/
def NormalFormT : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ), HypV V → DenseIn V F → ∀ (hI : IsIrred V) (m₁ : Fin 3 → ℤ)
    (c : ℂ) (k : ℕ), Primitive m₁ → (∀ m, m ∈ Mv V hI ↔ ∃ t : ℤ, m = t • m₁) →
    topForm F = C c * linForm m₁ ^ k →
    ∃ A B : Matrix (Fin 3) (Fin 3) ℤ, B * A = 1 ∧ ∃ F' : MvPolynomial (Fin 3) ℂ,
      IsClosedG (act A '' V) ∧ ∃ hI' : IsIrred (act A '' V), dim (act A '' V) = 3 ∧
      DenseIn (act A '' V) F' ∧ topForm F' = C c * X 0 ^ k ∧
      ∀ m, m ∈ Mv (act A '' V) hI' ↔ ∃ t : ℤ, m = t • (Pi.single 0 1 : Fin 3 → ℤ)

/-- The third torus coordinate varies freely when the first two are algebraic. -/
def HInvariance3 : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ), HypV V → DenseIn V F → ∀ hI : IsIrred V,
    Pi.single 0 1 ∈ Mv V hI → Pi.single 1 1 ∈ Mv V hI → HInv V

/-- The two-coordinate image contains an open subset of its closure, a surface. -/
def QuotientSurface3 : Prop :=
  ∀ (V : Set (Pt 3)) (F : MvPolynomial (Fin 3) ℂ), HypV V → DenseIn V F → ∀ hI : IsIrred V,
    Pi.single 0 1 ∈ Mv V hI → Pi.single 1 1 ∈ Mv V hI → HInv V →
    dim (closG (proj '' V)) = 2 ∧
    ∃ Cs : Set (Pt 2), IsClosedG Cs ∧ Cs ⊆ closG (proj '' V) ∧ dim Cs ≤ 1 ∧
      closG (proj '' V) \ Cs ⊆ proj '' V ∧
      (vanishingIdeal ℂ (zc '' closG (proj '' V)) = ⊥ ∨
        ∃ G : MvPolynomial (Fin 2) ℂ, CurveOK G ∧ DenseIn (closG (proj '' V)) G)

/-- A set of dimension at most one cannot project densely to the additive plane. -/
def DimProjLe : Prop :=
  ∀ Cs : Set (Pt 2), dim Cs ≤ 1 → vanishingIdeal ℂ (zc '' Cs) ≠ ⊥

end Eac3

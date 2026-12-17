/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.InertConnected
import Eac3.SheetAlgebra

/-!
# Polynomials in t with polynomial coefficients in x
-/

open MvPolynomial
noncomputable section
namespace Eac3.Inert

abbrev XPoly := MvPolynomial (Fin 1) ℂ
abbrev TPoly := Polynomial XPoly

def expandT : XTPoly ≃ₐ[ℂ] TPoly :=
  (renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).trans (finSuccEquiv ℂ 1)

def evalT (x : ℂ) : TPoly →+* ℂ := Polynomial.eval₂RingHom (eval ![x]) (Complex.exp x)

lemma eval_expandT (P : XTPoly) (x t : ℂ) :
    ((expandT P).map (eval ![x])).eval t = eval ![x,t] P := by
  change ((finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)).map (eval ![x])).eval t = _
  rw [Sheet.eval_first,eval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

lemma evalT_eq (P : TPoly) (x : ℂ) :
    evalT x P = (P.map (eval ![x])).eval (Complex.exp x) := by rw [Polynomial.eval_map]; rfl

lemma evalT_expandT (P : XTPoly) (x : ℂ) : evalT x (expandT P) = eval (expPair x) P := by
  rw [evalT_eq,eval_expandT]
  rfl

def xEmbed : XPoly →ₐ[ℂ] XTPoly := rename (fun _ => 0)

set_option maxHeartbeats 750000 in
lemma expandT_xEmbed (a : XPoly) : expandT (xEmbed a) = Polynomial.C a := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    change finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1) (rename (fun _ : Fin 1 => 0) (C c))) = _
    simp [finSuccEquiv_apply]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    apply congrArg (fun y => Polynomial.C p * y)
    fin_cases i
    change finSuccEquiv ℂ 1 (rename (Equiv.swap (0 : Fin 2) 1)
      (rename (fun _ : Fin 1 => 0) (X 0))) = _
    simp only [rename_X,Equiv.swap_apply_left]
    exact finSuccEquiv_X_succ (R := ℂ) (n := 1) (j := 0)

end Eac3.Inert

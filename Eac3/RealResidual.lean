/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Eac3.RealShift

/-!
# Bounds on the remaining scalar equation

The norm estimate uses variation of the logarithmic section. Its real
part needs only variation in the transverse variables, because the
tangent slope is real and period corrections are purely imaginary.
-/

open Set Metric

noncomputable section
namespace Eac3.RealCase

lemma residual_norm {g : Fin 2 → ℝ} {y b d : YSpace} {w w' : ZSpace} {l l₀ p : ℂ}
    {ε D β : ℝ} (hε : 0 ≤ ε) (hy : y ∈ ball b D)
    (ht : y = b + d + (Fin.tail w' - Fin.tail w))
    (hs : ‖l - l₀ - slopeValue g (y-b)‖ ≤ ε*‖y-b‖)
    (h0 : ‖l₀ + slopeValue g d - w 0 - p‖ < β) :
    ‖l - w' 0 - p‖ ≤ β + ε*D + (slopeNorm g + 1)*‖w' - w‖ := by
  have hu : y - b - d = Fin.tail w' - Fin.tail w := by rw [ht]; abel
  have h1 : ‖slopeValue g (y-b-d)‖ ≤ slopeNorm g * ‖w'-w‖ :=
    (slopeValue_norm g _).trans (mul_le_mul_of_nonneg_left
      (hu ▸ tail_lip w' w) (slopeNorm_nonneg g))
  have h2 : ‖(w'-w) 0‖ ≤ ‖w'-w‖ := norm_le_pi_norm _ _
  have h3 : ‖l - l₀ - slopeValue g (y-b)‖ ≤ ε * D :=
    hs.trans (mul_le_mul_of_nonneg_left (by simpa [mem_ball,dist_eq_norm] using (mem_ball.mp hy).le) hε)
  rw [show l - w' 0 - p = ((l₀ + slopeValue g d - w 0 - p) +
      (l - l₀ - slopeValue g (y-b))) + (slopeValue g (y-b-d) - (w'-w) 0) by
    rw [slopeValue_sub g (y-b) d,Pi.sub_apply]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h0.le h3))
    ((norm_sub_le _ _).trans ?_))
  rw [add_mul,one_mul]
  exact add_le_add h1 h2

lemma residual_re {g : Fin 2 → ℝ} {a y d : YSpace} {w w' v : ZSpace} {l l' p : ℂ}
    {ε D : ℝ} (hε : 0 ≤ ε) (ha : ∀ i, (a i).re = 0) (hd : ∀ i, (d i).re = 0)
    (hp : p.re = 0) (hy : y ∈ ball (centre a w) D) (hv : centre a v ∈ ball (centre a w) D)
    (ht : y = centre a w + d + (Fin.tail w' - Fin.tail w))
    (hs : ‖l - l' - slopeValue g (y - centre a v)‖ ≤ ε*‖y - centre a v‖)
    (hw : ‖w'-v‖ ≤ ε) :
    |(l - w' 0 - p).re - (l'.re - (v 0).re)| ≤ ε * (2 * D) + slopeNorm g * ε + ε := by
  have h1 (i : Fin 2) : |((y - centre a v) i).re| ≤ ε := by
    have he : ((y - centre a v) i).re = ((w'-v) i.succ).re := by
      simp only [ht,Pi.sub_apply,Pi.add_apply,Complex.add_re,Complex.sub_re,hd,centre_re ha,
        Fin.tail]
      ring
    rw [he]
    exact (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ _).trans hw)
  have h2 : ‖y-centre a v‖ ≤ 2 * D := by
    rw [← dist_eq_norm]
    rw [mem_ball] at hy hv
    linarith [dist_triangle_right y (centre a v) (centre a w)]
  have h3 := (Complex.abs_re_le_norm _).trans (hs.trans (mul_le_mul_of_nonneg_left h2 hε))
  have h4 : |((w'-v) 0).re| ≤ ε :=
    (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm _ _).trans hw)
  rw [show (l - w' 0 - p).re - (l'.re - (v 0).re) =
    ((l - l' - slopeValue g (y - centre a v)).re + (slopeValue g (y - centre a v)).re)
      - ((w'-v) 0).re by simp only [Pi.sub_apply,Complex.sub_re,hp]; ring]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add h3 (slopeValue_re_bound _ _ h1))) h4)

end Eac3.RealCase

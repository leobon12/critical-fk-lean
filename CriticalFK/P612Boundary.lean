import CriticalFK.P612Marks
import CriticalFK.P285Bead
import Mathlib.Topology.Order.IntermediateValue

/-! P612: the ordered boundary map of an outside match. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41

theorem real_outside {K : Set ℂ} (hK : K ⊆ H) (x : ℝ) :
    (x : ℂ) ∈ closedH \ K := by
  refine ⟨by show 0 ≤ (x : ℂ).im; simp, ?_⟩
  intro hx
  have := hK hx
  exact (lt_irrefl (0 : ℝ)) (show 0 < (x : ℂ).im from this)

variable {h h' : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
variable (M : OutsideMatch h h' K K' φ) (Hh : S49.FineLengths h)
  (Hh' : S49.FineLengths h') (hK : K ⊆ H) (hK' : K' ⊆ H)

include M Hh Hh' hK in
theorem real_image (x : ℝ) : φ (x : ℂ) = ((φ (x : ℂ)).re : ℂ) := by
  refine Complex.ext (by simp) ?_
  simpa using P439.map_real M (fine_of_fineLengths Hh) (fine_of_fineLengths Hh')
    (real_outside hK x) (Complex.ofReal_im x)

include M Hh Hh' hK in
theorem boundary_strictMono : StrictMono (fun x : ℝ => (φ (x : ℂ)).re) := by
  have hc : Continuous (fun x : ℝ => (φ (x : ℂ)).re) :=
    Complex.continuous_re.comp (M.cont.comp_continuous Complex.continuous_ofReal
      (real_outside hK))
  have hi : Function.Injective (fun x : ℝ => (φ (x : ℂ)).re) := by
    intro x y he
    apply Complex.ofReal_injective
    apply M.bij.injOn (real_outside hK x) (real_outside hK y)
    rw [real_image M Hh Hh' hK x, real_image M Hh Hh' hK y]
    exact congrArg (fun t : ℝ => (t : ℂ)) he
  rcases hc.strictMono_of_inj hi with hm | hm
  · exact hm
  · have hz := P439.map_zero' M (fine_of_fineLengths Hh)
      (fine_of_fineLengths Hh') (real_outside hK 0).2
    obtain ⟨y, hy, he, -⟩ := M.length .right 1 one_pos
      (by simpa only [Side.sign, one_mul] using (real_outside hK 1).2)
    simp only [Side.sign, one_mul, Complex.ofReal_one] at he
    have h10 := hm (show (0 : ℝ) < 1 by norm_num)
    simp only [Complex.ofReal_zero, Complex.ofReal_one, hz, he,
      Complex.ofReal_re, Complex.zero_re] at h10
    exact (hy.not_gt h10).elim

include M Hh Hh' hK hK' in
theorem boundary_surjective : Function.Surjective (fun x : ℝ => (φ (x : ℂ)).re) := by
  intro y
  let ψ := P439.back K φ
  have hm := P439.back_mem M (real_outside hK' y)
  have hr := P439.map_real (P439.symm M (fine_of_fineLengths Hh)
    (fine_of_fineLengths Hh')) (fine_of_fineLengths Hh') (fine_of_fineLengths Hh)
      (real_outside hK' y) (Complex.ofReal_im y)
  refine ⟨(ψ y).re, ?_⟩
  have he : ((ψ y).re : ℂ) = ψ y := Complex.ext rfl (by simpa using hr.symm)
  change (φ (((ψ y).re : ℝ) : ℂ)).re = y
  rw [he]
  exact congrArg Complex.re hm.2

def boundaryIso : ℝ ≃o ℝ :=
  (boundary_strictMono M Hh Hh' hK).orderIsoOfSurjective _
    (boundary_surjective M Hh Hh' hK hK')

theorem boundaryIso_apply (x : ℝ) : boundaryIso M Hh Hh' hK hK' x = (φ (x : ℂ)).re := rfl

theorem boundaryIso_zero : boundaryIso M Hh Hh' hK hK' 0 = 0 := by
  change (φ ((0 : ℝ) : ℂ)).re = 0
  rw [Complex.ofReal_zero, P439.map_zero' M (fine_of_fineLengths Hh)
    (fine_of_fineLengths Hh') (real_outside hK 0).2]
  rfl

end CriticalFK.P612

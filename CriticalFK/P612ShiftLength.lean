import CriticalFK.P612Length

/-! P612: boundary length after moving an opening mark. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41

def shiftedBoundary (F : ℝ ≃o ℝ) (c d : ℝ) : ℝ ≃o ℝ :=
  (OrderIso.addRight c).trans (F.trans (OrderIso.addRight (-d)))

theorem shiftedBoundary_apply (F : ℝ ≃o ℝ) (c d x : ℝ) :
    shiftedBoundary F c d x = F (x + c) - d := rfl

theorem shifted_length_transport {μ μ' ν ν' : Measure ℝ} (F : ℝ ≃o ℝ) (c d : ℝ)
    (hF : μ.map F = ν) (hc : μ'.map (fun x => x + c) = μ)
    (hd : ν'.map (fun x => x + d) = ν) : μ'.map (shiftedBoundary F c d) = ν' := by
  have hFm : Measurable F := F.monotone.measurable
  have mc : Measurable (fun x : ℝ => x + c) := by fun_prop
  have md : Measurable (fun x : ℝ => x + d) := by fun_prop
  have mn : Measurable (fun x : ℝ => x - d) := by fun_prop
  calc
    μ'.map (shiftedBoundary F c d) =
        ((μ'.map (fun x => x + c)).map F).map (fun x => x - d) := by
      rw [Measure.map_map mn hFm, Measure.map_map (mn.comp hFm) mc]
      rfl
    _ = (ν'.map (fun x => x + d)).map (fun x => x - d) := by rw [hc, hF, hd]
    _ = ν' := by
      rw [Measure.map_map mn md]
      simp only [Function.comp_def, add_sub_cancel_right, Measure.map_id']

theorem moved_start_length_transport {h k h' k' : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (Hh : S49.FineLengths h) (Hk : S49.FineLengths k)
    (hK : K ⊆ H) (hK' : K' ⊆ H) {s : Side} {b : ℝ}
    (Sh : S49.SeenMoved false s b h h') (Sk : S49.SeenMoved false s b k k') :
    (lenM 2 h').map (shiftedBoundary (boundaryIso M Hh Hk hK hK')
      (pointAt 2 s b h) (pointAt 2 s b k)) = lenM 2 k' := by
  apply shifted_length_transport _ _ _ (boundary_length_transport M Hh Hk hK hK')
  · exact Sh.2
  · exact Sk.2

theorem shiftedBoundary_zero {h k : HField} {K K' : Set ℂ} {φ : ℂ → ℂ}
    (M : OutsideMatch h k K K' φ) (Hh : S49.FineLengths h) (Hk : S49.FineLengths k)
    (hK : K ⊆ H) (hK' : K' ⊆ H) {s : Side} {b : ℝ}
    (hb : 0 < b) (hbl : ENNReal.ofReal b < len 2 s h) :
    shiftedBoundary (boundaryIso M Hh Hk hK hK') (pointAt 2 s b h) (pointAt 2 s b k) 0 = 0 := by
  rw [shiftedBoundary_apply, zero_add, boundaryIso_apply]
  rw [pointAt_corresponds Hh Hk M hK s hb hbl, Complex.ofReal_re, sub_self]

end CriticalFK.P612

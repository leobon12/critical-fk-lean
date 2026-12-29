import CriticalFK.P466Rec
import CriticalFK.P466Two
import CriticalFK.P466FillRest
import CriticalFK.P466Setup
import CriticalFK.P466PastDet
import IGBlueprint.Lib.N43_1FinPre

/-!
# The field of the disk from the field of the half-plane

`back c x y` is the inverse of `chordField c x y`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10 P25
open S07 (SignedRecord signedStopPast geometricMarks)
open S05 (parentTrace)
open P110 (Mo Mi)
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal

variable {c : ℝ} {x y : ℂ}

theorem in_ball {p q : ℂ} (h : GoodMarks p q) {v : ℂ} (hv : v ∈ points dWin) : v ≠ q := by
  rintro rfl
  rw [ptsD] at hv
  exact (mem_ball_zero_iff.1 hv).ne h.2.1

theorem mi_im_pos {p q : ℂ} (h : GoodMarks p q) {v : ℂ} (hv : v ∈ points dWin) : 0 < (Mi p (P101.mid p q) v).im := by
  rw [ptsD] at hv
  exact P110.mi_im h.1 (P101.mid_norm _ _) (P101.mid_im h.1 h.2.1 h.2.2) (mem_ball_zero_iff.1 hv)

theorem mo_bij (hd : GoodMarks x y) : IsConformalBijection (Mo x (P101.mid x y)) (points hWin) (points dWin) :=
  ⟨(mo_conf hd).diff, (mo_conf hd).maps, (mo_conf hd).inj, fun v hv => ⟨Mi x (P101.mid x y) v, mi_im_pos hd hv, mi_back hd (in_ball hd hv)⟩⟩

theorem mi_bij (hd : GoodMarks x y) : IsConformalBijection (Mi x (P101.mid x y)) (points dWin) (points hWin) := by
  have h := mo_bij hd
  refine ⟨fun v hv => ?_, fun v hv => mi_im_pos hd hv, fun v hv w hw e => ?_, fun z hz => ⟨Mo x (P101.mid x y) z, h.2.mapsTo hz, mi_mo hd (le_of_lt hz)⟩⟩
  · unfold Mi
    have hv' := in_ball hd hv
    refine (DifferentiableAt.div (by fun_prop) (by fun_prop) ?_).differentiableWithinAt
    show v - x * P101.mid x y ^ 2 ≠ 0
    rw [P101.mid_sq hd.1 hd.2.1]; exact sub_ne_zero.2 hv'
  · rw [← mi_back hd (in_ball hd hv), ← mi_back hd (in_ball hd hw), e]

/-- The field in the disk. -/
def back (c : ℝ) (x y : ℂ) (h : HField) : Fld dWin := pullAdd dWin (Mi x (P101.mid x y)) (fun _ => c) h

theorem pull_inv {U V : Window} {f g : ℂ → ℂ} (hf : IsConformalBijection f (points V) (points U)) (hg : IsConformalBijection g (points U) (points V))
    (h : ∀ z ∈ points V, g (f z) = z) (b : ℝ) (T : Fld V) : pullAdd V f (fun _ => -b) (pullAdd U g (fun _ => b) T) = T := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [pullAdd_conf hf, pullAdd_conf hg]
  have e : confPushTest hg (confPushTest hf φ) = φ := test_ext fun u => by
    rw [integral_mul_confPushTest hg _ u, integral_mul_confPushTest hf _ fun x => u (g x)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : z ∈ points V
    · show u (g (f z)) * φ z = _; rw [h z hz]
    · have hz0 : φ z = 0 := φ.zero_on_compl hz
      show u (g (f z)) * φ z = u z * φ z; rw [hz0]; ring
  have h2 := integral_mul_confPushTest hf φ fun _ => b
  rw [e, h2]
  simp only [neg_mul, integral_neg]; ring

theorem chord_back (c : ℝ) (hd : GoodMarks x y) (h : HField) : chordField c x y (back c x y h) = h := by
  rw [chord_eq c hd]
  exact pull_inv (mo_bij hd) (mi_bij hd) (fun z hz => mi_mo hd (le_of_lt hz)) c h

theorem back_chord (c : ℝ) (hd : GoodMarks x y) (J : Fld dWin) : back c x y (chordField c x y J) = J := by
  rw [chord_eq c hd]
  have h := pull_inv (mi_bij hd) (mo_bij hd) (fun z hz => mi_back hd (in_ball hd hz)) (-c) J
  rw [neg_neg] at h
  exact h

theorem back_meas (hd : GoodMarks x y) : Measurable (back c x y) :=
  P213.measurable_pullAdd (mi_bij hd).1 (mi_bij hd).2.injOn (mi_bij hd).2.mapsTo continuousOn_const

theorem fieldH_back (hd : GoodMarks x y) (h : HField) : fieldH (mo_bij hd) c (back c x y h) = h := by
  rw [fieldH_pull, ← chord_eq c hd, chord_back c hd]

theorem back_law (hT : Q13_transport) (hd : GoodMarks x y) : zeroLaw.map (back c x y) = levelLaw c := by
  rw [show zeroLaw = _ from (hT.2.1 c x y hd).2.symm, Measure.map_map (back_meas hd) (hT.2.1 c x y hd).1]
  rw [show back c x y ∘ chordField c x y = id from funext fun J => back_chord c hd J, Measure.map_id]

/-- The rest does not contain a completed loop. -/
theorem rest_label (hd : GoodMarks x y) {g : S05.Geometry} (hg : P106.Gen g) {t : ℝ≥0} {A : Layer} {n : ℕ}
    (hA : LabelRule c x y g t A n) (hn : points (cell dWin A n) = S05.targetComponent (geometricMarks x y) g t) : A.label n = c := by
  refine hA.2 ?_
  rintro ⟨j, a, b, hj, -, h2⟩
  obtain ⟨q1, q2, -⟩ := rest_marks hd hg t
  have k1 : y ∈ closure (S05.targetComponent (geometricMarks x y) g t) := by
    rw [← (rest_cht hd hg t).img]
    exact ⟨_, mem_closedBall_zero_iff.2 (le_of_eq q1.2.1), q2⟩
  have k2 : y ∉ S05.targetComponent (geometricMarks x y) g t := fun h => by
    exact (mem_ball_zero_iff.1 (rest_sub hd hg t h)).ne hd.2.1
  have k3 : y ∈ frontier (points (cell dWin A n)) := by
    rw [hn]; exact ⟨k1, fun h => k2 (interior_subset h)⟩
  rw [h2] at k3
  obtain ⟨r, -, hr⟩ := k3
  exact P112.trace_ne (d := geometricMarks x y) hd hg.tame r hr

end CriticalFK.P466

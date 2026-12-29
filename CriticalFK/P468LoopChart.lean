import CriticalFK.P468InfiniteCoupling
import CriticalFK.S10ChecksChart
import CriticalFK.P38BoundaryHeight
import CriticalFK.P201Loops

/-! The fixed disk chart used in the definition of the signed CLE. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 S44

def loopHalfChart : SphereMap := S10.discChord (-1) 1

def loopCoord : ℂ → ℂ := localCoord loopHalfChart

theorem loopHalfChart_cont : Continuous loopHalfChart :=
  S10.Chord.continuous_discChord (by simp) (by simp) (by norm_num)

theorem loopHalfChart_inj : Function.Injective loopHalfChart :=
  S10.Chord.injective_discChord (by simp) (by simp) (by norm_num)

theorem loopCoord_conf : IsConformalBijection loopCoord (points hWin) (points dWin) := by
  rw [S10.points_dWin]
  exact Hydro.isConformalBijection_localCoord (E := IGBlueprint.D)
    (S10.Chord.discChord_chart (by simp : ‖(-1 : ℂ)‖ = 1)
      (by simp : ‖(1 : ℂ)‖ = 1) (by norm_num : (-1 : ℂ) ≠ 1)).1.1

theorem loopCoord_formula {z : ℂ} (hz : 0 ≤ z.im) :
    loopCoord z = (z - 2 * Complex.I) / (z + 2 * Complex.I) := by
  have hne := S10.Chord.shift_ne (by simp : ‖(-1 : ℂ)‖ = 1)
    (by simp : ‖(1 : ℂ)‖ = 1) (by norm_num : (-1 : ℂ) ≠ 1) hz
  change value (S10.discChord (-1) 1 (pt z)) = _
  rw [S10.Chord.discChord_pt hne]
  change 1 + (-1 - 1) * S10.chordShift (-1) 1 / (z + S10.chordShift (-1) 1) = _
  have hs : S10.chordShift (-1) 1 = 2 * Complex.I := by simp [S10.chordShift]; ring
  rw [hs]
  have hn : z + 2 * Complex.I ≠ 0 := hs ▸ hne
  field_simp
  ring

theorem toHalf_loopCoord {z : ℂ} (hz : z ∈ H) : toHalf (loopCoord z) = z := by
  rw [loopCoord_formula hz.le]
  exact toHalf_inv (by
    intro he
    have him := congrArg Complex.im he
    norm_num at him
    change 0 < z.im at hz
    linarith)

theorem toHalf_image {A : Set ℂ} (hA : A ⊆ H) : toHalf '' (loopCoord '' A) = A := by
  rw [image_image]
  exact image_congr (fun z hz => toHalf_loopCoord (hA hz)) |>.trans (image_id A)

theorem loopCoord_image_toHalf {A : Set ℂ} (hA : A ⊆ IGBlueprint.D) :
    loopCoord '' (toHalf '' A) = A := by
  rw [image_image]
  refine (image_congr fun z hz => ?_).trans (image_id A)
  obtain ⟨w, hw, rfl⟩ := loopCoord_conf.2.surjOn (by rw [S10.points_dWin]; exact hA hz)
  rw [toHalf_loopCoord hw]
  rfl

theorem ig_loopCoord : EqOn (ig loopCoord) toHalf (points dWin) := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := loopCoord_conf.2.surjOn hz
  rw [ig_left loopCoord_conf hw, toHalf_loopCoord hw]

theorem loop_fU (h : HField) :
    fU loopCoord_conf 0 h = pullAdd dWin toHalf (fun _ => 0) h := by
  rw [fU, N25_2.regular_zero, add_zero,
    ← P38.pullAdd_zero_eq_distPullback]
  exact PullAddCongr.pullAdd_congr ig_loopCoord (fun _ => 0) h

theorem loop_twoValued : S10.TwoValuedMap dWin 0 (2 * lm4) (2 * lm4)
    (S10.twoValued dWin 0 (2 * S10.heightGap) (2 * S10.heightGap)) :=
  (P201.U6_1a_new.2.1 dWin S10.round_isDirichletDomain 0 _ _
    criticalPm.ha criticalPm.hb criticalPm.hab).1

end CriticalFK.P468

#print axioms CriticalFK.P468.loopCoord_conf
#print axioms CriticalFK.P468.toHalf_loopCoord

#print axioms CriticalFK.P468.loop_fU
#print axioms CriticalFK.P468.loop_twoValued

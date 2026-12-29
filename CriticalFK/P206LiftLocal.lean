import CriticalFK.P206SleeveLocal
import CriticalFK.P205Level

/-! The real lift normalized at a wall is unique and unchanged by removal
of a field which vanishes in a neighborhood of that wall. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib

theorem realLift_sub {J : AuxiliaryField} {h : PlaneField}
    (hh : IsRealLift J h) (N : PlaneField) :
    IsRealLift (reduceField commonPeriod (J.rep - N)) (h - N) := by
  obtain ⟨k, hk⟩ := P205.lift_eq hh
  have he : h - N = shift (J.rep - N) (k * commonPeriod) := by
    rw [hk]
    apply N25_2Pin.fld_ext
    intro φ
    change shift J.rep (k * commonPeriod) φ - N φ = _
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply]
    change J.rep φ + k * commonPeriod * mass φ - N φ =
      (J.rep φ - N φ) + k * commonPeriod * mass φ
    ring
  exact (N21_2Fin.reduce_eq_iff.mpr ⟨k, he⟩).symm

theorem liftAtWall_unique {J : AuxiliaryField} {W : S10.Wall}
    (hW : W.Valid) {h k : PlaneField}
    (hh : LiftAtWall J W h) (hk : LiftAtWall J W k) : h = k := by
  obtain ⟨a, ha⟩ := P205.lift_eq hh.1
  obtain ⟨b, hb⟩ := P205.lift_eq hk.1
  have he : h = shift k (((a - b : ℤ) : ℝ) * commonPeriod) := by
    rw [hb, P205.shift_shift, ha]
    congr 1
    push_cast
    ring
  have ht := P205.trace_shift (P205.sideChart_spec hW .left).1
    (hk.2 .left) (((a - b : ℤ) : ℝ) * commonPeriod)
  rw [← he] at ht
  have hz : ((a - b : ℤ) : ℝ) * commonPeriod = 0 := by
    have hc := P205.trace_unique (hh.2 .left) ht
    linarith
  rw [he, hz]
  apply N25_2Pin.fld_ext
  intro φ
  rw [N25_2Pin.shift_apply, zero_mul, add_zero]

theorem liftAtWall_eq_of_spec {J : AuxiliaryField} {W : S10.Wall}
    (hW : W.Valid) {h : PlaneField} (hh : LiftAtWall J W h) :
    liftAtWall J W = h :=
  liftAtWall_unique hW (Classical.epsilon_spec ⟨h, hh⟩) hh

theorem liftAtWall_sub_spec {J : AuxiliaryField} {W : S10.Wall}
    (hW : W.Valid) {h N : PlaneField} (hh : LiftAtWall J W h)
    {O : Window} (hWO : W.loop.trace ⊆ onSphere O)
    (hN : restrictField O N = 0) :
    LiftAtWall (reduceField commonPeriod (J.rep - N)) W (h - N) := by
  refine ⟨realLift_sub hh.1 N, fun s => ?_⟩
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  apply angularTrace_sub_of_restrict (P205.sideChart_spec hW s).1 _ hN (hh.2 s)
  rwa [hB.frontierA]

/-- The absolute phase in the remainder is fixed by the same wall, with
no independent choice of representatives on the two sides. -/
theorem liftAtWall_sub {J : AuxiliaryField} {W : S10.Wall}
    (hW : W.Valid) {h N : PlaneField} (hh : LiftAtWall J W h)
    {O : Window} (hWO : W.loop.trace ⊆ onSphere O)
    (hN : restrictField O N = 0) :
    liftAtWall (reduceField commonPeriod (J.rep - N)) W = h - N :=
  liftAtWall_eq_of_spec hW (liftAtWall_sub_spec hW hh hWO hN)

end CriticalFK.P206

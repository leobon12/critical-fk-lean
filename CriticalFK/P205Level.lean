import CriticalFK.P205Side
import CriticalFK.P205Polar
import CriticalFK.P205Chart
import CriticalFK.P205Integer

/-! P205: the actual level of a wall in a real lift exists and is unique. -/
noncomputable section
open MeasureTheory Set Filter Topology CriticalFK.S10
open IGBlueprint hiding Wall
open IGBlueprint.Lib
namespace CriticalFK.P205

variable {f : SphereMap} {V : Region}

theorem mass_sleeve (hf : Extended f disc V) (θ : ℝ) {ψ : ℝ → ℝ} (hψ : AngularTest ψ) :
    ∀ᶠ n in atTop, mass (transportedSleeve ⊤ f θ n ψ) = ∫ t, ψ t := by
  filter_upwards [transported hf θ hψ] with n hn
  have h1 := hn.2 fun _ => 1
  simp only [one_mul, mul_one] at h1
  have h2 := sleeve_polar n hψ fun _ => 1
  simp only [mul_one] at h2
  unfold IGBlueprint.mass
  rw [h1, h2, Measure.volume_eq_prod, integral_prod_mul, prof_integral, one_mul]

theorem trace_shift (hf : Extended f disc V) {h : PlaneField} {c : ℝ} (hc : AngularTrace h f c)
    (d : ℝ) : AngularTrace (shift h d) f (c + d) := by
  intro θ ψ hψ
  have h1 := (hc θ ψ hψ).add_const (d * ∫ t, ψ t)
  rw [← add_mul] at h1
  refine h1.congr' ?_
  filter_upwards [mass_sleeve hf θ hψ] with n hn
  rw [N25_2Pin.shift_apply, hn]

theorem exists_angular : ∃ ψ : ℝ → ℝ, AngularTest ψ ∧ ∫ t, ψ t ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩, ?_⟩
  · rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro t ht
    have h2 : b.rOut = 2 := rfl
    rw [h2] at ht
    constructor <;> linarith [ht.1, ht.2, Real.pi_gt_three]
  · rw [b.integral_normed]; exact one_ne_zero

theorem trace_unique {h : PlaneField} {c d : ℝ} (hc : AngularTrace h f c)
    (hd : AngularTrace h f d) : c = d := by
  obtain ⟨ψ, h1, h2⟩ := exists_angular
  exact mul_right_cancel₀ h2 (tendsto_nhds_unique (hc 0 ψ h1) (hd 0 ψ h1))

theorem level_unique {h : PlaneField} {W : S10.Wall} {c d : ℝ} (hc : IsActualLevel h W c)
    (hd : IsActualLevel h W d) : c = d :=
  add_right_cancel (trace_unique (hc.2 .left) (hd.2 .left))

theorem shift_shift (h : PlaneField) (a b : ℝ) : shift (shift h a) b = shift h (a + b) :=
  N25_2Pin.fld_ext fun φ => by
    rw [N25_2Pin.shift_apply, N25_2Pin.shift_apply, N25_2Pin.shift_apply]; ring

/-- Two lifts of one field, normalised at two walls: the level of one wall in the lift of the
other is read from any test of mass one. -/
theorem actual_level {J : AuxiliaryField} {W : S10.Wall} (hW : W.Valid) {h k : PlaneField}
    (hh : IsRealLift J h) (hk : LiftAtWall J W k) {φ : PlaneTest} (hφ : mass φ = 1) :
    IsActualLevel h W (integerHeight W.level + (h φ - k φ)) := by
  obtain ⟨a, ha⟩ := lift_eq hh
  obtain ⟨b, hb⟩ := lift_eq hk.1
  have h1 : h φ - k φ = ((a - b : ℤ) : ℝ) * commonPeriod := by
    rw [ha, hb, N25_2Pin.shift_apply, N25_2Pin.shift_apply, hφ]; push_cast; ring
  have h2 : h = shift k (((a - b : ℤ) : ℝ) * commonPeriod) := by
    rw [hb, shift_shift, ha]; congr 1; push_cast; ring
  rw [h1]
  refine ⟨⟨a - b, rfl⟩, fun s => ?_⟩
  have h3 := trace_shift (sideChart_spec hW s).1 (hk.2 s) (((a - b : ℤ) : ℝ) * commonPeriod)
  rw [← h2] at h3
  have h4 : W.datum s + ((a - b : ℤ) : ℝ) * commonPeriod =
      sideHeight (integerHeight W.level + ((a - b : ℤ) : ℝ) * commonPeriod) s := by
    unfold S10.Wall.datum sideHeight; ring
  rwa [h4] at h3

theorem actualLevel_eq {J : AuxiliaryField} {W : S10.Wall} (hW : W.Valid) {h k : PlaneField}
    (hh : IsRealLift J h) (hk : LiftAtWall J W k) {φ : PlaneTest} (hφ : mass φ = 1) :
    IsActualLevel h W (actualLevel h W) ∧
      actualLevel h W = integerHeight W.level + (h φ - k φ) := by
  have h1 := actual_level hW hh hk hφ
  have h2 : IsActualLevel h W (actualLevel h W) := Classical.epsilon_spec ⟨_, h1⟩
  exact ⟨h2, level_unique h2 h1⟩

end CriticalFK.P205

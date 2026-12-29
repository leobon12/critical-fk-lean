import CriticalFK.P48TransportUniqueness
import CriticalFK.P48MobiusSmooth

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem inversion_involutive : Function.Involutive inversion := by
  intro x
  induction x using OnePoint.rec with
  | infty => simp [inversion, fractional, pole, pt]
  | coe z =>
    by_cases hz : z = 0
    · subst z; simp [inversion, fractional, pole, pt]
    · simp [inversion, fractional, pt, hz]

theorem inversion_ne_pole (x : Sphere) : inversion x ≠ pole ↔ x ≠ pt 0 := by
  induction x using OnePoint.rec with
  | infty => simp [inversion, fractional, pt, pole]
  | coe z =>
    by_cases hz : z = 0 <;> simp [inversion, fractional, pt, pole, hz]

theorem chartCoordinate_continuousAt (i : Bool) {x : Sphere} (hx : x ≠ chartPole i) :
    ContinuousAt (chartCoordinate i) x := by
  have hc {x : Sphere} (hx : x ≠ pole) : ContinuousAt (fun y : Sphere => y.elim 0 id) x := by
    induction x using OnePoint.rec with
    | infty => exact (hx rfl).elim
    | coe z => exact OnePoint.continuousAt_coe.mpr continuousAt_id
  cases i
  · exact hc hx
  · exact (hc ((inversion_ne_pole x).mpr hx)).comp inversion_continuous.continuousAt

theorem chartPoint_continuous (i : Bool) : Continuous (chartPoint i) := by
  cases i
  · exact OnePoint.continuous_coe
  · exact inversion_continuous.comp OnePoint.continuous_coe

theorem chartPoint_coordinate (i : Bool) {x : Sphere} (hx : x ≠ chartPole i) :
    chartPoint i (chartCoordinate i x) = x := by
  have hp {x : Sphere} (hx : x ≠ pole) : pt (x.elim 0 id) = x := by
    induction x using OnePoint.rec with
    | infty => exact (hx rfl).elim
    | coe z => rfl
  cases i
  · exact hp hx
  · change inversion (pt ((inversion x).elim 0 id)) = x
    rw [hp ((inversion_ne_pole x).mpr hx), inversion_involutive]

theorem chartCoordinate_point (i : Bool) (z : ℂ) : chartCoordinate i (chartPoint i z) = z := by
  cases i
  · rfl
  · change (inversion (inversion (pt z))).elim 0 id = z
    rw [inversion_involutive]
    rfl

theorem chartPoint_ne_pole (i : Bool) (z : ℂ) : chartPoint i z ≠ chartPole i := by
  cases i
  · exact OnePoint.coe_ne_infty z
  · intro h
    have h' := congrArg inversion h
    change inversion (inversion (pt z)) = inversion (pt 0) at h'
    rw [inversion_involutive] at h'
    have he : inversion (pt 0) = pole := by simp [inversion, fractional, pt, pole]
    exact OnePoint.coe_ne_infty z (h'.trans he)

theorem chartDomain_isOpen {f : Sphere → Sphere} (hf : Continuous f) (i j : Bool) :
    IsOpen (chartDomain f i j) :=
  isOpen_ne_fun (hf.comp (chartPoint_continuous i)) continuous_const

def sphereLiftU (i : Bool) (x : Sphere) : ℂ := if i then 1 else chartCoordinate i x
def sphereLiftV (i : Bool) (x : Sphere) : ℂ := if i then chartCoordinate i x else 1

theorem sphereLift_ne (i : Bool) (x : Sphere) : sphereLiftU i x ≠ 0 ∨ sphereLiftV i x ≠ 0 := by
  cases i <;> simp [sphereLiftU, sphereLiftV]

theorem sphereLift_eq (i : Bool) {x : Sphere} (hx : x ≠ chartPole i) :
    homogeneous (sphereLiftU i x) (sphereLiftV i x) = x := by
  rw [sphereLiftU, sphereLiftV, ← chartPoint_homogeneous]
  exact chartPoint_coordinate i hx

theorem sphereLiftU_continuousAt (i : Bool) {x : Sphere} (hx : x ≠ chartPole i) :
    ContinuousAt (sphereLiftU i) x := by
  cases i
  · exact chartCoordinate_continuousAt false hx
  · exact continuousAt_const

theorem sphereLiftV_continuousAt (i : Bool) {x : Sphere} (hx : x ≠ chartPole i) :
    ContinuousAt (sphereLiftV i) x := by
  cases i
  · exact continuousAt_const
  · exact chartCoordinate_continuousAt true hx

end CriticalFK.P48

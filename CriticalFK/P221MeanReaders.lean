import CriticalFK.P211Read
import CriticalFK.P220Lift

/-! A common local field determines differences of internal component means.
The one lift shift is shared by all components; neither it nor the caller's
absolute mean has to range over a finite set. -/
noncomputable section
open Set IGBlueprint LQGMetric
open scoped Classical
namespace CriticalFK.P221
open S10

/-- Local equality modulo the period gives one real shift on every smaller
window simultaneously, including disconnected smaller windows. -/
theorem local_lifts_common_shift {U : Window} {J J' : AuxiliaryField}
    (hloc : localField U J = localField U J')
    {h h' : PlaneField} (hh : IsRealLift J h) (hh' : IsRealLift J' h') :
    ∃ i : ℤ, ∀ D : Window, D ≤ U →
      restrictField D h' = shift (restrictField D h) ((i : ℝ) * commonPeriod) := by
  obtain ⟨i, hi⟩ := P220.lifts_differ hloc hh hh'
  refine ⟨i, fun D hDU => Lib.N25_2Pin.fld_ext fun φ => ?_⟩
  have he : (asTest ⊤ φ : ℂ → ℝ) = φ := by
    funext z
    rw [Lib.N2_3R.asTest_eq le_top]
    simp [Lib.N2_3R.incl, TestFunction.monoCLM_apply]
  have hm : mass (asTest ⊤ φ) = mass φ := by
    unfold mass
    rw [he]
  rw [Lib.N25_2Pin.shift_apply, Lib.N2_3R.restrictField_apply le_top,
    Lib.N2_3R.restrictField_apply le_top, hi _ ?_, hm]
  rw [he]
  exact φ.tsupport_subset.trans hDU

/-- The mean reader on a bounded internal component transforms by that
same shift. Its domain hypotheses are retained, including admissibility. -/
theorem internal_read_mean_shift {D : Window}
    (hb : Bornology.IsBounded (points D)) (hn : (points D).Nonempty)
    (hc : IsPreconnected (points D)) (hD : ZBAdmissible D)
    {h h' : PlaneField} {a b s : ℝ}
    (he : restrictField D h' = shift (restrictField D h) s)
    (ha : P211.Reads D a (restrictField D h))
    (hb' : P211.Reads D b (restrictField D h')) : b = a + s := by
  rw [he] at hb'
  exact P211.reads_unique hb hn hc hD ha hb'

/-- Two internal components remove the common lift shift. No relationship
between their separate component enumerations is required. -/
theorem internal_read_mean_difference {U D E : Window}
    (hDU : D ≤ U) (hEU : E ≤ U)
    (hbD : Bornology.IsBounded (points D)) (hnD : (points D).Nonempty)
    (hcD : IsPreconnected (points D)) (haD : ZBAdmissible D)
    (hbE : Bornology.IsBounded (points E)) (hnE : (points E).Nonempty)
    (hcE : IsPreconnected (points E)) (haE : ZBAdmissible E)
    {J J' : AuxiliaryField} (hloc : localField U J = localField U J')
    {h h' : PlaneField} (hh : IsRealLift J h) (hh' : IsRealLift J' h')
    {a b a' b' : ℝ}
    (hDa : P211.Reads D a (restrictField D h))
    (hEa : P211.Reads E b (restrictField E h))
    (hDb : P211.Reads D a' (restrictField D h'))
    (hEb : P211.Reads E b' (restrictField E h')) :
    a - b = a' - b' := by
  obtain ⟨i, hi⟩ := local_lifts_common_shift hloc hh hh'
  have hD := internal_read_mean_shift hbD hnD hcD haD (hi D hDU) hDa hDb
  have hE := internal_read_mean_shift hbE hnE hcE haE (hi E hEU) hEa hEb
  rw [hD, hE]
  ring

end CriticalFK.P221

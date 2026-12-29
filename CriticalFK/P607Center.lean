import CriticalFK.P104Test
import CriticalFK.P603Disk

/-! P607: measurable charts with an interior mark at zero and a boundary mark at one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S49 P104

/-- The canonical half-plane chart for a single point mass. -/
def pointField (γ : ℝ) (h : S04.DiskField) (z r : ℂ) : HField :=
  canon γ h (Measure.dirac z) (mk1 r)

def centered (γ : ℝ) (h : S04.DiskField) (z r : ℂ) : PField :=
  chg γ pWin uncayley (pointField γ h z r)

theorem conf_uncayley_p : Conf uncayley pWin hWin :=
  S03S2.conf_mono P88.conf_uncayley P603.p_le_d

theorem cen_dirac {X : ℂ → ℝ} (hX : Measurable X) (z : ℂ) :
    cen (Measure.dirac z) X = -X z := by
  apply cen_eq Measure.dirac_ne_zero hX.aestronglyMeasurable
  simp [bal]

theorem pointField_eq (γ : ℝ) (h : S04.DiskField) (z r : ℂ) :
    pointField γ h z r = chg γ hWin
      (back (-Real.log (MoT.Sk26.rootAt (mk1 r) z).im)
        (-Real.exp (-Real.log (MoT.Sk26.rootAt (mk1 r) z).im) *
          (MoT.Sk26.rootAt (mk1 r) z).re) (mk1 r)) h := by
  unfold pointField canon gb gs
  rw [cen_dirac (mlog _) z, cen_dirac (mre _ _) z]
  congr 2
  ring

theorem measurable_pointField (γ : ℝ) :
    Measurable fun p : S04.DiskField × ℂ × ℂ => pointField γ p.1 p.2.1 p.2.2 := by
  let m : S04.DiskField × ℂ × ℂ → FiniteMeasure ℂ := fun p => ⟨Measure.dirac p.2.1, inferInstance⟩
  have mm : Measurable m := Measurable.subtype_mk (Measure.measurable_dirac.comp measurable_snd.fst)
  exact measurable_canon_fam γ
    (u := fun p : S04.DiskField × ℂ × ℂ => p.1) (m := m)
    (y := fun p : S04.DiskField × ℂ × ℂ => mk1 p.2.2)
    measurable_fst mm (measurable_mk1.comp measurable_snd.snd) fun _ => mk1_norm _

theorem measurable_centered (γ : ℝ) :
    Measurable fun p : S04.DiskField × ℂ × ℂ => centered γ p.1 p.2.1 p.2.2 :=
  (measurable_chg γ conf_uncayley_p).comp (measurable_pointField γ)

theorem centered_aut (γ : ℝ) (g : DiskAut) (h : S04.DiskField) {z r : ℂ}
    (hz : ‖z‖ < 1) (hr : ‖r‖ = 1) :
    centered γ (autField γ g h) z r = centered γ h (autMap g z) (autMap g r) := by
  unfold centered pointField
  rw [mk1_eq hr, mk1_eq (P88.autMap_circle g hr)]
  have he := canon_aut γ g hr h (m := Measure.dirac z) Measure.dirac_ne_zero
    (by simpa using hz)
  rw [Measure.map_dirac] at he
  rw [he]

end CriticalFK.P607
#print axioms CriticalFK.P607.centered_aut
#print axioms CriticalFK.P607.measurable_centered

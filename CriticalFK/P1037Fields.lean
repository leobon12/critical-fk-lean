import CriticalFK.P979PlanDefs
import CriticalFK.P979Raw
import CriticalFK.P474AuxFields

/-! Each raw field is an a.e. measurable function of the marked disk and the field. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1037
open S07 P931 P979

theorem tame_signed (c : ℝ) (x y : ℂ) (J : Fld dWin) : P103.Tame (S44.geo c x y J) := by
  refine ⟨(S44.steady_signed c x y J).1, ?_⟩
  intro t
  by_cases h : S44.GoodMarks x y
  · change 0 ≤ ((S44.signedExploration c x y J).geometry.full t).im
    rw [S44.geometry_eq c x y J h]
    exact S44.half_crit _ t
  · simp [S44.geo, S44.signedExploration, S44.signedExplorationFamily, h, S05.emptyGeometry]

theorem fixed_marks : P112.Marks (geometricMarks 1 (-1)) := by
  refine ⟨?_, ?_, ?_⟩
  · change (1 : ℂ) ∈ S04.boundaryCircle
    norm_num [S04.boundaryCircle, Metric.mem_sphere, dist_zero_right]
  · change (-1 : ℂ) ∈ S04.boundaryCircle
    norm_num [S04.boundaryCircle, Metric.mem_sphere, dist_zero_right]
  · norm_num [geometricMarks]

/-- The disk without its field; two fixed marks where the marks are not admissible. -/
def bare (w : P474.FieldInput) : S05.MarkedD :=
  if P112.Marks w.1 then geometricMarks w.1.1.2 w.1.2 else geometricMarks 1 (-1)

theorem bare_meas : Measurable bare :=
  Measurable.ite (measurable_fst P474.measurableSet_marks)
    ((measurable_const.prodMk measurable_fst.fst.snd).prodMk measurable_fst.snd)
    measurable_const

def samples (ht : S44.Q13_transport) (c : ℝ) : P474.TameSamples P474.FieldInput where
  disk := bare
  geo w := S44.geo c w.1.1.2 w.1.2 w.2
  disk_meas := bare_meas
  geo_meas := (measurable_sample ht c).snd
  marks w := by
    unfold bare
    split_ifs with h
    · exact h
    · exact fixed_marks
  tame w := tame_signed _ _ _ _

/-- A Borel version of the raw field number `n`. -/
def fieldVersion (ht : S44.Q13_transport) (c : ℝ) (n : ℕ) (w : P474.FieldInput) : Fld dWin :=
  if (samples ht c).valid n w then
    pullAdd dWin (S05.componentChart (points ((samples ht c).region (S05.rationalPoint n) w)))
      (fun _ => 0) w.2
  else w.2

theorem fieldVersion_meas (ht : S44.Q13_transport) (c : ℝ) (n : ℕ) :
    Measurable (fieldVersion ht c n) := by
  apply measurable_of_restrict_of_restrict_compl ((samples ht c).valid_meas n)
  · have h := ((samples ht c).cutRegions n).pullAux_meas
      (J := fun x => x.1.2) (measurable_snd.comp measurable_subtype_coe)
    convert h using 1
    funext x
    exact ite_eq_left x.2
  · convert (measurable_snd.comp measurable_subtype_coe :
      Measurable fun x : ({w | (samples ht c).valid n w}ᶜ : Set P474.FieldInput) => x.1.2) using 1
    funext x
    exact ite_eq_right x.2

theorem fieldVersion_eq (ht : S44.Q13_transport) (c : ℝ) (n : ℕ) {w : P474.FieldInput}
    (hw : P112.Marks w.1) :
    rawField c w.1.1.2 w.1.2 n w.2 = fieldVersion ht c n w := by
  have hd : (samples ht c).disk w = geometricMarks w.1.1.2 w.1.2 := ite_eq_left hw
  have hv := (samples ht c).valid_iff n w
  have hr := (samples ht c).region_eq (S05.rationalPoint n) w
  rw [hd] at hv hr
  change _ ↔ P100.Cuts _ (S44.geo c w.1.1.2 w.1.2 w.2) _ ∧
    n = S05.firstProbe (S05.bornRegion _ (S44.geo c w.1.1.2 w.1.2 w.2) _) at hv
  change _ = S05.bornRegion _ (S44.geo c w.1.1.2 w.1.2 w.2) _ at hr
  unfold P100.Cuts at hv
  unfold fieldVersion rawField S05.rawCut
  rw [hr]
  dsimp only
  by_cases h : (samples ht c).valid n w
  · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hv.1 h
    rw [ite_eq_left h, ite_eq_left ⟨h1, h2, h3, h5, h4⟩]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun k => h (hv.2 ⟨⟨k.1, k.2.1, k.2.2.1, k.2.2.2.2⟩, k.2.2.2.1⟩)]
    rfl

end CriticalFK.P1037

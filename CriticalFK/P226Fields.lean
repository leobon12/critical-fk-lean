import CriticalFK.S11StatementsAssembly
import CriticalFK.S10ChecksChart
import CriticalFK.P226Charts
import IGBlueprint.Lib.N78_MzjOph
import IGBlueprint.Lib.Hydro
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N29_8PropLaw

/-! Constant normalization in P6.13. These identities use the real field,
not its quotient by a height period. The selected chord chart is justified
by an actual chart witness. All measure maps below are measurable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Classical

namespace CriticalFK.P226

theorem chart_frontier {U : Window} {f : SphereMap} {x y : Sph} (hf : ChordChart f (onSphere U) x y) {p : Sph}
    (hp : p ∈ closure half) (hp' : p ∉ half) : f p ∈ frontier (onSphere U) :=
  E3.bdry_frontier hf.1 hp hp'

theorem zero_closure : pt 0 ∈ closure half := StrongMarkov.pt_mem_closure_half' le_rfl

theorem zero_not_half : pt 0 ∉ half := by
  rintro ⟨z, hz, e⟩
  rw [OnePoint.coe_injective e] at hz
  exact lt_irrefl (0 : ℝ) (by simpa using (show (0 : ℝ) < (0 : ℂ).im from hz))

theorem pole_not_half : pole ∉ half := by
  rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e

/-- The chart of the branch is a chord chart, injective up to the boundary. -/
theorem selected_strip {U : Window} {x y : Sph} {f : SphereMap} (hU : S10.IsJordanWindow U)
    (hf : ChordChart f (onSphere U) x y) : StripChart (S10.chordChart U x y) (onSphere U) x y := by
  refine S10.chordChart_strip hU.1 (hf.2.1 ▸ chart_frontier hf zero_closure zero_not_half)
    (hf.2.2 ▸ chart_frontier hf N17_2Chart.pole_mem pole_not_half) fun h => ?_
  exact OnePoint.coe_ne_infty _ (jordan_chordChart_inj hU hf zero_closure N17_2Chart.pole_mem (hf.2.1.trans (h.trans hf.2.2.symm)))

theorem selected_chordChart {U : Window} {x y : Sph} {f : SphereMap} (hU : S10.IsJordanWindow U)
    (hf : ChordChart f (onSphere U) x y) :
    ChordChart (S10.chordChart U x y) (onSphere U) x y := (selected_strip hU hf).1

theorem jordan_greenian {U : Window} (hU : S10.IsJordanWindow U) : Greenian U := by
  obtain ⟨f, hf, _⟩ := hU.1
  have hn : (onSphere U).Nonempty := hf.1.2.1.2.nonempty
  exact ⟨Set.image_nonempty.mp hn, LQGMetric.zbAdmissible_of_isBounded hU.2⟩

theorem branch_center {U : Window} {x y : Sph} {f : SphereMap}
    (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y) (c : ℝ) (h : Fld U) :
    S10.branch U 0 x y (shift h (-c * S10.heightGap)) = S10.branch U c x y h := by
  have hc := Hydro.isConformalBijection_localCoord (selected_chordChart hU hf).1.1
  have he := N27_1.TotalField.pullAdd_add_regular (U := U) (V := hWin)
    hc.1 hc.2.injOn hc.2.mapsTo
    (continuousOn_const (c := (0 : ℝ)))
    (continuousOn_const (c := -c * S10.heightGap))
    (continuousOn_const.locallyIntegrableOn U.isOpen.measurableSet) h
  simpa only [S10.branch, zero_mul, neg_zero, shift, zero_add, neg_mul] using
    congrArg (fun k : HField => (graphPath 4 (Word.adjacent (-1) (-1)) k).map
      (S10.chordChart U x y)) he

theorem planeBranch_center {U : Window} {x y : Sph} {f : SphereMap}
    (hU : S10.IsJordanWindow U) (hf : ChordChart f (onSphere U) x y) (c : ℝ) (h : PlaneField) :
    S11.planeBranch U 0 x y (shift h (-c * S10.heightGap)) =
      S11.planeBranch U c x y h := by
  unfold S11.planeBranch
  rw [N25_2.restrictField_shift]
  exact branch_center hU hf c _

theorem measurable_center (c : ℝ) :
    Measurable (fun h : PlaneField => shift h (-c * S10.heightGap)) :=
  N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)

theorem ordinaryPlaneLaw_center {U : Window} (hU : Greenian U) (c : ℝ)
    {P : Measure PlaneField} (hP : S11.OrdinaryPlaneLaw U c P) :
    S11.OrdinaryPlaneLaw U 0 (P.map (fun h => shift h (-c * S10.heightGap))) := by
  have := hP.1
  have hR : Measurable (restrictField U : PlaneField → Fld U) :=
    N2_3R.measurable_restrictField le_top
  have hS : Measurable (fun h : Fld U => shift h (-c * S10.heightGap)) :=
    N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  refine ⟨inferInstance, ?_⟩
  rw [Measure.map_map hR (measurable_center c)]
  have he : (restrictField U ∘ fun h : PlaneField => shift h (-c * S10.heightGap)) =
      (fun h : Fld U => shift h (-c * S10.heightGap)) ∘ restrictField U := by
    funext h
    exact N25_2.restrictField_shift h _
  rw [he, ← Measure.map_map hS hR, hP.2,
    N29_8Prop.gffLaw_shift hU continuousOn_const]
  congr 1
  funext z
  ring

/-- The same comparison experiment after both real levels have been
subtracted. There is still just one event for every real time cut. -/
def ForCenteredMatchedPaths
    (F : Window → Window → Window → SphereMap → SphereMap →
      Curve → Curve → ℝ → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (U D V : Window) (x y z w : Sph) (f g : SphereMap),
    S10.IsJordanWindow U → S10.IsJordanWindow D → x ≠ y → z ≠ w →
    ChordChart f (onSphere U) x y → ChordChart g (onSphere D) z w →
    ∀ P : Measure (PlaneField × PlaneField), IsProbabilityMeasure P →
      S11.OrdinaryPlaneLaw U 0 (P.map Prod.fst) →
      S11.OrdinaryPlaneLaw D 0 (P.map Prod.snd) →
      ∀ᵐ h ∂P, restrictField V h.1 = restrictField V h.2 →
        ∀ s t u v : ℝ,
          let p := S11.planeBranch U 0 x y h.1
          let q := S11.planeBranch D 0 z w h.2
          S11.MatchingPortions U D V f g p q s t u v → F U D V f g p q s t u v

theorem forMatchedPaths_center_iff
    (F : Window → Window → Window → SphereMap → SphereMap →
      Curve → Curve → ℝ → ℝ → ℝ → ℝ → Prop) :
    S11.ForMatchedPaths F ↔ ForCenteredMatchedPaths F := by
  constructor
  · intro H U D V x y z w f g hU hD hxy hzw hf hg P hP hPU hPD
    simpa only [neg_zero, zero_mul, N25_2Pin.shift_zero] using
      H U D V 0 0 x y z w f g hU hD hxy hzw hf hg P hP hPU hPD
  · intro H U D V c d x y z w f g hU hD hxy hzw hf hg P hP hPU hPD
    let C : PlaneField × PlaneField → PlaneField × PlaneField :=
      fun h => (shift h.1 (-c * S10.heightGap), shift h.2 (-d * S10.heightGap))
    have hC : Measurable C :=
      ((measurable_center c).comp measurable_fst).prodMk
        ((measurable_center d).comp measurable_snd)
    have hQ : IsProbabilityMeasure (P.map C) := by
      have := hP
      infer_instance
    have hfst : (P.map C).map Prod.fst =
        (P.map Prod.fst).map (fun h => shift h (-c * S10.heightGap)) := by
      rw [Measure.map_map measurable_fst hC,
        Measure.map_map (measurable_center c) measurable_fst]
      rfl
    have hsnd : (P.map C).map Prod.snd =
        (P.map Prod.snd).map (fun h => shift h (-d * S10.heightGap)) := by
      rw [Measure.map_map measurable_snd hC,
        Measure.map_map (measurable_center d) measurable_snd]
      rfl
    have hQU : S11.OrdinaryPlaneLaw U 0 ((P.map C).map Prod.fst) := by
      rw [hfst]
      exact ordinaryPlaneLaw_center (jordan_greenian hU) c hPU
    have hQD : S11.OrdinaryPlaneLaw D 0 ((P.map C).map Prod.snd) := by
      rw [hsnd]
      exact ordinaryPlaneLaw_center (jordan_greenian hD) d hPD
    have hback := ae_of_ae_map hC.aemeasurable
      (H U D V x y z w f g hU hD hxy hzw hf hg (P.map C) hQ hQU hQD)
    filter_upwards [hback] with h hh
    intro he s t u v
    dsimp only
    intro hm
    have hc : S11.planeBranch U 0 x y (C h).1 = S11.planeBranch U c x y h.1 :=
      planeBranch_center hU hf c h.1
    have hd : S11.planeBranch D 0 z w (C h).2 = S11.planeBranch D d z w h.2 :=
      planeBranch_center hD hg d h.2
    have hh' := hh he s t u v
    dsimp only at hh'
    rw [hc, hd] at hh'
    exact hh' hm

#print axioms branch_center
#print axioms ordinaryPlaneLaw_center
#print axioms jordan_greenian
#print axioms forMatchedPaths_center_iff

end CriticalFK.P226

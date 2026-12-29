import CriticalFK.P615Plan
import CriticalFK.P889Core
import CriticalFK.P940Count
import CriticalFK.P941Null
import CriticalFK.P941Order

/-! P1057: `P615.Gap7`, the areas of the two sides of a cut of the marked disk. The Borel set: finite total area, positive area of every basic open set,
no loop with positive area. It has full measure for every perimeter directly, no scaling is needed. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1057
open S49 P615
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- Every basic open set which meets the punctured disk has positive area there. -/
def Fat : Set Core := {y | ∀ V ∈ TopologicalSpace.countableBasis ℂ, (V ∩ points pWin).Nonempty → 0 < S41.area 2 y.1 (V ∩ points pWin)}

def Nice : Set Core := {y | mass 2 y.1 < ⊤} ∩ Fat ∩ (P941.Loud pWin)ᶜ

theorem measurable_areaOf {A : Set ℂ} (hA : MeasurableSet A) : Measurable fun y : Core => S41.area 2 y.1 A :=
  ((Measure.measurable_coe hA).comp (P940.measurable_area pWin)).comp measurable_fst

theorem measurableSet_fat : MeasurableSet Fat := by
  have e : Fat = ⋂ V ∈ TopologicalSpace.countableBasis ℂ,
      {y : Core | (V ∩ points pWin).Nonempty → 0 < S41.area 2 y.1 (V ∩ points pWin)} := by
    ext y; simp only [Fat, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis ℂ) fun V hV => ?_
  have mV : MeasurableSet (V ∩ points pWin) :=
    ((TopologicalSpace.isOpen_of_mem_countableBasis hV).inter pWin.isOpen).measurableSet
  by_cases h : (V ∩ points pWin).Nonempty
  · simpa only [h, true_imp_iff] using measurableSet_lt measurable_const (measurable_areaOf mV)
  · simp only [h, false_imp_iff]; exact MeasurableSet.univ

theorem measurableSet_nice : MeasurableSet Nice :=
  ((measurableSet_lt (measurable_areaOf MeasurableSet.univ) measurable_const).inter measurableSet_fat).inter
    (P941.measurableSet_loud pWin).compl

theorem full_nice (hE : E1_polar) (hM : E1_marks) : Full Nice := by
  refine ⟨measurableSet_nice, fun l hl => ?_⟩
  have h1 : ∀ᵐ y ∂coreLaw l, P47.CriticalGood y.1 ∧ mass 2 y.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae ((P626.discLaw_good hl).and ((hM l hl).2.1.mono fun _ h => h.2.2))
  filter_upwards [h1, P941.core_null hE hl] with y hy hn
  refine ⟨⟨hy.2, fun V hV h => ?_⟩, P941.notMem_loud.2 fun i => ?_⟩
  · rw [P291.area_two]
    exact hy.1.2.1.2.2 _ ((TopologicalSpace.isOpen_of_mem_countableBasis hV).inter pWin.isOpen) inter_subset_right h
  · by_cases hi : pole ∈ (occurrenceLoop i).trace
    · exact Or.inr hi
    · have := hn i hi
      rw [P291.area_two] at this
      exact Or.inl this

/-- Area of the outside, read in the rings. -/
theorem rimArea_eq {h : PField} {Γ : LoopCollection} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : LoopHole pWin (pt 1) h Γ L z O I) :
    rimArea O = S41.area 2 h (outside pWin L) := by
  obtain ⟨a, ha, -, -, -, hA⟩ := H.outer
  have := P940.sup_area (norm_nonneg O.1) (ha.cont.mono subset_union_left) hA (S := univ) (T := univ) MeasurableSet.univ
    fun _ _ => by simp only [mem_univ]
  rwa [univ_inter, ha.image] at this

theorem core_area {h : PField} {Γ : LoopCollection} {L : Loop} {z : ℂ} {O : Rim} {I : Core} (H : LoopHole pWin (pt 1) h Γ L z O I) :
    mass 2 I.1 = S41.area 2 h (inside L) := by
  obtain ⟨b, hb, -, -, he⟩ := H.inner
  exact P617.chart_mass (by rw [points_ringWin]; exact hb.cont.mono subset_union_left) he

theorem inside_pos {y : Core} (hy : y ∈ Fat) {L : Loop} (h0 : S08.surroundsZero L) (hs : L.IsSimple) (hsub : L.trace ⊆ pt '' points pWin) :
    0 < S41.area 2 y.1 (inside L) := by
  obtain ⟨z, hz⟩ := P889.inside_nonempty h0
  obtain ⟨V, hV, hzV, hVs⟩ := (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open hz (P889.inside_open L)
  exact (hy V hV ⟨z, hzV, P613.inner_in_window (Or.inl rfl) hs hsub hz⟩).trans_le (measure_mono (inter_subset_left.trans hVs))

/-- **Areas of the two sides of the cuts of the marked disk.** -/
theorem areaSplit (hE : E1_polar) (hM : E1_marks) : AreaSplit := by
  refine fun n => ⟨Nice, full_nice hE hM, ?_⟩
  rintro y ⟨⟨hfin, hfat⟩, hq⟩ L z O I ⟨⟨i, rfl⟩, -, H⟩
  have hp : pole ∉ (occurrenceLoop i).trace := P723.pole_of_sub H.sub
  have h0 : S41.area 2 y.1 (flat (occurrenceLoop i).trace) = 0 := by
    rw [P291.area_two]; exact (P941.notMem_loud.1 hq i).resolve_right hp
  rw [rimArea_eq H, core_area H]
  exact ⟨(measure_mono (subset_univ _)).trans_lt hfin, inside_pos hfat H.around H.simple H.sub, measure_mono (subset_univ _),
    (P941.area_split (Or.inl rfl) H.simple H.sub h0).le⟩

/-- `P615.Gap7`, from the named earlier step `S49.E1_polar`. -/
theorem Gap7_of (hE : S49.E1_polar) : CriticalFK.P615.Gap7 := fun _ _ _ _ hM => areaSplit hE hM

#print axioms Gap7_of
end CriticalFK.P1057

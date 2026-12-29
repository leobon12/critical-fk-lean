import CriticalFK.P2044Hits
import CriticalFK.P1856Plan
import CriticalFK.P599Close
import CriticalFK.P2046Secure
import CriticalFK.P2127Bit

/-! P2044: `P1856.Gap1`. On a chart whose block protects Z the actual scene fits, has small tiles and covers Z, for large sizes. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2044
open I01 P1856

/-- Protection is read from the marked input. -/
theorem protects_read (h : Base) (C : Case) {Z : Set ℂ} (hZ : IsCompact Z) : ∃ A : Set MarkedReading, MeasurableSet A ∧
    ∀ᵐ s ∂allChartMeasure C.x.primary C.c, s ∈ C.Protects Z ↔ markedReading C.x C.T s ∈ A := by
  obtain ⟨h1, h3, hT, hC, h9⟩ := h
  have hK : IsCompact ((fun w => C.z + C.a * w) '' Z) := hZ.image (by fun_prop)
  obtain ⟨S, mS, hS⟩ := ((P599.ChartsFromInput_of h1 h3 hT hC h9 P967.cut_borel P967.readout_borel C.kind C.Ω C.x C.T C.F C.L C.blocks C.c C.sep).2.2
    C.g C.spatial C.b).2 _ hK
  exact ⟨Prod.fst ⁻¹' S, measurable_fst mS, hS⟩

/-- The tiles become small, for almost every sample. -/
theorem fine_ae (C : Case) {η : ℝ} (hη : 0 < η) : ∀ᵐ s ∂C.law, ∀ᶠ j in atTop, (C.scene j s).Fine η := by
  have := P599.Cut.markLaw_sfinite
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun ω => ∀ m, ∀ᶠ j in atTop, (C.scene j (ω,m)).Fine η) ?_ |>.mono fun s hs => hs s.2
  filter_upwards [K14.mesh_ae (P599.marked_of_surface C.kind C.x C.blocks.1)] with ω hω m
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (view C ω).continuous) η hη
  filter_upwards [hω δ hδ] with j hj
  rintro t _ ⟨_, ⟨p, rfl⟩, rfl⟩ _ ⟨_, ⟨q, rfl⟩, rfl⟩
  exact (h (hj t p q)).le

/-- A protected set is covered from some size on. -/
theorem covers_late (C : Case) {Z : Set ℂ} {s : C.Ω × MosaicMarks} (h : s ∈ C.Protects Z) : ∀ᶠ j in atTop, (C.scene j s).Covers Z := by
  obtain ⟨⟨O, -, hO, h1⟩, O', -, hO', h2⟩ := h
  have key (j : ℕ) (A) (U : Set ℂ) (hU : (fun w => C.z + C.a * w) '' Z ⊆ U) (hA : ((C.scene j s).real.placement '' A ∩ pt '' Z).Nonempty) :
      (gaugePlacement C.g C.x s.1 j '' A ∩ pt '' U).Nonempty := by
    obtain ⟨_, ⟨q, hq, rfl⟩, w, hw, he⟩ := hA
    refine ⟨_, ⟨q, hq, rfl⟩, C.z + C.a * w, hU ⟨w, hw, rfl⟩, ?_⟩
    have h3 : C.move (pt w) = gaugePlacement C.g C.x s.1 j q := by
      rw [he]; exact C.move.apply_symm_apply _
    rw [← h3, C.move_eq]; rfl
  filter_upwards [h1, h2] with j a1 a2
  exact ⟨fun t ht => a1 t (key j _ O hO ht), fun i p hp hn => a2 i p hp (key j _ O' hO' hn)⟩

/-- **Scenes settle.** -/
theorem settles (h : Base) (C : Case) : C.Settles := by
  intro Z hZ η hη bound ε hε
  have hS := P2046.case_stable C bound
  obtain ⟨A, mA, hA⟩ := protects_read h C hZ
  have hA' := (ae_allCharts C.x.primary C.c _).1 hA bound
  refine ⟨A, univ, mA, isOpen_univ, ?_, ?_⟩
  · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
    filter_upwards [hA'] with s hs h1
    exact h1.2 ⟨hs.1 h1.1, trivial⟩
  · obtain ⟨mf, -, -⟩ := P886.surface_borel C.kind C.x C.blocks.1
    have mP : MeasurableSet (C.Protects Z) := by
      have hK : IsCompact ((fun w => C.z + C.a * w) '' Z) := hZ.image (by fun_prop)
      have hs := (P886.surface_borel C.kind C.x C.blocks.1).2.1
      have hg (A : C.Ω × MosaicMarks → ℕ → Bool) (hA : Measurable A) :
          Measurable fun z : C.Ω × MosaicMarks => P591.gaugeRead C.g ((C.x.sphere z.1).1, A z) :=
        (P591.gaugeRead_measurable C.g).comp ((measurable_fst.comp (hs.comp measurable_fst)).prodMk hA)
      change MeasurableSet {s | I01.BlockProtects C.g C.x C.c C.b ((fun w => C.z + C.a * w) '' Z) s}
      simp only [P591.protects_iff C.g C.x C.c C.b _ hK]
      exact P591.protects_measurable (hg _ (P1994.out_measurable C.blocks.1 C.c C.b))
        (fun i => hg _ (P1994.piece_measurable C.blocks.1 C.c i)) _ _
    let G : ℕ → Set (C.Ω × MosaicMarks) := fun j => C.Protects Z ∩ ({s | (C.x.primary.finite j s.1).2.2.2 = false} ∩
      ({s | (C.scene j s).Fine η} ∩ {s | (C.scene j s).Covers Z}))
    have mG (j) : MeasurableSet (G j) := mP.inter ((((mf j).comp measurable_fst) P1734.flag_measurable).inter
      ((fine_measurable C j η).inter (covers_measurable C j hZ)))
    have h2 := hS.vanish (C := fun j => markedReading C.x C.T ⁻¹' A ∩ (G j)ᶜ)
      (fun j => (hS.read.nullMeasurableSet_preimage mA).inter (mG j).compl.nullMeasurableSet)
      (by
        filter_upwards [hA', P2127.stage_bit C _, ae_restrict_of_ae (fine_ae C hη)] with s b1 b2 b3
        by_cases hs : s ∈ C.Protects Z
        · filter_upwards [b3, covers_late C hs] with j c1 c2 c3 using c3.2 ⟨hs, b2 j, c1, c2⟩
        · exact .of_forall fun j c => hs (b1.2 c.1)) hε
    filter_upwards [h2] with j hj
    refine le_trans ?_ hj
    have hE : MeasurableSet (finiteChartEvent C.x.primary C.c bound j) := P1115.event_measurable C.x.primary C.c bound j (mf j)
    rw [Measure.restrict_apply' hE, Measure.restrict_apply' hE]
    exact measure_mono fun s hs => ⟨⟨hs.1.1.1, fun hg => hs.1.2 ⟨hg.1, ⟨⟨C.sep, hg.2.1⟩, hs.2.2⟩, hg.2.2.1, hg.2.2.2⟩⟩, hs.2⟩

/-- **`P1856.Gap1`.** No hypotheses. -/
theorem Gap1_of : CriticalFK.P1856.Gap1 := fun h C => settles h C

end CriticalFK.P2044
#check (CriticalFK.P2044.Gap1_of : CriticalFK.P1856.Gap1)
#print axioms CriticalFK.P2044.Gap1_of

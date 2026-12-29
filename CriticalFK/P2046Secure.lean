import CriticalFK.P2046Spot
import CriticalFK.P2046Goals
import CriticalFK.P595Scheme
import CriticalFK.P963
import CriticalFK.P1734Steps
import CriticalFK.P865Supply
import CriticalFK.P1669

/-! P2046: from one sample to all: if for almost every sample with a fitting hint the rule is right for large sizes, then the rule is secure. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2046
open I01 P1856
variable {fill : Data → ℕ → Option S08.Filling} {pos : Data → ℕ → Slots}

/-- The stages of a case are stable (`P595.surface_stable`, for any readers). -/
theorem case_stable (C : Case) (bound : ℕ) :
    P595.Stable C.law (finiteChartEvent C.x.primary C.c bound) (stableChartEvent C.x.primary C.c bound)
      (markedReading C.x C.T) (finiteJointAt C.x.primary C.F C.c) (limitJointAt C.x.primary C.L C.c) := by
  have hx := C.blocks
  have hr : AEMeasurable (markedReading C.x C.T) C.law := (P599.Cut.markedInput_aemeasurable C.kind C.x hx.1).prodMk
    (Measurable.aemeasurable (measurable_pi_iff.2 fun g => (hx.2.2.1 g).2.1.comp measurable_fst))
  obtain ⟨h1, _, _, h4, _, h6, h7⟩ := hx
  have hB := h6.2.2 C.c bound
  exact ⟨fun z hz => hz, hB.1, isFiniteMeasure_restrict.1 hB.2.1, hr,
    P599.Cut.finiteJoint_measurable P967.cut_borel P967.readout_borel C.kind C.x h1 _ h4 C.c,
    P599.Cut.limitJoint_measurable C.kind C.x h1 C.L h6.1 h6.2.1 C.c, h7 C.c bound⟩

theorem seeds_measurable (C : Case) (j : ℕ) : Measurable fun s => (C.raw j s).2 := by
  have := (P589.surface_core C.kind C.x C.blocks.1).1
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  exact ((P963.Gap2_of C.c (C.x.primary.scale j)).2.2.1 C.b).2.comp ((mf j).prodMap measurable_id)

theorem raw_measurable (C : Case) (j : ℕ) : Measurable (C.raw j) := by
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  have h : Measurable fun s => (C.scene j s).data := (measurable_const (a := P1856.localNumber ⟨C.c,C.b⟩)).prodMk ((measurable_of_countable flat).comp
    (((P963.Gap2_of C.c (C.x.primary.scale j)).2.2.1 C.b).1.comp ((mf j).prodMap measurable_id)))
  exact h.prodMk (seeds_measurable C j)

/-- What the rule must do at one size. -/
def Ok (fill : Data → ℕ → Option S08.Filling) (pos : Data → ℕ → Slots) (e : ℕ) (t : Hint) (S : Scene) (U : BlockSeeds) : Prop :=
  S.real.sample.2.2.2 = false ∧ CompleteAt fill e t (rawOf S U) ∧ ∀ q ∈ ruleOf (fill S.data e) (pos S.data e) (U e) t, Holds S q

theorem holds_measurable (C : Case) (j : ℕ) (q : Entry) : MeasurableSet {s | Holds (C.scene j s) q} := by
  obtain ⟨mf, mc⟩ := P865.Products.surface_measurable C.blocks.1
  have ms : Measurable C.x.sphere := by
    have := P589.surface_core C.kind C.x C.blocks.1
    tauto
  refine (MeasurableSet.const _).inter ?_
  have h : {s | ∀ b, (C.scene j s).spot (q.1.1,q.1.2,b) ⊆ Metric.closedBall (rationalCenter q.2) (q.2.2.2 / 2)} =
      ⋂ b, {s | ((C.scene j s).spot (q.1.1,q.1.2,b) ∩ (Metric.closedBall (rationalCenter q.2) (q.2.2.2 / 2))ᶜ).Nonempty}ᶜ := by
    ext s
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, inter_compl_nonempty_iff, not_not]
  change MeasurableSet {s | ∀ b, (C.scene j s).spot (q.1.1,q.1.2,b) ⊆ Metric.closedBall (rationalCenter q.2) (q.2.2.2 / 2)}
  rw [h]
  exact .iInter fun b => (spot_hits C mf mc ms j _ Metric.isClosed_closedBall.isOpen_compl).compl

theorem ok_measurable (C : Case) (j e h : ℕ) :
    MeasurableSet {s | Ok fill pos e ((Encodable.decode h).getD none) (C.scene j s) (C.raw j s).2} := by
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  have m := raw_measurable C j
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact ((mf j).comp measurable_fst) P1734.flag_measurable
  · exact m (measurableSet_setOfPred.2 (completeAt_measurable fill e _))
  · have h1 : {s | ∀ q ∈ ruleOf (fill (C.scene j s).data e) (pos (C.scene j s).data e) ((C.raw j s).2 e) ((Encodable.decode h).getD none),
        Holds (C.scene j s) q} = ⋂ q : Entry, {s | q ∈ ruleAt fill pos e h (C.raw j s)}ᶜ ∪ {s | Holds (C.scene j s) q} := by
      ext s
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, ← imp_iff_not_or]
      rfl
    change MeasurableSet {s | ∀ q ∈ ruleOf (fill (C.scene j s).data e) (pos (C.scene j s).data e) ((C.raw j s).2 e) ((Encodable.decode h).getD none),
        Holds (C.scene j s) q}
    rw [h1]
    refine .iInter fun q => .union (.compl ?_) (holds_measurable C j q)
    exact (ruleAt_measurable fill pos e h).comp m (MeasurableSet.of_discrete (s := {l : List Entry | q ∈ l}))

/-- **From samples to charts.** -/
theorem secure_of (hR : ReadsSlots fill pos) (C : Case) (e n h bound : ℕ) {V : Set (C.Ω × MosaicMarks)} {A : Set MarkedReading} (hA : MeasurableSet A)
    (hη : ∀ (T : Table) (g : Guide), (Encodable.decode h).getD none = some (T,g) → ∀ s ∈ V, ∀ B ∈ ballsOf T, (4 * B.2.2 : ℝ) ≤ 1 / (n + 1))
    (hV : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, markedReading C.x C.T s ∈ A ↔ s ∈ V)
    (ho : ∀ᵐ s ∂allChartMeasure C.x.primary C.c, s ∈ V → ∀ᶠ j in atTop,
      Ok fill pos e ((Encodable.decode h).getD none) (C.scene j s) (C.raw j s).2) (Z : Set ℂ) :
    C.Secure bound V fun j => {s | ¬ (C.scene j s).Located (1 / (n + 1)) Z (InDisk e (C.scene j s)) (ruleAt fill pos e h (C.raw j s))} := by
  intro ε hε
  have hS := case_stable C bound
  have hV' := (ae_allCharts C.x.primary C.c _).1 hV bound
  have ho' := (ae_allCharts C.x.primary C.c _).1 ho bound
  rcases V.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨∅, univ, .empty, isOpen_univ, by simp, by simp⟩
  refine ⟨A, univ, hA, isOpen_univ, ?_, ?_⟩
  · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
    filter_upwards [hV'] with s hs h1
    exact h1.2 ⟨hs.2 h1.1, trivial⟩
  · have h2 := hS.vanish (C := fun j => {s | markedReading C.x C.T s ∈ A} ∩
        {s | Ok fill pos e ((Encodable.decode h).getD none) (C.scene j s) (C.raw j s).2}ᶜ)
      (fun j => (hS.read.nullMeasurableSet_preimage hA).inter (ok_measurable C j e h).compl.nullMeasurableSet)
      (by
        filter_upwards [hV', ho'] with s h1 h2
        by_cases hs : s ∈ V
        · filter_upwards [h2 hs] with j hj h3 using h3.2 hj
        · exact .of_forall fun j h3 => hs (h1.1 h3.1)) hε
    filter_upwards [h2] with j hj
    refine le_trans ?_ hj
    have hE : MeasurableSet (finiteChartEvent C.x.primary C.c bound j) := by
      obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
      exact P1115.event_measurable C.x.primary C.c bound j (mf j)
    rw [Measure.restrict_apply' hE, Measure.restrict_apply' hE]
    refine measure_mono fun s hs => ⟨⟨hs.1.1.1, fun hok => hs.1.2 ?_⟩, hs.2⟩
    obtain ⟨o1, o2, o3⟩ := hok
    have hF : (C.scene j s).Fit := ⟨⟨C.sep, o1⟩, hs.2.2⟩
    have hη' : ∀ (T : Table) (g : Guide), (Encodable.decode h).getD none = some (T,g) → ∀ B ∈ ballsOf T, (4 * B.2.2 : ℝ) ≤ 1 / (n + 1) :=
      fun T g ht B hB => hη T g ht s₀ hs₀ B hB
    have := located_of (S := C.scene j s) hR hF o1 (U := (C.raw j s).2) hη' o2 o3 Z
    exact this

end CriticalFK.P2046

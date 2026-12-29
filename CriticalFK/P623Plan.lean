import CriticalFK.P623Identity
import CriticalFK.S01StatementsLimit
import CriticalFK.S49Statements1
import CriticalFK.P189Borel
import MoT.S15O3A
import IGBlueprint.Lib.N79_1Select

/-! P623: independent obligations for normalizing, choosing charts, changing
marks, and evaluating the changed counting measure. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical
namespace CriticalFK.P623

local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish
local instance : PolishSpace ST3.Loop := ST3.loop_polish

abbrev BareCut := S08.DecoratedPalmPoint × S08.QuantumPair × (Bool → ST3.LoopCollection)

def withCharts (b : BareCut) (e : Bool → S08.SphereClosureMap) : S08.CutRecord :=
  (b.1, b.2.1, e, b.2.2)

/-- The initial count distinguishes the side containing the old mark zero. -/
def basedPalm : Measure S08.DecoratedPalmPoint :=
  ((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)).bind
    fun x => ((S08.loopCounting x.2).restrict {L | S08.surroundsZero L}).map
      fun L => (x.1, x.2, L, false)

def movedPalm (x : S08.DecoratedPalmPoint) (p : Fin 3 → ST2.Sphere) : S08.DecoratedPalmPoint :=
  let M := ST2.normalizingMap p
  (ST2.resampledState x.1 p, ST3.mapCollection M.symm x.2.1,
    x.2.2.1.map M.symm, decide (M OnePoint.infty ∈ S08.sideDomain x.2.2.1 x.2.2.2))

def palmRefresh (x : S08.DecoratedPalmPoint) : Measure S08.DecoratedPalmPoint :=
  (ST2.threeAreaMarks (x.1.2 : Measure ST2.Sphere)).map (movedPalm x)

def separatedPairs : Measure (S08.QuantumPair × (Bool → ST3.LoopCollection)) :=
  S08.decoratedPairLaw (S08.separatedQuantumPairLaw 2 S08.criticalPalmConstant)
    (ST3.nestedDiskLaw 1 zero_lt_one)

/-- Glue E5_pair and E5_sphere over their common field, then transport the
independent whole-plane collection by multiplication by the sampled mark.
Use E3_area and E5_valid for existence of charts, without selecting them.
P170Count supplies the counting kernels; disintegrate on finite perimeter
windows. -/
def Gap1 : Prop := S49.E5_pair → S49.E5_sphere → S49.E5_valid → S49.E3_area →
  S49.LoopNames → S43.WholePlaneMobius →
  ∀ J, S49.SphereCut J → S49.PairLaw (1 / Real.pi ^ 2) J →
  ∃ B : Measure BareCut, SFinite B ∧
    B.map Prod.fst = basedPalm ∧ B.map Prod.snd = separatedPairs ∧
    ∀ᵐ b ∂B, ∃ e, S08.CutRecord.Valid 2 (withCharts b e)

/-- Code the valid-chart relation as the projection of a Borel relation.
Use continuous maps on compact disks for the chart witnesses, countably many
field evaluations, equality of finite measures, and countable maps witnessing
the occurrence equivalences in InteriorDecoration (S08DefsCuts.lean).
P189Borel supplies the standard Borel spaces; N79_1Select supplies selection.
No law, normalization, or resampling is involved. -/
def Gap2 : Prop := ∃ Q : Set ((BareCut × (Bool → S08.SphereClosureMap)) × (ℕ → ℕ)),
  MeasurableSet Q ∧ ∀ b e, S08.CutRecord.Valid 2 (withCharts b e) ↔
    ∃ w, ((b, e), w) ∈ Q

/-- Lift three fresh area marks to valid records. Compose their closed charts
with the inverse normalizing map, keeping the pair and its interior loops.
Only preservation, not evaluation of basedPalm, is here. -/
def Gap3 : Prop := S01.U2_4_Resampling → S49.LoopNames → S43.WholePlaneMobius →
  ∀ J : Measure S08.CutRecord, SFinite J → J.map Prod.fst = basedPalm →
    (∀ᵐ r ∂J, r.Valid 2) →
    ∃ J' : Measure S08.CutRecord,
      J'.map Prod.fst = basedPalm.bind palmRefresh ∧
      J'.map pairRead = J.map pairRead ∧ (∀ᵐ r ∂J', r.Valid 2)

/-- Compute the refreshed based count. Exchange the old and new triples by
P49ResamplingAlgebra and stationarity, transporting the independent CLE by
S43.WholePlaneMobius. P170.decorated_lintegral and the two ordered sides
give v(1-v) for each Boolean value, hence weight 2v(1-v) against fairSide. -/
def Gap4 : Prop := S01.U2_4_Resampling → S49.LoopNames → S43.WholePlaneMobius →
  basedPalm.bind palmRefresh = S08.criticalDecoratedPalm.withDensity
    (fun x => S08.separationWeight (S08.sideArea (S08.forgetPalm x)))

/-- Positivity before tilting. Use critical full support (P54Support) and the
two nonempty open Jordan sides (P192Intrinsic); transfer the almost-sure
simple, pole-avoiding CLE property through P170.decorated_lintegral.
The complementary side has positive mass, so each side is below one. -/
def Gap5 : Prop := ∀ᵐ x ∂S08.criticalDecoratedPalm,
  0 < S08.sideArea (S08.forgetPalm x) ∧ S08.sideArea (S08.forgetPalm x) < 1

theorem select_charts (h : Gap2) (B : Measure BareCut) (hB : SFinite B)
    (hv : ∀ᵐ b ∂B, ∃ e, S08.CutRecord.Valid 2 (withCharts b e)) :
    ∃ e : BareCut → (Bool → S08.SphereClosureMap), Measurable e ∧
      ∀ᵐ b ∂B, S08.CutRecord.Valid 2 (withCharts b (e b)) := by
  let := hB
  have := P189.state_standard
  have := P189.closure_standard
  have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨Q, hQ, hcode⟩ := h
  obtain ⟨e, he, hsel⟩ := IGBlueprint.Lib.N79_1Select.exists_select hQ (sfiniteSeq B)
  have hs : ∀ᵐ b ∂B, (∃ e w, ((b, e), w) ∈ Q) → ∃ w, ((b, e b), w) ∈ Q := by
    rw [← sum_sfiniteSeq B]
    exact Measure.ae_sum_iff.2 hsel
  refine ⟨e, he, ?_⟩
  filter_upwards [hs, hv] with b hb hvb
  obtain ⟨e', he'⟩ := hvb
  exact (hcode b (e b)).2 (hb ⟨e', (hcode b e').1 he'⟩)

theorem chart_lift (h : Gap2) (B : Measure BareCut) (hB : SFinite B)
    (hv : ∀ᵐ b ∂B, ∃ e, S08.CutRecord.Valid 2 (withCharts b e)) :
    ∃ J : Measure S08.CutRecord, SFinite J ∧
      J.map Prod.fst = B.map Prod.fst ∧ J.map pairRead = B.map Prod.snd ∧
      ∀ᵐ r ∂J, r.Valid 2 := by
  let := hB
  have := P189.state_standard
  have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have : StandardBorelSpace S04.StripField := LQGMetric.standardBorelSpace_distOn _
  have := P189.record_standard
  obtain ⟨e, he, hv⟩ := select_charts h B hB hv
  let T : BareCut → S08.CutRecord := fun b => withCharts b (e b)
  have hT : AEMeasurable T B :=
    measurable_fst.aemeasurable.prodMk
      (measurable_snd.fst.aemeasurable.prodMk
        (he.aemeasurable.prodMk measurable_snd.snd.aemeasurable))
  refine ⟨B.map T, inferInstance, ?_, ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hT]
    rfl
  · rw [AEMeasurable.map_map_of_aemeasurable measurable_pairRead.aemeasurable hT]
    rfl
  · rcases isEmpty_or_nonempty BareCut with hB0 | hB0
    · have : B = 0 := Subsingleton.elim _ _
      simp [this]
    · exact MoT.S15O3.ae_map_law hT hv

theorem E5_cut_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4)
    (hp : S49.E5_pair) (hs : S49.E5_sphere) (hv : S49.E5_valid) (ha : S49.E3_area)
    (hn : S49.LoopNames) (hm : S43.WholePlaneMobius) (hr : S01.U2_4_Resampling) :
    S49.E5_cut := by
  rintro ⟨J, hJ, hpair⟩
  obtain ⟨B, hB, hfst, hsnd, hval⟩ := h1 hp hs hv ha hn hm J hJ hpair
  obtain ⟨K, hK, hKfst, hKsnd, hKval⟩ := chart_lift h2 B hB hval
  obtain ⟨K', hK'fst, hK'snd, hK'val⟩ := h3 hr hn hm K hK (hKfst.trans hfst) hKval
  exact ⟨K', hK'fst.trans (h4 hr hn hm), hK'snd.trans (hKsnd.trans hsnd),
    hK'val, measurable_fst.aemeasurable, measurable_pairRead.aemeasurable⟩

theorem E5_identity_plan (h5 : Gap5) : S49.E5_identity := identity_of_positive h5

end CriticalFK.P623

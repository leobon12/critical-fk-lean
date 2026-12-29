import CriticalFK.P564KeyBorel
import CriticalFK.P564Along
import CriticalFK.P564Tapes
import CriticalFK.I01StatementsPrimary
import CriticalFK.I01StatementsCoupling
import CriticalFK.I01StatementsBlockExtraction
import CriticalFK.I01TopActual7

/-! Borel facts at finite sizes from four named statements, and the joint reading of one marked
map, split into axes with payloads and the rest. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P564
open I01

section Defs
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
  (c : FiniteChartCode)

/-- Axes and payloads of the blocks at size number j. -/
def finiteRead (j : ℕ) (z : Ω × MosaicMarks) : ChartScales × (Fin c.blocks → BlockPayload) :=
  ((finiteChartCut c (p.finite j z.1) (p.scale j) z.2).1,
    fun b => (actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)).2)

/-- The same from the raw key and the tapes of the kept disks. -/
def keptRead (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b) (k : RawChartKey c)
    (w : Fin c.blocks → BlockSeeds) : ChartScales × (Fin c.blocks → BlockPayload) :=
  (keyScales c P k,fun b => blockPayload (k.1 b) (w b) P (r b))

end Defs

theorem keptRead_measurable (hr : BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hb : ∀ b, Measurable (r b)) (k : RawChartKey c) :
    Measurable (keptRead c P r k) := by
  have h1 : ∀ b, Measurable fun w : Fin c.blocks → BlockSeeds =>
      blockPayload (k.1 b) (w b) P (r b) := by
    intro b
    have h2 : Measurable fun z : BlockAtom c b × BlockSeeds => blockPayload z.1 z.2 P (r b) :=
      measurable_snd.comp (hr.1 c b P (r b) (hb b))
    have h3 : Measurable fun w : Fin c.blocks → BlockSeeds => (k.1 b,w b) :=
      measurable_const.prodMk (measurable_pi_apply b)
    have h5 := comp_at h2 (fun w : Fin c.blocks → BlockSeeds => (k.1 b,w b)) h3
    exact h5
  have h4 : Measurable fun w : Fin c.blocks → BlockSeeds => fun b =>
      blockPayload (k.1 b) (w b) P (r b) := measurable_pi_iff.2 h1
  exact measurable_const.prodMk h4

theorem finitePrimary_measurable (hf : FiniteFanRealization) {P : ℝ} (hP : 0 < P) :
    Measurable fun y : PalmSample => finitePrimary y P (pairAreaUnit P) := by
  have := (hf P hP).2.1
  obtain ⟨z,hz⟩ := (hf P hP).2.2.exists
  exact measurable_pi_iff.2 hz.2.1

section Borel
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {c : FiniteChartCode}
  {j : ℕ} (hp : Measurable (p.finite j))
include hp

theorem sample_measurable : Measurable fun z : Ω × MosaicMarks => (p.finite j z.1,z.2) :=
  (hp.comp measurable_fst).prodMk measurable_snd

theorem finiteKey_measurable : Measurable (finiteKey p c j) :=
  (rawChartKey_measurable c (p.scale j)).comp (sample_measurable hp)

theorem finiteJoint_measurable (hs : 0 < p.scale j) (hf : FiniteFanRealization)
    (hr : BlockReadoutBorel) (hc : ChartCutBorel) (hF : F.Borel) :
    Measurable (finiteJointAt p F c j) := by
  have hm := sample_measurable hp
  have h1 := comp_at (finitePrimary_measurable hf hs) (fun z : Ω × MosaicMarks => p.finite j z.1)
    (hp.comp measurable_fst)
  have h2 : ∀ b, Measurable fun z : Ω × MosaicMarks =>
      actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b) := by
    intro b
    have h4 := comp_at (hr.2 c b (p.scale j) (F j c b) (hF j c b))
      (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) hm
    exact h4
  have h3 := comp_at (hc c (p.scale j)) (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) hm
  exact h1.prodMk ((measurable_pi_iff.2 h2).prodMk h3)

end Borel

instance outsideRest_nonempty : Nonempty OutsideRest :=
  ⟨(fun _ _ => freshMode, fun _ => freshMode, fun _ => S12.emptyPrimary)⟩

/-- From the joint reading to (axes, payloads) and the rest. -/
def splitJoint (c : FiniteChartCode) (e : BlockJoint c) :
    (ChartScales × (Fin c.blocks → BlockPayload)) × OutsideRest :=
  ((e.2.2.1, fun b => (e.2.1 b).2), (outsideOf c e.2.2).2)

theorem splitJoint_continuous (c : FiniteChartCode) : Continuous (splitJoint c) := by
  have hcut : Continuous fun e : BlockJoint c => e.2.2 := continuous_snd.comp continuous_snd
  have hpay : Continuous fun e : BlockJoint c => e.2.1 := continuous_fst.comp continuous_snd
  have hmode : Continuous fun e : BlockJoint c => e.2.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp hcut)
  have htree : Continuous fun e : BlockJoint c => e.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp hcut)
  refine ((continuous_fst.comp hcut).prodMk (continuous_pi fun b =>
    continuous_snd.comp ((continuous_apply b).comp hpay))).prodMk
    ((continuous_pi fun b => ?_).prodMk
      (((continuous_apply none).comp hmode).prodMk ((continuous_apply none).comp htree)))
  by_cases h : b < c.blocks
  · simp only [h, dite_true]
    exact (continuous_apply (some ⟨b,h⟩)).comp hmode
  · simp only [h, dite_false]
    exact continuous_const

theorem splitJoint_measurable (c : FiniteChartCode) : Measurable (splitJoint c) := by
  have hcut : Measurable fun e : BlockJoint c => e.2.2 := measurable_snd.comp measurable_snd
  have hpay : Measurable fun e : BlockJoint c => e.2.1 := measurable_fst.comp measurable_snd
  exact ((measurable_fst.comp hcut).prodMk (measurable_pi_iff.2 fun b =>
    measurable_snd.comp ((measurable_pi_apply b).comp hpay))).prodMk
    (measurable_snd.comp ((measurable_outsideOf c).comp hcut))

end CriticalFK.P564

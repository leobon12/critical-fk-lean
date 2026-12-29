import CriticalFK.F13EmbeddedCompact
import CriticalFK.F13Separable
import CriticalFK.ST3Sphere
import Mathlib.Topology.Sequences

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

noncomputable section

namespace CriticalFK.F13

/-- Coordinates in the maximum product metric, from ST3's sum metric. -/
def graphCoordinates (p : ST3.GraphPoint) : (ST3.Sphere × ST3.Sphere) × ℝ :=
  ((p.first, p.second), p.height)

theorem graphCoordinates_lipschitz : LipschitzWith 1 graphCoordinates := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change max (max (dist p.first q.first) (dist p.second q.second))
    |(p.height : ℝ) - q.height| ≤
      1 * (dist p.first q.first + dist p.second q.second + |(p.height : ℝ) - q.height|)
  rw [one_mul, max_le_iff, max_le_iff]
  have h₁ := dist_nonneg (x := p.first) (y := q.first)
  have h₂ := dist_nonneg (x := p.second) (y := q.second)
  have h₃ := abs_nonneg ((p.height : ℝ) - q.height)
  constructor
  · constructor <;> linarith
  · linarith

def coordinateGraph (K : ST3.DistanceGraph) : NonemptyCompacts ((ST3.Sphere × ST3.Sphere) × ℝ) :=
  K.map graphCoordinates graphCoordinates_lipschitz.continuous

theorem coordinateGraph_continuous : Continuous coordinateGraph :=
  graphCoordinates_lipschitz.continuous.nonemptyCompacts_map

/-- The data specify the entire embedded carrier, including points of zero mass. -/
def RepresentsEmbedded (a : ST3.AreaMeasure) (K : ST3.DistanceGraph)
    (X : CompactMM.{0}) : Prop :=
  IsProbabilityMeasure X.measure ∧ ∃ i : X → ST3.Sphere,
    Continuous i ∧ Function.Injective i ∧ X.measure.map i = (a : Measure ST3.Sphere) ∧
      distanceGraph i dist = (coordinateGraph K : Set ((ST3.Sphere × ST3.Sphere) × ℝ))

/-- Valid probability area / compact distance graph pairs, with the subspace topology
and its Borel sigma algebra. No measurability of the validity set is assumed. -/
abbrev EmbeddedData := {p : ST3.AreaMeasure × ST3.DistanceGraph //
  ∃ X : CompactMM.{0}, RepresentsEmbedded p.1 p.2 X}

instance embeddedDataMeasurable : MeasurableSpace EmbeddedData := borel EmbeddedData
instance embeddedDataBorel : BorelSpace EmbeddedData := ⟨rfl⟩

noncomputable def EmbeddedData.space (p : EmbeddedData) : CompactMM.{0} := p.property.choose

theorem EmbeddedData.represents (p : EmbeddedData) :
    RepresentsEmbedded p.val.1 p.val.2 p.space := p.property.choose_spec

noncomputable def embeddedReadout (p : EmbeddedData) : GHPspace.{0} := toGHPspace p.space

/-- The graph and weak area coordinates determine a continuous GHP class. -/
theorem embeddedReadout_continuous_core : Continuous embeddedReadout := by
  apply continuous_iff_seqContinuous.mpr
  intro p q hp
  have hval := continuous_subtype_val.tendsto q |>.comp hp
  have harea := hval.fst_nhds
  have hgraph := coordinateGraph_continuous.tendsto q.val.2 |>.comp hval.snd_nhds
  let η (n : ℕ) : ProbabilityMeasure (p n).space := ⟨(p n).space.measure, (p n).represents.1⟩
  let ν : ProbabilityMeasure q.space := ⟨q.space.measure, q.represents.1⟩
  choose i hi hinj hμ hg using fun n => (p n).represents.2
  obtain ⟨j, hj, hjinj, hν, hgj⟩ := q.represents.2
  apply (toGHPspace_tendsto_iff_core (fun n => (p n).space) q.space).mpr
  apply compact_embedded_ghp_convergence j hj hjinj i hi η ν
  · have eμ (n : ℕ) : (η n).map (i n) = (p n).val.1 := Subtype.ext (hμ n)
    have eν : ν.map j = q.val.1 := Subtype.ext hν
    simp only [eμ, eν]
    convert! harea using 1
  · simp only [hg, hgj]
    exact tendsto_iff_edist_tendsto_0.mp hgraph

theorem embeddedReadout_measurable_core : Measurable embeddedReadout :=
  embeddedReadout_continuous_core.measurable

/-- Independence of the representative chosen by the readout. -/
theorem embeddedReadout_eq (p : EmbeddedData) (X : CompactMM.{0})
    (hX : RepresentsEmbedded p.val.1 p.val.2 X) : embeddedReadout p = toGHPspace X := by
  obtain ⟨j, hj, hinj, hμ, hg⟩ := hX.2
  obtain ⟨i, hi, hiinj, hν, hgi⟩ := p.represents.2
  let η : ProbabilityMeasure p.space := ⟨p.space.measure, p.represents.1⟩
  let ν : ProbabilityMeasure X := ⟨X.measure, hX.1⟩
  have h := compact_embedded_ghp_convergence j hj hinj (fun _ => i) (fun _ => hi)
    (fun _ => η) ν (by
      have he : η.map i = ν.map j := Subtype.ext (hν.trans hμ.symm)
      simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ν.map j) atTop (𝓝 (ν.map j))))
    (by simp only [hgi, hg, hausdorffEDist_self]; exact tendsto_const_nhds)
  exact tendsto_nhds_unique tendsto_const_nhds
    ((toGHPspace_tendsto_iff_core (fun _ => p.space) X).mpr h)

end CriticalFK.F13

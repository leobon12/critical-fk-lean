import CriticalFK.P927Coordinates

/-! The branch assembly separates good marks from the total empty-geometry case. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P927
open S05 S07 P474

/-- Universal measurability of a total limit along a jointly Borel set of times.
Both the bottom-filter and the nonconvergent cases use Lean's actual fallbacks. -/
def TotalIncomingLimit : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X), IsFiniteMeasure μ →
  ∀ (I : X → Set ℝ≥0) (σ : X → ℝ≥0) (f : X → ℝ≥0 → ℂ),
    MeasurableSet {p : X × ℝ≥0 | p.2 ∈ I p.1} → Measurable σ →
    Measurable (Function.uncurry f) → (∀ x s, s ∈ I x → s < σ x) →
    (∀ x, 0 < σ x) →
    AEMeasurable (fun x => limUnder (𝓝[I x] (σ x)) (f x)) μ

/-- The only exploration coordinate still needed on good marks. -/
def TameOffspringReader : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (P : TameSamples X),
    (∀ x, S44.Steady (P.geo x)) → ∀ γ (μ : Measure X), IsFiniteMeasure μ →
    AEMeasurable (fun x => (run γ (P.disk x) (P.geo x)).offspring) μ

/-- This keeps the actual invalid-mark reader, including any time-zero records. -/
def InvalidMarkReader : Prop :=
  ∀ μ : Measure {d : MarkedD | ¬ P112.Marks d}, IsFiniteMeasure μ →
    AEMeasurable (fun d => run 2 d.val emptyGeometry) μ

def goodSeeds : Set BranchSeed := {p | P112.Marks p.1}

theorem measurableSet_marks : MeasurableSet {d : MarkedD | P112.Marks d} :=
  (P91.measurableSet_circle.preimage measurable_fst.snd).inter
    ((P91.measurableSet_circle.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)

theorem measurableSet_goodSeeds : MeasurableSet goodSeeds :=
  measurableSet_marks.preimage measurable_fst

def goodSamples (ht : S44.Q13_transport) : TameSamples goodSeeds where
  disk p := p.val.1
  geo p := S44.geo p.val.2.1 p.val.1.1.2 p.val.1.2 p.val.2.2
  disk_meas := measurable_subtype_coe.fst
  geo_meas := (P474.measurable_geo ht).comp
    (measurable_subtype_coe.snd.fst.prodMk
      (measurable_subtype_coe.fst.fst.snd.prodMk
        (measurable_subtype_coe.fst.snd.prodMk measurable_subtype_coe.snd.snd)))
  marks p := p.property
  tame p := by
    change P103.Tame (S44.signedExploration _ _ _ _).geometry
    rw [S44.geometry_eq _ _ _ _ p.property]
    exact ⟨(S44.steady_crit _).1, S44.half_crit _⟩

theorem goodSamples_steady (ht : S44.Q13_transport) (p : goodSeeds) :
    S44.Steady ((goodSamples ht).geo p) := S44.steady_signed _ _ _ _

theorem seed_good_aemeasurable (ht : S44.Q13_transport) (ho : TameOffspringReader)
    (μ : Measure goodSeeds) [IsFiniteMeasure μ] :
    AEMeasurable (fun p : goodSeeds => seedReadout p.val) μ := by
  let P := goodSamples ht
  have hc := goodSamples_steady ht
  exact branch_assembly P.disk_meas (run_assembly P hc 2 μ
    (remaining_aemeasurable P (fun p => (hc p).2.2.1) 2 μ)
    (ho _ P hc 2 μ inferInstance))

theorem seed_bad_aemeasurable (hi : InvalidMarkReader)
    (μ : Measure (goodSeedsᶜ : Set BranchSeed)) [IsFiniteMeasure μ] :
    AEMeasurable (fun p : (goodSeedsᶜ : Set BranchSeed) => seedReadout p.val) μ := by
  let d : (goodSeedsᶜ : Set BranchSeed) → {d : MarkedD | ¬ P112.Marks d} :=
    fun p => ⟨p.val.1, p.property⟩
  have hd : Measurable d := measurable_subtype_coe.fst.subtype_mk
  have he := (hi (μ.map d) inferInstance).comp_measurable hd
  have hb := branch_assembly measurable_subtype_coe.fst he
  convert hb using 1
  funext p
  have hp : ¬ S44.GoodMarks p.val.1.1.2 p.val.1.2 := p.property
  simp only [seedReadout, S44.geo, S44.signedExploration,
    S44.signedExplorationFamily, hp, ite_false, Function.comp_def, d]

theorem universal_reader_assembly (ht : S44.Q13_transport)
    (ho : TameOffspringReader) (hi : InvalidMarkReader) : Gap1_repaired := by
  intro μ hμ
  letI := hμ
  have hg : AEMeasurable seedReadout (μ.restrict goodSeeds) :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_goodSeeds).2
      (seed_good_aemeasurable ht ho _)
  have hb : AEMeasurable seedReadout (μ.restrict goodSeedsᶜ) :=
    (aemeasurable_restrict_iff_comap_subtype measurableSet_goodSeeds.compl).2
      (seed_bad_aemeasurable hi _)
  have h := aemeasurable_union_iff.2 ⟨hg, hb⟩
  simpa only [union_compl_self, Measure.restrict_univ] using h

end CriticalFK.P927

import CriticalFK.P1599Defs
import CriticalFK.P539Common
import CriticalFK.P591Reading
import CriticalFK.P505Readout
import LQGMetric.Meas.UM

/-! P1641: the record of an extraction (all finite maps, both charts, embedded input, limit reading) in a standard
Borel space, and the extraction which is rebuilt from the record. An almost sure property passes to the law of the
record if it is universally measurable. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1641
open I01 P557 LQGMetric

abbrev Charts := ChartStage × ChartStage
abbrev Stage := PalmSample × Charts
abbrev Rec := (ℕ → Stage) × SurfaceInput × (ℕ → ℝ)

instance chart_topology : TopologicalSpace ChartStage := inferInstanceAs (TopologicalSpace SphereContinuous)
instance chart_borel : BorelSpace ChartStage := ⟨rfl⟩
instance chart_polish : PolishSpace ChartStage := inferInstanceAs (PolishSpace SphereContinuous)

instance palm_standard : StandardBorelSpace PalmSample := by
  have h (k : ℕ) : StandardBorelSpace (FiniteSample k × ST1.Flag (ST4.size k)) := by
    have h1 : StandardBorelSpace (ST1.Sample (ST4.size k)) := P192.sample_standard _
    have h2 : StandardBorelSpace (FiniteSample k) := inferInstanceAs (StandardBorelSpace (_ × Seeds))
    infer_instance
  exact P192.sigma_standard

instance rec_standard : StandardBorelSpace Rec := inferInstance

/-- A chart as a continuous map. -/
def app (c : ChartStage) : SphereContinuous := c

/-- The homeomorphism of a pair of mutually inverse maps. -/
def homeo (c : Charts) : ST1.Sphere ≃ₜ ST1.Sphere :=
  if h : (∀ z, app c.2 (app c.1 z) = z) ∧ ∀ z, app c.1 (app c.2 z) = z then
    { toFun := app c.1, invFun := app c.2, left_inv := h.1, right_inv := h.2,
      continuous_toFun := (app c.1).continuous
      continuous_invFun := (app c.2).continuous }
  else Homeomorph.refl _

/-- Both directions of a homeomorphism. -/
def pairOf (f : ST1.Sphere ≃ₜ ST1.Sphere) : Charts :=
  ((⟨f,f.continuous⟩ : SphereContinuous),(⟨f.symm,f.symm.continuous⟩ : SphereContinuous))

theorem homeo_pairOf (f : ST1.Sphere ≃ₜ ST1.Sphere) : homeo (pairOf f) = f := by
  have h : (∀ z, app (pairOf f).2 (app (pairOf f).1 z) = z) ∧ ∀ z, app (pairOf f).1 (app (pairOf f).2 z) = z :=
    ⟨fun z => f.symm_apply_apply z,fun z => f.apply_symm_apply z⟩
  unfold homeo
  rw [dite_eq_left h]
  ext z
  rfl

/-- The placement which belongs to a finite map and its chart. -/
def place (s : Stage) : ST1.FlagSphere (ST1.representative s.1.2.1.1.1).1.val ≃ₜ ST1.Sphere :=
  (P539.unif s.1).trans (homeo s.2).symm

section
variable {Ω : Type} [MeasurableSpace Ω]

def stageOf (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : Stage :=
  (x.primary.finite j ω,pairOf (primaryCoordinate x.primary ω j))

def record (x : RawSurfaceData Ω) (ω : Ω) : Rec :=
  (fun j => stageOf x j ω,surfaceInput x ω,(x.primary.limit ω).read)

theorem place_stageOf (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) : place (stageOf x j ω) = x.primary.placement ω j := by
  ext q
  change (homeo (pairOf (primaryCoordinate x.primary ω j))).symm (P539.unif (x.primary.finite j ω) q) = _
  rw [homeo_pairOf, Homeomorph.symm_apply_eq, P539.coordinate_eq]
  refine (P539.unif_eq _ q).trans (congrArg _ ?_)
  exact ((x.primary.placement ω j).symm_apply_apply q).symm

theorem record_aemeasurable {x : RawSurfaceData Ω} (hx : IsRawChartExtraction x) :
    AEMeasurable (record x) x.primary.law := by
  have h1 : Measurable fun ω => fun j => stageOf x j ω := measurable_pi_iff.2 fun j =>
    (hx.1.1.1.2.1 j).2.1.prodMk ((hx.2.1 j).1.prodMk (hx.2.1 j).2)
  exact h1.aemeasurable.prodMk ((P589.SurfaceInputMeasurable_of .free Ω x hx).2.prodMk hx.1.1.1.2.2.2.2.2.1.2.2.1.aemeasurable)
end

/-! The cells as closed sets. -/

/-- The closed set with given places. -/
def cellOf (p : ℕ → Bool) : Set ST1.Sphere := {z | ∀ i, z ∈ ballUnion i → p i = true}

theorem exists_small (z : ST1.Sphere) {U : Set ST1.Sphere} (hU : IsOpen U) (hz : z ∈ U) :
    ∃ i, z ∈ ballUnion i ∧ ballUnion i ⊆ U := by
  obtain ⟨i,h1,h2⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) hU (singleton_subset_iff.2 hz)
  exact ⟨i,h1 rfl,h2⟩

theorem cellOf_placesOf (C : Set ST1.Sphere) : cellOf (P591.placesOf C) = closure C := by
  ext z
  rw [mem_closure_iff]
  constructor
  · intro h U hU hz
    obtain ⟨i,h1,h2⟩ := exists_small z hU hz
    obtain ⟨w,hw,hw'⟩ := of_decide_eq_true (h i h1)
    exact ⟨w,h2 hw',hw⟩
  · intro h i hi
    obtain ⟨w,hw,hw'⟩ := h _ (P591.ballUnion_open i) hi
    exact decide_eq_true ⟨w,hw',hw⟩

theorem placesOf_closure (C : Set ST1.Sphere) : P591.placesOf (closure C) = P591.placesOf C := by
  funext i
  refine decide_eq_decide.2 ?_
  exact closure_inter_open_nonempty_iff (P591.ballUnion_open i)

/-! The rebuilt extraction. -/

/-- The limit coordinates. `inherited` is never empty: then freshness is a function of the tree and as rare as possible.
The routes to further targets are asked to be a Borel function of the tree only: a constant path serves. -/
def limitOf (e : Rec) : PrimaryLimit where
  tree := e.2.1.1
  route _ _ _ := GMCTilings.stepPath 1 fun _ => 0
  cell a := cellOf (e.2.1.2.2 a)
  inherited _ := some ⟨0,1⟩
  ordinary _ := univ
  targets a i := limsup (fun j => finitePrimaryTarget (e.1 j).1 a i) atTop
  sources n := limsup (fun j => finitePrimarySource (e.1 j).1 (addressAt n)) atTop
  read := e.2.2

/-- The extraction which is read from the record; P are the perimeters, ν is the law of the record. -/
def copy (P : ℕ → ℝ) (ν : Measure Rec) : RawSurfaceData Rec where
  primary :=
    { law := ν
      scale := P
      finite j e := (e.1 j).1
      limit := limitOf
      placement e j := place (e.1 j) }
  sphere e := e.2.1.2.1.1
  height e := e.2.1.2.1.2

/-! Transfer of almost sure properties. -/

theorem transfer {Ω V : Type} [MeasurableSpace Ω] [MeasurableSpace V] {μ : Measure Ω} [IsFiniteMeasure μ] {Φ : Ω → V}
    (hΦ : AEMeasurable Φ μ) {P : V → Prop} (hP : UMeasurableSet {v | P v}) (h : ∀ᵐ ω ∂μ, P (Φ ω)) :
    ∀ᵐ v ∂μ.map Φ, P v := by
  have hn : NullMeasurableSet {v | ¬ P v} (μ.map Φ) := (hP.nullMeasurableSet _).compl
  obtain ⟨t,ht,hm,he⟩ := hn.exists_measurable_subset_ae_eq
  rw [ae_iff, ← measure_congr he, Measure.map_apply_of_aemeasurable hΦ hm]
  exact measure_mono_null (fun ω hω => ht hω) (ae_iff.1 h)

end CriticalFK.P1641

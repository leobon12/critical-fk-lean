import CriticalFK.F13MeshReadout
import CriticalFK.F13LawTransfer

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped NNReal

noncomputable section
namespace CriticalFK.F13

local instance : PolishSpace ST3.JointState := ST3.jointState_polish
local instance : SecondCountableTopology ST3.LoopCollection := ST3.collection_secondCountable

/-- Retain the same area and loops together with the measured metric class. -/
abbrev GHPJointData := GHPspace.{0} × ST3.AreaMeasure × ST3.LoopCollection

/-- Attach a measurable metric class on the original sample space. -/
def withGHP {E : Type*} [MeasurableSpace E] (X : ST3.RandomElement E)
    (v : X.Sample → GHPspace.{0}) (hv : @Measurable _ _ X.sampleMeasurable _ v) :
    ST3.RandomElement (E × GHPspace.{0}) where
  Sample := X.Sample
  sampleMeasurable := X.sampleMeasurable
  probability := X.probability
  value := fun ω => (X.value ω, v ω)
  measurable_value := X.measurable_value.prodMk hv

def zeroMesh (x : ST3.JointState) : ST3.JointWithMesh := (x, 0)

theorem zeroMesh_continuous : Continuous zeroMesh := continuous_id.prodMk continuous_const

def jointGHPReadout (p : ST3.JointWithMesh × GHPspace.{0}) : GHPJointData :=
  (p.2, ST3.jointArea p.1.1, ST3.jointLoops p.1.1)

theorem jointGHPReadout_continuous : Continuous jointGHPReadout :=
  continuous_snd.prodMk
    ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_snd).comp (continuous_fst.comp continuous_fst)))

def ghpJointRandom (X : ST3.RandomElement ST3.JointWithMesh)
    (v : X.Sample → GHPspace.{0}) (hv : @Measurable _ _ X.sampleMeasurable _ v) :
    ST3.RandomElement GHPJointData :=
  (withGHP X v hv).map jointGHPReadout jointGHPReadout_continuous.measurable

theorem withGHP_fst_law {E : Type*} [MeasurableSpace E] (X : ST3.RandomElement E)
    (v : X.Sample → GHPspace.{0}) (hv : @Measurable _ _ X.sampleMeasurable _ v) :
    ((withGHP X v hv).map Prod.fst measurable_fst).law = X.law := by
  letI := X.sampleMeasurable
  apply Subtype.ext
  rfl

/-- The law form of the page-5 deterministic argument. The input is exactly
ST3's joint area/graph/loops/mesh state; vertex areas may differ from flag areas
by the mesh. All geometric validity conditions are on the sample spaces. -/
theorem corollary13_inLaw_core (X : ℕ → ST3.RandomElement ST3.JointWithMesh)
    (Y : ST3.RandomElement ST3.JointState)
    (v : ∀ n, (X n).Sample → GHPspace.{0}) (w : Y.Sample → GHPspace.{0})
    (hv : ∀ n, @Measurable _ _ (X n).sampleMeasurable _ (v n))
    (hw : @Measurable _ _ Y.sampleMeasurable _ w)
    (hfinite : ∀ n, ∀ᵐ ω ∂((X n).probability : @Measure (X n).Sample (X n).sampleMeasurable),
      MeshRepresents ((X n).value ω) (v n ω))
    (hlimit : ∀ᵐ ω ∂(Y.probability : @Measure Y.Sample Y.sampleMeasurable),
      LimitRepresents (Y.value ω) (w ω))
    (hjoint : ST3.JointConvergenceWithMesh X Y) :
    ST3.ConvergesInLaw (fun n => ghpJointRandom (X n) (v n) (hv n))
      (ghpJointRandom (Y.map zeroMesh zeroMesh_continuous.measurable) w hw) := by
  let U (n : ℕ) := withGHP (X n) (v n) (hv n)
  let V := withGHP (Y.map zeroMesh zeroMesh_continuous.measurable) w hw
  have hinput : ST3.ConvergesInLaw (fun n => (U n).map Prod.fst measurable_fst)
      (V.map Prod.fst measurable_fst) := by
    change Tendsto (fun n => (X n).law) atTop
      (𝓝 (Y.map zeroMesh zeroMesh_continuous.measurable).law)
    have he : (Y.map zeroMesh zeroMesh_continuous.measurable).law = Y.law.map zeroMesh := by
      letI := Y.sampleMeasurable
      apply Subtype.ext
      exact (Measure.map_map zeroMesh_continuous.measurable Y.measurable_value).symm
    rw [he]
    exact hjoint
  have hUV : ST3.ConvergesInLaw U V := by
    apply relation_law_transfer U V {p | MeshRepresents p.1 p.2}
      {p | p.1.2 = 0 ∧ LimitRepresents p.1.1 p.2}
    · intro a b x y hab hxy ha
      have hx : x = (x.1, (0 : ℝ≥0)) := Prod.ext rfl hxy.1
      rw [hx] at ha
      exact meshRepresents_tendsto a b x.1 y hab hxy.2 ha
    · exact hfinite
    · exact hlimit.mono fun ω hω => ⟨rfl, hω⟩
    · exact hinput
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => (U n).law) V.law hUV jointGHPReadout_continuous
  have he (Z : ST3.RandomElement (ST3.JointWithMesh × GHPspace.{0})) :
      (Z.map jointGHPReadout jointGHPReadout_continuous.measurable).law =
        Z.law.map jointGHPReadout := by
    letI := Z.sampleMeasurable
    apply Subtype.ext
    exact (Measure.map_map jointGHPReadout_continuous.measurable Z.measurable_value).symm
  simpa only [ST3.ConvergesInLaw, ghpJointRandom, he, U, V] using hmap

end CriticalFK.F13

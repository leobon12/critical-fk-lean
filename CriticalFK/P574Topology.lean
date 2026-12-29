import CriticalFK.I01StatementsActual10
import CriticalFK.P397Tangent
import CriticalFK.F04StandardBorel
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The spaces of tangent readings: metrizable, second countable, Borel; the main part of a
joint limit is a main tangent limit. -/
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P574

section structure_spaces
variable {S Y : Type*} [tY : TopologicalSpace Y] [mY : MeasurableSpace Y]

lemma borel_induced [BorelSpace Y] (f : S → Y) :
    @BorelSpace S (TopologicalSpace.induced f tY) (MeasurableSpace.comap f mY) := by
  let _ := TopologicalSpace.induced f tY
  let _ := MeasurableSpace.comap f mY
  refine ⟨?_⟩
  rw [BorelSpace.measurable_eq (α := Y), ← borel_comap]
end structure_spaces

def tangentTuple (w : S20.TangentRecord) := (w.windows, w.offsets, w.oscillation)

lemma tangent_inducing : IsInducing tangentTuple := ⟨rfl⟩
lemma tangent_injective : Function.Injective tangentTuple := by
  rintro ⟨w,o,s⟩ ⟨w',o',s'⟩ h
  simpa [tangentTuple] using h
def tangentHomeo : S20.TangentRecord ≃ₜ
    ((ℕ → Bool → S08.VectorPath) × (ℕ → Bool → Fin 2 → EReal) × (ℕ → ℝ≥0∞)) :=
  Equiv.toHomeomorphOfIsInducing
    ⟨tangentTuple, fun y => ⟨y.1,y.2.1,y.2.2⟩, fun _ => rfl, fun _ => rfl⟩ tangent_inducing

instance tangent_metr : PseudoMetrizableSpace S20.TangentRecord :=
  tangent_inducing.pseudoMetrizableSpace
instance tangent_sc : SecondCountableTopology S20.TangentRecord :=
  tangent_inducing.secondCountableTopology
instance tangent_t2 : T2Space S20.TangentRecord := tangentHomeo.symm.t2Space
instance tangent_borel : BorelSpace S20.TangentRecord := P397.tangent_borel

instance : DiscreteTopology S20.TransferKind := ⟨rfl⟩
instance : Finite S20.TransferKind :=
  Finite.of_injective (β := Fin 5) (fun k => match k with
    | .none => 0 | .positive => 1 | .negative => 2 | .initialWall => 3 | .survivor => 4)
    (by intro a b h; cases a <;> cases b <;> simp_all)
instance : BorelSpace S20.TransferKind := ⟨by
  rw [borel_eq_top_of_discrete]; rfl⟩

lemma helper_inducing : IsInducing I01.HelperReading.tuple := ⟨rfl⟩
def helperHomeo : I01.HelperReading ≃ₜ (S20.TangentRecord × Bool × ℝ≥0∞ × EReal × ℝ≥0∞ ×
    ℝ≥0∞ × ℝ≥0∞ × (Fin 2 → ℝ≥0∞) × ℝ≥0∞) :=
  Equiv.toHomeomorphOfIsInducing
    ⟨I01.HelperReading.tuple, fun ⟨a,b,c,d,e,f,g,h,i⟩ => ⟨a,b,c,d,e,f,g,h,i⟩,
      fun _ => rfl, fun _ => rfl⟩ helper_inducing
instance : PseudoMetrizableSpace I01.HelperReading := helper_inducing.pseudoMetrizableSpace
instance : SecondCountableTopology I01.HelperReading := helper_inducing.secondCountableTopology
instance : T2Space I01.HelperReading := helperHomeo.symm.t2Space
instance : BorelSpace I01.HelperReading := borel_induced _

lemma aperture_inducing {d : ℕ} : IsInducing (I01.ApertureReading.tuple (d := d)) := ⟨rfl⟩
def apertureHomeo (d : ℕ) : I01.ApertureReading d ≃ₜ
    (S20.TransferKind × ℝ≥0∞ × (ℕ → ℝ≥0∞) × (Fin (2*d) → I01.HelperReading)) :=
  Equiv.toHomeomorphOfIsInducing
    ⟨I01.ApertureReading.tuple, fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩, fun _ => rfl, fun _ => rfl⟩
    aperture_inducing
instance {d : ℕ} : PseudoMetrizableSpace (I01.ApertureReading d) :=
  aperture_inducing.pseudoMetrizableSpace
instance {d : ℕ} : SecondCountableTopology (I01.ApertureReading d) :=
  aperture_inducing.secondCountableTopology
instance {d : ℕ} : T2Space (I01.ApertureReading d) := (apertureHomeo d).symm.t2Space
instance {d : ℕ} : BorelSpace (I01.ApertureReading d) := borel_induced _

lemma base_inducing {d : ℕ} : IsInducing (I01.BaseReading.tuple (d := d)) := ⟨rfl⟩
def baseHomeo (d : ℕ) : I01.BaseReading d ≃ₜ
    (S20.TangentRecord × (Fin 2 → Bool → I01.ApertureReading d)) :=
  Equiv.toHomeomorphOfIsInducing
    ⟨I01.BaseReading.tuple, fun ⟨a,b⟩ => ⟨a,b⟩, fun _ => rfl, fun _ => rfl⟩ base_inducing
instance {d : ℕ} : PseudoMetrizableSpace (I01.BaseReading d) :=
  base_inducing.pseudoMetrizableSpace
instance {d : ℕ} : SecondCountableTopology (I01.BaseReading d) :=
  base_inducing.secondCountableTopology
instance {d : ℕ} : T2Space (I01.BaseReading d) := (baseHomeo d).symm.t2Space
instance base_borel {d : ℕ} : BorelSpace (I01.BaseReading d) := borel_induced _

lemma continuous_main {d : ℕ} : Continuous (I01.BaseReading.main (d := d)) :=
  continuous_fst.comp (baseHomeo d).continuous
lemma continuous_mainArray {d : ℕ} :
    Continuous (fun (x : I01.PassageArray d) h a => (x h a).main) :=
  continuous_pi fun h => continuous_pi fun a =>
    continuous_main.comp ((continuous_apply a).comp (continuous_apply h))

lemma weak_map {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν)
    {g : X → Y} (hg : Continuous g) :
    S03.WeakLimit (fun n => (μ n).map g) (ν.map g) := by
  have : ∀ n, IsFiniteMeasure (μ n) := h.1
  have : IsFiniteMeasure ν := h.2.1
  refine ⟨fun n => inferInstance, inferInstance, fun f => ?_⟩
  simp only [integral_map hg.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h.2.2 (f.compContinuous ⟨g, hg⟩)

/-- The sample of the main experiment has the same differences as `labelPath`. -/
lemma observe_labelPath (z : I01.FiniteBalancedSample) (t : ℤ) (r P : ℝ) :
    S20.observeTangent (I01.labelPath z) t r P = S20.observeTangent z.path t r P := by
  unfold S20.observeTangent
  simp only [I01.labelPath_difference]

instance uniform_sfinite {A : Type*} [MeasurableSpace A] (s : Finset A) :
    IsFiniteMeasure (S20.uniformOn s) := by
  refine ⟨?_⟩
  rw [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top

lemma typical_marginal (hL : CriticalFK.I01.HelperLiftMarginal) (c : S20.ScaleParameters)
    (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ) :
    (S20.typicalLaw c (I01.helperExperiment c buffers s interval) n).map
      (fun x => ((x.1.1.main,x.1.2),x.2)) =
    S20.typicalLaw c (I01.mainExperiment c buffers s interval) n := by
  unfold S20.typicalLaw
  rw [← hL c buffers s interval n]
  have h := Measure.map_prod_map
    (S20.liftedLaw c (I01.helperExperiment c buffers s interval) n)
    (S20.uniformOn (S20.logLevels c ((I01.helperExperiment c buffers s interval).parameters n)))
    (f := fun x : I01.HelperSample × (Fin c.moment → ℤ) => (x.1.main,x.2)) (g := id)
    (measurable_of_countable _) measurable_id
  rw [Measure.map_id] at h
  exact h.symm

theorem mainMarginal_of_lift (hL : CriticalFK.I01.HelperLiftMarginal) :
    CriticalFK.I01.PassageMainMarginal := by
  intro c buffers s interval φ ν h
  have hm : Measurable (fun (x : I01.PassageArray c.moment) h a => (x h a).main) :=
    continuous_mainArray.measurable
  have := h.2.1
  refine ⟨h.1, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_⟩
  convert weak_map h.2.2 (continuous_mainArray (d := c.moment)) using 2 with n
  unfold I01.passageArrayLaw I01.mainShiftLaw
  rw [Measure.map_map hm (measurable_of_countable _), ← typical_marginal hL,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext x h a
  simp only [Function.comp_apply, S20.shiftedTangentReading, S20.tangentReading,
    I01.passageReading, observe_labelPath]
  rfl

end CriticalFK.P574

import CriticalFK.P163PathRecords
import CriticalFK.P163RecordMoments
import CriticalFK.P163Cube
import CriticalFK.P190Countable

/-! Weak convergence of the one countable law of compact-prefix records. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
namespace CriticalFK.P163
open S08 InteractingSLE.Supp12.Aux4
attribute [local instance] vectorMetric

def recordIndex : ℕ → RecordIndex := (exists_surjective_nat RecordIndex).choose

lemma recordIndex_surjective : Function.Surjective recordIndex :=
  (exists_surjective_nat RecordIndex).choose_spec

def peelingRecord (P : ℝ) (b : SideLengths) (w : PeelingSequence) (n : ℕ) : ℝ :=
  peelingObservation P b (recordCut (recordIndex n)) (recordTest (recordIndex n)) w

def cornerRecord (v : S07.CornerPath) (n : ℕ) : ℝ :=
  cornerObservation (recordCut (recordIndex n)) (recordTest (recordIndex n)) v

lemma measurable_peelingRecord (P : ℝ) (b : SideLengths) : Measurable (peelingRecord P b) :=
  Measurable.of_eval fun n => measurable_peelingObservation _ _ _
    (continuous_recordTest _).measurable

lemma measurable_cornerRecord : Measurable cornerRecord :=
  Measurable.of_eval fun n => measurable_cornerObservation _
    (continuous_recordTest _).measurable

lemma peelingRecord_mem (P : ℝ) (b : SideLengths) (w : PeelingSequence) (n : ℕ) :
    peelingRecord P b w n ∈ Icc 0 1 := by
  unfold peelingRecord peelingObservation
  rw [Set.indicator_apply]
  split_ifs
  · exact recordTest_mem _ _
  · exact ⟨le_rfl, zero_le_one⟩

lemma cornerRecord_mem (v : S07.CornerPath) (n : ℕ) : cornerRecord v n ∈ Icc 0 1 := by
  unfold cornerRecord cornerObservation
  rw [Set.indicator_apply]
  split_ifs
  · exact recordTest_mem _ _
  · exact ⟨le_rfl, zero_le_one⟩

def finitePeelingRecord (d : ℕ) (P : ℝ) (b : SideLengths) (w : PeelingSequence) :
    cubeI (Fin d) := ⟨fun i => peelingRecord P b w i.val, fun i => peelingRecord_mem _ _ _ _⟩

def finiteCornerRecord (d : ℕ) (v : S07.CornerPath) : cubeI (Fin d) :=
  ⟨fun i => cornerRecord v i.val, fun i => cornerRecord_mem _ _⟩

lemma measurable_finitePeelingRecord (d : ℕ) (P : ℝ) (b : SideLengths) :
    Measurable (finitePeelingRecord d P b) := by
  have hh : Measurable (fun w : PeelingSequence => fun i : Fin d => peelingRecord P b w i.val) :=
    Measurable.of_eval fun i : Fin d =>
      (measurable_pi_apply i.val).comp (measurable_peelingRecord P b)
  exact hh.subtype_mk

lemma measurable_finiteCornerRecord (d : ℕ) : Measurable (finiteCornerRecord d) := by
  have hh : Measurable (fun v : S07.CornerPath => fun i : Fin d => cornerRecord v i.val) :=
    Measurable.of_eval fun i : Fin d =>
      (measurable_pi_apply i.val).comp measurable_cornerRecord
  exact hh.subtype_mk

lemma record_moment_limit (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z)
    (d : ℕ) (k : Fin d → ℕ) :
    Tendsto (fun n => ∫ w, ∏ i : Fin d, peelingRecord (P n) (b n) w i.val ^ k i
      ∂peelingSequenceLaw (b n)) atTop
      (𝓝 (∫ v, ∏ i : Fin d, cornerRecord v i.val ^ k i ∂S07.cornerLaw z)) := by
  exact observation_moment_limit h1 h2 h3 h4 hs Finset.univ
    (fun i : Fin d => recordCut (recordIndex i.val))
    (fun i : Fin d => recordLower (recordIndex i.val))
    (fun i : Fin d => recordUpper (recordIndex i.val))
    (fun _ => recordLower_pos _) (fun _ => recordLower_lt_upper _)
    (fun i : Fin d => recordTest (recordIndex i.val))
    (fun _ => continuous_recordTest _) (fun _ => recordTest_mem _)
    (fun _ => recordTest_support _) k

lemma finite_cube_record_weak (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z)
    (d : ℕ) :
    S03.WeakLimit
      (fun n => (peelingSequenceLaw (b n)).map (finitePeelingRecord d (P n) (b n)))
      ((S07.cornerLaw z).map (finiteCornerRecord d)) := by
  have hp : ∀ n, IsProbabilityMeasure (peelingSequenceLaw (b n)) :=
    fun n => (h4.2.2.1 (b n)).1
  let := hp
  have := (h3.2 z ⟨hs.2.2.1, hs.2.2.2.1⟩).1.1
  apply cube_weak_of_moments
  intro k
  have htest : Continuous (fun x : cubeI (Fin d) => ∏ i, (x : Fin d → ℝ) i ^ k i) := by
    exact continuous_finsetProd _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).pow (k i)
  simp only [integral_map (measurable_finitePeelingRecord d _ _).aemeasurable
    htest.aestronglyMeasurable,
    integral_map (measurable_finiteCornerRecord d).aemeasurable htest.aestronglyMeasurable]
  exact record_moment_limit h1 h2 h3 h4 hs d k

theorem finite_record_weak (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z)
    (d : ℕ) :
    S03.WeakLimit
      (fun n => (peelingSequenceLaw (b n)).map (fun w (i : Fin d) => peelingRecord (P n) (b n) w i.val))
      ((S07.cornerLaw z).map (fun v (i : Fin d) => cornerRecord v i.val)) := by
  have hw := finite_cube_record_weak h1 h2 h3 h4 hs d
  have hp : ∀ n, IsProbabilityMeasure (peelingSequenceLaw (b n)) :=
    fun n => (h4.2.2.1 (b n)).1
  let := hp
  have := (h3.2 z ⟨hs.2.2.1, hs.2.2.2.1⟩).1.1
  have hmP : ∀ n, IsProbabilityMeasure ((peelingSequenceLaw (b n)).map
      (finitePeelingRecord d (P n) (b n))) :=
    fun _ => inferInstance
  let := hmP
  have : IsProbabilityMeasure ((S07.cornerLaw z).map (finiteCornerRecord d)) := inferInstance
  have hm := weak_map_ae_continuous hw (φ := fun x : cubeI (Fin d) => x.val)
    measurable_subtype_coe (Eventually.of_forall fun _ => continuous_subtype_val.continuousAt)
  simpa only [Measure.map_map measurable_subtype_coe (measurable_finitePeelingRecord d _ _),
    Measure.map_map measurable_subtype_coe (measurable_finiteCornerRecord d),
    Function.comp_def, finitePeelingRecord, finiteCornerRecord] using hm

theorem record_weak (h1 : S08.E5_1) (h2 : S08.L5_10e)
    (h3 : S07.L5_1) (h4 : S08.L5_10b)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z) :
    S03.WeakLimit (fun n => (peelingSequenceLaw (b n)).map (peelingRecord (P n) (b n)))
      ((S07.cornerLaw z).map cornerRecord) := by
  have hp : ∀ n, IsProbabilityMeasure (peelingSequenceLaw (b n)) :=
    fun n => (h4.2.2.1 (b n)).1
  let := hp
  have := (h3.2 z ⟨hs.2.2.1, hs.2.2.2.1⟩).1.1
  have hh := P190.CountableObservationTransfer_of (fun _ => ℝ)
    (fun n => (peelingSequenceLaw (b n)).map (peelingRecord (P n) (b n)))
    ((S07.cornerLaw z).map cornerRecord) (fun _ => inferInstance) inferInstance
  have hf : ∀ d, S09.FiniteWeakly
      (fun n => ((peelingSequenceLaw (b n)).map (peelingRecord (P n) (b n))).map
        (fun x (i : Fin d) => x i.val))
      (((S07.cornerLaw z).map cornerRecord).map (fun x (i : Fin d) => x i.val)) := by
    intro d
    have hπ : Measurable (fun x : ℕ → ℝ => fun i : Fin d => x i.val) :=
      Measurable.of_eval fun i => measurable_pi_apply i.val
    simp only [Measure.map_map hπ (measurable_peelingRecord _ _),
      Measure.map_map hπ measurable_cornerRecord, Function.comp_def]
    have hw := finite_record_weak h1 h2 h3 h4 hs d
    refine ⟨hw.1, hw.2.1, fun f hc hb => ?_⟩
    exact hw.2.2 ⟨⟨f, hc⟩, Metric.isBounded_range_iff.mp hb⟩
  have hw := hh hf
  exact ⟨hw.1, hw.2.1, fun f => hw.2.2 f f.continuous f.isBounded_range⟩

#print axioms record_weak
end CriticalFK.P163

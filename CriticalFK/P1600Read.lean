import CriticalFK.P1600Defs
import CriticalFK.P1382Place
import CriticalFK.P589Profiles

/-! P1600: the readings of one stage in all three charts are Borel functions of the stage. In the chart `marks` the stage
uses the marks of its own copy of the sphere. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01

/-- The chart g of a stage, with its own copy of the sphere. -/
def ownMap (g : ReadChart) (s : RawStage) : SphereContinuous :=
  if g = .finite then ContinuousMap.id _ else
    ⟨fun z => gaugeMap g s.2.2.1.1 (s.2.1.2 z), (gaugeMap g s.2.2.1.1).continuous.comp s.2.1.2.continuous⟩

theorem ownMap_raw {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) (j : ℕ) (ω : Ω) :
    ownMap g (rawStage x j ω) = surfaceMap g x ω j := rfl

/-- The finite map of a stage. -/
def mapOf (s : RawStage) : Σ k : ℕ, FiniteSample k := ⟨s.1.1, s.1.2.1⟩

/-- The readings of a stage in the units of size i. -/
def read (g : ReadChart) (T : CostUnits) (i : ℕ) (s : RawStage) : StageValues := fun a q k =>
  (⨅ w : {w : WalkCode // w.Valid (mapOf s).2 ∧ (tests q k).Reads fun t => ownMap g s (walkPoint (mapOf s).2 w t)},
      ENNReal.ofReal ((w.1.steps.length : ℝ) / T.passage a i),
    S15.extremalLength (ENNReal.ofReal (T.length a i) • S15.roundArea)
      {γ | (tests q k).Accepts (S12.curveRead ((ownMap g s).comp γ))})

theorem values_read (g : ReadChart) (T : CostUnits) (r : ℕ → ℕ) (s : ℕ → RawStage) (j : ℕ) :
    valuesOf (fun j => mapOf (s j)) (fun j => ownMap g (s j)) (T.restrict r) j = read g T (r j) (s j) := rfl

theorem sigmaMk_embedding (k : ℕ) : MeasurableEmbedding (Sigma.mk k : _ → PalmSample) := by
  refine ⟨sigma_mk_injective, fun t ht => MeasurableSpace.measurableSet_iInf.1 ht k, fun {t} ht => ?_⟩
  refine MeasurableSpace.measurableSet_iInf.2 fun i => ?_
  let mk : ∀ n, (FiniteSample n × ST1.Flag (ST4.size n)) → PalmSample := fun n p => ⟨n, p⟩
  change MeasurableSet (mk i ⁻¹' (mk k '' t))
  by_cases h : i = k
  · subst h
    have hi : Function.Injective (mk i) := fun a b h => eq_of_heq (Sigma.mk.inj h).2
    rw [preimage_image_eq _ hi]; exact ht
  · have : mk i ⁻¹' (mk k '' t) = ∅ := by
      ext p
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro q - e
      exact h (congrArg Sigma.fst e).symm
    rw [this]; exact MeasurableSet.empty

theorem measurable_ownMap (g : ReadChart) : @Measurable _ _ _ (borel _) (ownMap g) := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  have hf : Measurable fun s : RawStage => s.2.1.2 := measurable_snd.fst.snd
  refine ContinuousMap.measurable_iff_eval.mpr fun z => ?_
  have hz : Measurable fun s : RawStage => s.2.1.2 z := (ContinuousMap.measurable_iff_eval.mp measurable_id z).comp hf
  cases g with
  | finite => simp [ownMap]
  | sphere => simpa [ownMap, gaugeMap] using hz
  | marks =>
    have h1 : Measurable fun s : RawStage => s.2.2.1.1.2 := measurable_snd.snd.fst.fst.snd
    have h2 := P49.measurable_normalizingMap_inverse.comp (h1.prodMk hz)
    simpa [ownMap, gaugeMap, S16.prescribedNormalization, Function.comp_def] using h2

theorem accepted_measurable (g : ReadChart) (q k : ℕ) (w : WalkCode) : MeasurableSet {s : RawStage |
    w.Valid (mapOf s).2 ∧ (tests q k).Reads fun t => ownMap g s (walkPoint (mapOf s).2 w t)} := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  let M : ∀ n : ℕ, Set ((FiniteSample n × ST1.Flag (ST4.size n)) × SphereContinuous) := fun n =>
    {p | w.Valid p.1.1 ∧ (tests q k).Reads fun t => p.2 (walkPoint p.1.1 w t)}
  have hM : ∀ n, MeasurableSet (M n) := fun n => by
    have h1 : Measurable fun p : (FiniteSample n × ST1.Flag (ST4.size n)) × SphereContinuous => p.1.1 :=
      measurable_fst.fst
    have ha := (P502.reads_measurableSet q k).preimage
        (P589.chartWalk_measurable (fun p : (FiniteSample n × ST1.Flag (ST4.size n)) × SphereContinuous => p.1.1) h1 w
          (fun p => p.2) measurable_snd)
    have hv := (P502.valid_measurableSet w).preimage h1
    convert hv.inter ha using 1
    ext p
    change (_ ∧ _) ↔ (_ ∧ _)
    by_cases h : w.Valid p.1.1
    · simp [P589.chartWalk, h]
    · simp [h]
  have hs : Measurable fun s : RawStage => (s.1, ownMap g s) := measurable_fst.prodMk (measurable_ownMap g)
  have e : {s : RawStage | w.Valid (mapOf s).2 ∧ (tests q k).Reads fun t => ownMap g s (walkPoint (mapOf s).2 w t)} =
      (fun s : RawStage => (s.1, ownMap g s)) ⁻¹' ⋃ n, Prod.map (Sigma.mk n) id '' M n := by
    ext s
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro h; exact ⟨s.1.1, (s.1.2, ownMap g s), h, rfl⟩
    · rintro ⟨n, ⟨p, f⟩, hp, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain ⟨⟨m, p'⟩, s2⟩ := s
      obtain ⟨rfl, e3⟩ := Sigma.mk.inj e1
      obtain rfl := eq_of_heq e3
      have e2 : f = _ := e2
      subst e2
      exact hp
  rw [e]
  exact hs (MeasurableSet.iUnion fun n =>
    ((sigmaMk_embedding n).prodMap MeasurableEmbedding.id).measurableSet_image.2 (hM n))

theorem measurable_read (g : ReadChart) {T : CostUnits} (hT : T.Positive) (i a q k : ℕ) :
    Measurable (fun s => (read g T i s a q k).1) ∧ Measurable fun s => (read g T i s a q k).2 := by
  constructor
  · simp only [read, iInf_subtype]
    exact Measurable.iInf fun w => P502.measurable_iInf_prop (accepted_measurable g q k w) measurable_const
  · have e : (fun s => (read g T i s a q k).2) = fun s =>
        P538.bufferedELReader q k (ownMap g s) / ENNReal.ofReal (T.length a i) :=
      funext fun s => P557.extremalLength_unit _ (hT a i).2 _
    rw [e]
    let _ : MeasurableSpace SphereContinuous := borel _
    exact ((P538.bufferedELReader_measurable q k).comp (measurable_ownMap g)).div_const _

/-! All rational threshold tests of all readings. -/

abbrev Query := ReadChart × (ℕ × ℕ × ℕ) × Bool

instance : Countable ReadChart :=
  ⟨⟨fun g => match g with | .sphere => 0 | .marks => 1 | .finite => 2, fun a b h => by cases a <;> cases b <;> simp_all⟩⟩

instance : Encodable (Query × ℚ) := Encodable.ofCountable _

def ask (T : CostUnits) (i : ℕ) (p : Query) (s : RawStage) : ℝ≥0∞ :=
  if p.2.2 then (read p.1 T i s p.2.1.1 p.2.1.2.1 p.2.1.2.2).1 else (read p.1 T i s p.2.1.1 p.2.1.2.1 p.2.1.2.2).2

def readTests (T : CostUnits) (i : ℕ) (s : RawStage) : P1382.Bits := fun n =>
  match (Encodable.decode n : Option (Query × ℚ)) with
  | some p => decide ((Real.toNNReal p.2 : ℝ≥0∞) < ask T i p.1 s)
  | none => false

theorem measurable_ask {T : CostUnits} (hT : T.Positive) (i : ℕ) (p : Query) : Measurable (ask T i p) := by
  obtain ⟨g, ⟨a, q, k⟩, b⟩ := p
  cases b
  · exact (measurable_read g hT i a q k).2
  · exact (measurable_read g hT i a q k).1

theorem measurable_readTests {T : CostUnits} (hT : T.Positive) (i : ℕ) : Measurable (readTests T i) := by
  refine measurable_pi_iff.2 fun n => ?_
  unfold readTests
  cases (Encodable.decode n : Option (Query × ℚ)) with
  | none => exact measurable_const
  | some p =>
    refine measurable_to_bool ?_
    have : (fun s : RawStage => decide ((Real.toNNReal p.2 : ℝ≥0∞) < ask T i p.1 s)) ⁻¹' {true} =
        {s | (Real.toNNReal p.2 : ℝ≥0∞) < ask T i p.1 s} := by ext; simp
    rw [this]
    exact measurableSet_lt measurable_const (measurable_ask hT i p.1)

theorem ask_tendsto {T : CostUnits} {s : ℕ → RawStage} {r : ℕ → ℕ}
    (h : P1382.Settles fun j => readTests T (r j) (s j)) (p : Query) :
    ∃ l, Tendsto (fun j => ask T (r j) p (s j)) atTop (𝓝 l) := by
  refine tendsto_of_no_upcrossings (s := range fun p : ℚ => (Real.toNNReal p : ℝ≥0∞)) ?_ ?_
  · refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨p, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hab
    exact ⟨_, ⟨p, rfl⟩, h1, h2⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab ⟨ha, hb⟩
  obtain ⟨c, hc⟩ := h (Encodable.encode (p, a))
  simp only [readTests, Encodable.encodek] at hc
  cases c
  · obtain ⟨j, h2, h3⟩ := (hb.and_eventually hc).exists
    simp only [decide_eq_false_iff_not, not_lt] at h3
    exact absurd (hab.trans h2) (not_lt.2 h3)
  · obtain ⟨j, h2, h3⟩ := (ha.and_eventually hc).exists
    simp only [decide_eq_true_eq] at h3
    exact absurd h2 (not_lt.2 h3.le)

/-- If all tests settle, all readings of the stages converge, in every chart. -/
theorem read_tendsto {T : CostUnits} {s : ℕ → RawStage} {r : ℕ → ℕ}
    (h : P1382.Settles fun j => readTests T (r j) (s j)) (g : ReadChart) :
    ∃ v : StageValues, Tendsto (fun j => read g T (r j) (s j)) atTop (𝓝 v) := by
  choose l1 h1 using fun a q k => ask_tendsto h (g, (a, q, k), true)
  choose l2 h2 using fun a q k => ask_tendsto h (g, (a, q, k), false)
  exact ⟨fun a q k => (l1 a q k, l2 a q k), tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun q =>
    tendsto_pi_nhds.2 fun k => (h1 a q k).prodMk_nhds (h2 a q k)⟩

end CriticalFK.P1600

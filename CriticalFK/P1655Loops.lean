import CriticalFK.P1382Tail
import CriticalFK.P266Geometry
import CriticalFK.P192Standard

/-! P1655: the loops of one stage, read from the finite map and its chart, and the Borel events
"a given finite list of (loop, length) is matched and all other loops are small". -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1655
open I01 P1382

abbrev rep (z : PalmSample) := ST1.representative z.2.1.1.1
abbrev Ring (z : PalmSample) := ST1.Interface (rep z).1.val (rep z).2

/-- The interface c in the chart with inverse g. -/
def loopAt (z : PalmSample) (g : SphereContinuous) (c : Ring z) : ST3.ParametrizedLoop :=
  g.comp (P266.ring (rep z).1 (rep z).2 z.2.1.1.2 c)

def blue (z : PalmSample) (c : Ring z) : ℝ := (S03.bluePerimeter (rep z) c : ℝ) / S03.B (ST4.size z.1)
def red (z : PalmSample) (c : Ring z) : ℝ := (S03.redPerimeter (rep z) c : ℝ) / S03.B (ST4.size z.1)

/-- The list l is matched up to 2ε by different interfaces, and all others have diameter at most 3ε. -/
def Near {k : ℕ} (l : Fin k → ST3.Loop × ℝ) (ε : ℝ) (s : StagePart) : Prop :=
  ∃ f : Fin k → Ring s.1, Function.Injective f ∧
    (∀ a, dist (ST3.loopOf (loopAt s.1 s.2.2 (f a))) (l a).1 < 2 * ε ∧
      |blue s.1 (f a) - (l a).2| < 2 * ε ∧ |red s.1 (f a) - (l a).2| < 2 * ε) ∧
    ∀ c, c ∉ range f → (ST3.loopOf (loopAt s.1 s.2.2 c)).diameter ≤ 3 * ε

/-! Measurability. -/

theorem measurableSet_sigma_prod {I : Type*} [Countable I] {E : I → Type*} {P : Type*}
    [∀ i, MeasurableSpace (E i)] [MeasurableSpace P] {S : Set ((Σ i, E i) × P)}
    (h : ∀ i, MeasurableSet {q : E i × P | ((⟨i, q.1⟩ : Σ i, E i), q.2) ∈ S}) : MeasurableSet S := by
  have he : ∀ i, MeasurableEmbedding (Sigma.mk i : E i → Σ i, E i) := fun i => by
    refine ⟨sigma_mk_injective, measurable_iff_le_map.2 (iInf_le _ i), fun s hs => ?_⟩
    refine MeasurableSpace.measurableSet_iInf.2 fun j => ?_
    change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
    by_cases hij : i = j
    · subst hij
      rwa [preimage_image_eq _ sigma_mk_injective]
    · rw [preimage_image_sigmaMk_of_ne (Ne.symm hij)]
      exact MeasurableSet.empty
  have e : S = ⋃ i, Prod.map (Sigma.mk i) id '' {q : E i × P | ((⟨i, q.1⟩ : Σ i, E i), q.2) ∈ S} := by
    ext ⟨⟨i, u⟩, p⟩
    simp only [mem_iUnion, mem_image, Prod.exists]
    constructor
    · exact fun hs => ⟨i, u, p, hs, rfl⟩
    · rintro ⟨j, v, q, hs, hq⟩
      exact hq ▸ hs
  rw [e]
  exact MeasurableSet.iUnion fun i =>
    ((he i).prodMap MeasurableEmbedding.id).measurableSet_image.2 (h i)

theorem ring_continuous {n : ℕ+} (M : ST1.PlanarMap n) (A : Finset (ST1.Edge n)) (c : ST1.Interface M.val A) :
    Continuous fun x : ST1.MarkTriple M.val => P266.ring M A x c := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact (P266.uniformization_jointly_continuous M).comp (continuous_fst.prodMk
    ((continuous_subtype_val.comp (P70.interfaceCircle (M, A) c).continuous).comp continuous_snd))

theorem near_measurable {k : ℕ} (l : Fin k → ST3.Loop × ℝ) (ε : ℝ) :
    @MeasurableSet _ (@Prod.instMeasurableSpace _ _ _ pairMeasurable) {s | Near l ε s} := by
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  refine measurableSet_sigma_prod fun n => ?_
  let X := fun c : ST1.F (ST4.size n) => ST1.MarkTriple (ST1.representative c).1.val
  -- bring the class of the map to the front
  let φ : (FiniteSample n × ST1.Flag (ST4.size n)) × ChartPair →
      (Σ c, X c) × ChartPair := fun q => (q.1.1.1, q.2)
  have hφ : Measurable φ := measurable_fst.fst.fst.prodMk measurable_snd
  let T : Set ((Σ c, X c) × ChartPair) := {q | ∃ f : Fin k → ST1.Interface (ST1.representative q.1.1).1.val
      (ST1.representative q.1.1).2, Function.Injective f ∧
    (∀ a, dist (ST3.loopOf (q.2.2.comp (P266.ring _ _ q.1.2 (f a)))) (l a).1 < 2 * ε ∧
      |(S03.bluePerimeter (ST1.representative q.1.1) (f a) : ℝ) / S03.B (ST4.size n) - (l a).2| < 2 * ε ∧
      |(S03.redPerimeter (ST1.representative q.1.1) (f a) : ℝ) / S03.B (ST4.size n) - (l a).2| < 2 * ε) ∧
    ∀ c, c ∉ range f → (ST3.loopOf (q.2.2.comp (P266.ring _ _ q.1.2 c))).diameter ≤ 3 * ε}
  suffices hT : MeasurableSet T from hφ hT
  refine measurableSet_sigma_prod fun c => ?_
  have hl : ∀ i, Measurable fun q : X c × ChartPair => ST3.loopOf (q.2.2.comp
      (P266.ring (ST1.representative c).1 (ST1.representative c).2 q.1 i)) := fun i => by
    have h1 : Continuous fun p : SphereContinuous × ST3.ParametrizedLoop => ST3.loopOf (p.1.comp p.2) :=
      ST3.loopOf_continuous.comp (continuous_fst.compCM continuous_snd)
    have h2 : Measurable fun q : X c × ChartPair => (q.2.2,
        P266.ring (ST1.representative c).1 (ST1.representative c).2 q.1 i) :=
      measurable_snd.snd.prodMk ((ring_continuous _ _ i).measurable.comp measurable_fst)
    exact h1.measurable.comp h2
  have := P12.loop_secondCountable
  have hd : Continuous ST3.Loop.diameter := P13.diameter_continuous
  simp only [T, mem_ofPred_eq, ofPred_exists, ofPred_and, ofPred_forall]
  refine MeasurableSet.iUnion fun f => (MeasurableSet.const _).inter ((MeasurableSet.iInter fun a =>
    (measurableSet_lt ((hl _).dist measurable_const) measurable_const).inter
      ((MeasurableSet.const _).inter (MeasurableSet.const _))).inter
    (MeasurableSet.iInter fun i => ?_))
  by_cases hi : i ∈ range f
  · convert MeasurableSet.univ using 1
    exact eq_univ_of_forall fun _ h => absurd hi h
  · simp only [hi, not_false_eq_true, true_imp_iff]
    exact measurableSet_le (hd.measurable.comp (hl i)) measurable_const

/-! The loops of a surface. -/
variable {Ω : Type} [MeasurableSpace Ω]

theorem loopAt_spec (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (c : Ring (x.primary.finite j ω)) :
    Function.Injective (loopAt _ (partOf (rawStage x j ω)).2.2 c) ∧
      range (loopAt _ (partOf (rawStage x j ω)).2.2 c) = x.primary.placement ω j ''
        ST1.interfaceTrace (rep (x.primary.finite j ω)).1.val (rep (x.primary.finite j ω)).2 c := by
  have h : ∀ p, (primaryCoordinate x.primary ω j).symm
      (ST4.uniformization (rep (x.primary.finite j ω)).1 (x.primary.finite j ω).2.1.1.2 p) =
        x.primary.placement ω j p := fun p => by
    rw [Homeomorph.symm_apply_eq, P703.primary_spec, Homeomorph.symm_apply_apply]
  constructor
  · exact (primaryCoordinate x.primary ω j).symm.injective.comp (P266.ring_injective _ _ _ c)
  · change range ((primaryCoordinate x.primary ω j).symm ∘ P266.ring _ _ _ c) = _
    rw [range_comp, P266.ring_range, image_image]
    exact image_congr fun p _ => h p

end CriticalFK.P1655

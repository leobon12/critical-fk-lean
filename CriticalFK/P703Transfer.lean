import CriticalFK.I01StatementsDiagonal
import CriticalFK.I01StatementsActualFamilies
import CriticalFK.P49NormalizeMeasurable
import CriticalFK.P589Charts

/-! P703: convergence of the charts passes from a recoupling to a subsequence of the given surface.
One finite stage keeps its law with the limit sphere, so convergence in probability is kept. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P703
open CriticalFK.I01

/-- Distance at one point between the inverse chart of one stage, followed by the normalization,
and the identity. -/
def off (s : RawStage) (z : ST1.Sphere) : ℝ :=
  dist (S16.prescribedNormalization s.2.2.1.1.2 (s.2.1.2 z)) z

def point (n : ℕ) : ST1.Sphere := TopologicalSpace.denseSeq ST1.Sphere n

def gap (s : RawStage) : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (off s (point n))

theorem continuous_off (s : RawStage) : Continuous (off s) :=
  ((S16.prescribedNormalization s.2.2.1.1.2).continuous.comp s.2.1.2.continuous).dist continuous_id

theorem off_le_gap (s : RawStage) (z : ST1.Sphere) : ENNReal.ofReal (off s z) ≤ gap s := by
  have hc : IsClosed {z | ENNReal.ofReal (off s z) ≤ gap s} :=
    isClosed_le (ENNReal.continuous_ofReal.comp (continuous_off s)) continuous_const
  have h : range (TopologicalSpace.denseSeq ST1.Sphere) ⊆
      {z | ENNReal.ofReal (off s z) ≤ gap s} := by
    rintro _ ⟨n, rfl⟩
    exact le_iSup (fun n : ℕ => ENNReal.ofReal (off s (point n))) n
  exact hc.closure_subset_iff.2 h (TopologicalSpace.denseRange_denseSeq _ z)

theorem gap_ne_top (s : RawStage) : gap s ≠ ∞ := by
  obtain ⟨C, hC⟩ := (isCompact_range (continuous_off s)).bddAbove
  exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C))
    (iSup_le fun n => ENNReal.ofReal_le_ofReal (hC ⟨_, rfl⟩))

theorem measurable_gap : Measurable gap := by
  refine Measurable.iSup fun n => Measurable.ennreal_ofReal ?_
  let _ : MeasurableSpace SphereContinuous := borel _
  have : BorelSpace SphereContinuous := ⟨rfl⟩
  have h1 : Measurable fun s : RawStage => s.2.1.2 (point n) :=
    (ContinuousEvalConst.continuous_eval_const _).measurable.comp measurable_snd.fst.snd
  have h2 : Measurable fun s : RawStage => s.2.2.1.1.2 := measurable_snd.snd.fst.fst.snd
  have h3 : Measurable fun s : RawStage =>
      S16.prescribedNormalization s.2.2.1.1.2 (s.2.1.2 (point n)) := by
    simpa [S16.prescribedNormalization, Function.comp_def] using
      P49.measurable_normalizingMap_inverse.comp (h2.prodMk h1)
  exact (continuous_id.dist continuous_const : Continuous fun z : ST1.Sphere =>
    dist z (point n)).measurable.comp h3

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem gap_tendsto {y : RawSurfaceData Ω'} {ω : Ω'}
    (h : TendstoUniformly (fun j z => (primaryCoordinate y.primary ω j).symm z)
      (S16.prescribedNormalization (y.sphere ω).1.2).symm atTop) :
    Tendsto (fun j => gap (rawStage y j ω)) atTop (𝓝 0) := by
  set M := S16.prescribedNormalization (y.sphere ω).1.2 with hM
  have hu : UniformContinuous M := CompactSpace.uniformContinuous_of_continuous M.continuous
  have h' := hu.comp_tendstoUniformly h
  rw [Metric.tendstoUniformly_iff] at h'
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | he
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' he, (ENNReal.ofReal_toReal he).le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h' δ hδ)
  refine ⟨N, fun j hj => iSup_le fun n => (ENNReal.ofReal_le_ofReal ?_).trans hδε⟩
  have := (hN j hj (point n)).le
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at this
  rw [dist_comm] at this
  exact this

/-- **Transfer.** If the charts of the recoupled surface converge, those of the given one converge
along a further subsequence. -/
theorem transfer {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} (hr : StrictMono r)
    [IsProbabilityMeasure x.primary.law] [IsProbabilityMeasure y.primary.law]
    (hs : SameRawStages x y r)
    (h : ∀ᵐ ω ∂y.primary.law,
      TendstoUniformly (fun j z => (primaryCoordinate y.primary ω j).symm z)
        (S16.prescribedNormalization (y.sphere ω).1.2).symm atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂x.primary.law,
      Tendsto (fun j => gap (rawStage x (φ j) ω)) atTop (𝓝 0) := by
  have hg : Measurable fun s => (gap s).toReal := measurable_gap.ennreal_toReal
  have h1 : TendstoInMeasure y.primary.law (fun j ω => (gap (rawStage y j ω)).toReal) atTop
      fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun j => (hg.comp (hs.2 j).2.1).aestronglyMeasurable) (h.mono fun ω hω => ?_)
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (gap_tendsto hω)
  have h2 : TendstoInMeasure x.primary.law (fun j ω => (gap (rawStage x (r j) ω)).toReal) atTop
      fun _ => (0 : ℝ) := by
    intro ε hε
    refine (h1 ε hε).congr fun j => ?_
    have hm : MeasurableSet {s : RawStage | ε ≤ edist (gap s).toReal 0} :=
      measurableSet_le measurable_const (hg.edist measurable_const)
    have e := congrArg (fun μ => μ {s : RawStage | ε ≤ edist (gap s).toReal 0}) (hs.2 j).2.2
    rw [Measure.map_apply (hs.2 j).2.1 hm, Measure.map_apply (hs.2 j).1 hm] at e
    exact e
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  refine ⟨r ∘ ns, hr.comp hns, h3.mono fun ω hω => ?_⟩
  exact (ENNReal.tendsto_toReal_iff (fun j => gap_ne_top _) ENNReal.zero_ne_top).1 (by simpa using hω)

end CriticalFK.P703

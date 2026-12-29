import CriticalFK.P534Field
import CriticalFK.P534PrimaryTransport
import CriticalFK.P534Subsequence
import CriticalFK.P589Profiles
import CriticalFK.P535Final
import CriticalFK.P1637Restrict

/-! The early extraction from its core (maps, limit sphere, numerical limits, exact-size companion with a central loop):
the pair of random size and the imaginary field are added on a product space. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P534
open I01

def BorelCharts {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) : Prop :=
  ∀ j, @Measurable Ω C(ST1.Sphere,ST1.Sphere) inferInstance (borel _)
    (fun ω => ⟨x.coordinate ω j,(x.coordinate ω j).continuous⟩)

/-- A clause on the companion with a central loop. -/
abbrev UnitClause := ∀ (Ω : Type) [MeasurableSpace Ω], SpatialData Ω → (ℕ → ℝ) → Prop

/-- All clauses of `IsEarlySpatialExtraction` but the pair of random size and the imaginary field, with any clause `U` on the companion. -/
structure IsCoreWith (U : UnitClause) {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ) : Prop where
  spatial : IsSpatialExtraction x
  observations : HasObservationLimits x T
  variational : HasVariationalLimits x T
  unit : U Ω x T
  charts : BorelCharts x

/-- The clause of the present text. -/
def presentClause : UnitClause := fun _ _ x T => HasUnitCompanion x T

/-- The core exists along a subsequence of the sizes. -/
def CoreExistsWith (U : UnitClause) : Prop := ∀ T : ℕ → ℝ, (∀ k, 0 < T k) → ∀ n : ℕ → ℕ, StrictMono n →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : SpatialData Ω) (s : ℕ → ℕ), StrictMono s ∧ x.index = n ∘ s ∧ IsCoreWith U x T

/-- `IsEarlySpatialExtraction` with any clause on the companion. -/
def IsEarlyWith (U : UnitClause) {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ) : Prop :=
  IsSpatialExtraction x ∧ HasObservationLimits x T ∧ HasVariationalLimits x T ∧ (HasPrimaryCompanion x ∧ U Ω x T) ∧ HasFieldCompanion x ∧
    BorelCharts x

/-- The clause passes to other spaces which carry the experiment. -/
def Pulls (U : UnitClause) : Prop := ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : SpatialData Ω) (ν : Measure Ω') (f : Ω' → Ω),
  Measurable f → ν.map f = x.law → ∀ T : ℕ → ℝ, Measurable (fun ω => (x.limit ω, fun g => spatialProfiles g x T ω)) → U Ω x T → U Ω' (pullSpatial x ν f) T

theorem present_pulls : Pulls presentClause := fun _ _ _ _ x ν f hf hν T hm h => unitCompanion_pullback x ν f hf hν T hm h

variable {U : UnitClause}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem core_stage_measurable {x : SpatialData Ω} {T : ℕ → ℝ} (hx : IsCoreWith U x T) (g : ReadChart) (j : ℕ) :
    Measurable (fun ω => (⟨P589.forwardStage g (x.limit ω) (x.coordinate ω j),
        (P589.forwardStage g (x.limit ω) (x.coordinate ω j)).continuous⟩ : C(ST1.Sphere,ST1.Sphere))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  have hf := hx.charts j
  cases g with
  | finite => simp [P589.forwardStage]
  | sphere => simpa [P589.forwardStage, gaugeMap] using ContinuousMap.measurable_iff_eval.mp hf z
  | marks =>
    have hn := P48.measurable_normalizingMap.comp (hx.spatial.2.2.2.1.snd.prodMk (measurable_const (a := z)))
    have he := continuous_eval.measurable.comp (hf.prodMk hn)
    simpa [P589.forwardStage, gaugeMap, S16.prescribedNormalization, Function.comp_def] using he

theorem core_map_measurable {x : SpatialData Ω} {T : ℕ → ℝ} (hx : IsCoreWith U x T) (g : ReadChart) (j : ℕ) :
    Measurable (fun ω => spatialMap g x ω j) := by
  have h := P589.measurable_inverse _ (core_stage_measurable hx g j)
  simp only [P589.forwardStage_inverse] at h
  exact h

theorem core_profiles_measurable {x : SpatialData Ω} {T : ℕ → ℝ} (hx : IsCoreWith U x T) :
    Measurable fun ω (g : ReadChart) => spatialProfiles g x T ω := by
  refine Measurable.of_eval fun g => ?_
  have hp := P589.placedPassage_measurable x T (fun j => (hx.spatial.2.2.1 j).1) g (core_map_measurable hx g)
  have hl : ∀ j q k, Measurable (fun ω => (placedLength (spatialMap g x ω) (fun _ => 1)).value j q k) := fun j q k => by
    have hm := P589.variational_arbitrary_chart P535.VariationalMeasurability_repaired_of x hx.spatial hx.charts
      (fun ω i => P589.forwardStage g (x.limit ω) (x.coordinate ω i)) (core_stage_measurable hx g) j q k
    unfold spatialMap
    simpa only [P589.forwardStage_inverse] using hm
  refine Measurable.of_eval fun a => Measurable.of_eval fun q => ?_
  exact ((Measurable.iSup fun k => Measurable.liminf fun j => hp j q k).prodMk
    (Measurable.iSup fun k => Measurable.limsup fun j => hp j q k)).prodMk
    ((Measurable.iSup fun k => Measurable.liminf fun j => hl j q k).prodMk
    (Measurable.iSup fun k => Measurable.limsup fun j => hl j q k))

theorem core_pullback (hU : Pulls U) {x : SpatialData Ω} {T : ℕ → ℝ} (hx : IsCoreWith U x T) (ν : Measure Ω') {f : Ω' → Ω}
    (hf : Measurable f) (hν : ν.map f = x.law) : IsCoreWith U (pullSpatial x ν f) T :=
  ⟨spatial_pullback x ν f hf hν hx.spatial, observations_pullback x ν f hf hν T hx.observations,
    variational_pullback x ν f hf hν T hx.variational,
    hU _ _ x ν f hf hν T (hx.spatial.2.2.2.1.prodMk (core_profiles_measurable hx)) hx.unit,
    charts_pullback x ν f hf hx.charts⟩

/-- **The early extraction**, from the core and the named statements on the pair of random size. -/
theorem early_with (hUp : Pulls U) (hC : CoreExistsWith U) (hp : PrimaryExtractionExists) (hm : MosaicLimitsExist)
    (h1 : S48.TreeExists) (h2 : S48.FanTheorem) (h3 : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (T : ℕ → ℝ) (hT : ∀ k, 0 < T k) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : SpatialData Ω) (s : ℕ → ℕ), StrictMono s ∧ x.index = n ∘ s ∧ IsEarlyWith U x T := by
  obtain ⟨r₀, hr₀, hnr⟩ := strictMono_subseq_of_tendsto_atTop hn
  have hB : Tendsto (fun j => max 2 (S03.B ((n ∘ r₀) j + 1))) atTop atTop :=
    tendsto_atTop_mono (fun j => le_max_right _ _)
      ((P70.B_tendsto.comp (tendsto_add_atTop_nat 1)).comp hnr.tendsto_atTop)
  obtain ⟨r₁, Ω₁, m₁, p, hr₁, hsc, hex⟩ := hp _ (fun j => lt_max_of_lt_left two_pos) hB
  obtain ⟨Ω₂, m₂, x, s, hs, hi, hx⟩ := hC T hT ((n ∘ r₀) ∘ r₁) (hnr.comp hr₁)
  have hset : P969.ValidSettles p := P1513.Gap1_of h1 h2 Ω₁ p (Or.inl hex) (hm Ω₁ p hex)
  have hex' := P1637.primary_along hset hex hs.tendsto_atTop
  have hmos := hm Ω₁ _ hex'
  have ip : IsProbabilityMeasure p.law := hex.2.2.1.1
  have ix : IsProbabilityMeasure x.law := hx.spatial.2.1
  obtain ⟨ht, hl⟩ := P513.NormalizedSphereLaw_of h3 Ω₂ x hx.spatial
  have hk := P513.FieldCompanionExtension_of h3 hU
  have hpast := fieldPast_measurable x (fun j => (hx.spatial.2.2.1 j).1) hx.spatial.2.2.2.1 hx.charts
  have hν := fieldSpace_fst hk x ht
  have iν : IsProbabilityMeasure (fieldSpace x ht) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 (hν.symm ▸ ix)
  let y := pullSpatial x (fieldSpace x ht) Prod.fst
  have hy : IsCoreWith U y T := core_pullback hUp hx _ measurable_fst hν
  have hfield : HasFieldCompanion y := field_companion hk hU x ht hl hpast
  obtain ⟨ht', -⟩ := P513.NormalizedSphereLaw_of h3 _ y hy.spatial
  have hpast' := fieldPast_measurable y (fun j => (hy.spatial.2.2.1 j).1) hy.spatial.2.2.2.1 hy.charts
  let μ : Measure ((Ω₂ × S10.WallSample) × Ω₁) := (fieldSpace x ht).prod p.law
  have hμ : μ.map Prod.fst = y.law := by
    change μ.map Prod.fst = fieldSpace x ht
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hμ' : μ.map Prod.snd = p.law := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hz : IsCoreWith U (pullSpatial y μ Prod.fst) T := core_pullback hUp hy μ measurable_fst hμ
  have hne : Nonempty (Ω₂ × S10.WallSample) := nonempty_of_isProbabilityMeasure (fieldSpace x ht)
  refine ⟨_, inferInstance, pullSpatial y μ Prod.fst, r₀ ∘ (r₁ ∘ s), hr₀.comp (hr₁.comp hs), hi,
    hz.spatial, hz.observations, hz.variational, ⟨⟨pullPrimary (P542.restrictPrimary p s) μ Prod.snd, rfl, ?_, ?_, ?_⟩, hz.unit⟩,
    field_pullback hk y μ Prod.fst measurable_fst hμ ht' hpast' hfield, hz.charts⟩
  · change p.scale ∘ s = _
    rw [hsc]
    funext j
    change _ = max 2 (S03.B (x.index j + 1))
    rw [hi]; rfl
  · refine primary_pullback _ μ Prod.snd measurable_snd Prod.snd_surjective hμ' (fun A => ?_) hex'
    change μ (Prod.snd ⁻¹' A) = p.law A
    rw [← univ_prod, Measure.prod_prod, measure_univ, one_mul]
  · exact mosaic_pullback _ μ Prod.snd measurable_snd hμ' hmos

/-- The present text. -/
theorem early_of (hC : CoreExistsWith presentClause) (hp : PrimaryExtractionExists) (hm : MosaicLimitsExist)
    (h1 : S48.TreeExists) (h2 : S48.FanTheorem) (h3 : S02.CLE4SphereLaw) (hU : S10.U6_1b) : SpatialArrayExtractionExists :=
  fun T hT n hn => early_with present_pulls hC hp hm h1 h2 h3 hU T hT n hn

end CriticalFK.P534
#print axioms CriticalFK.P534.early_of

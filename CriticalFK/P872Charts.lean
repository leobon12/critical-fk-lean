import CriticalFK.P537Compact

/-! P872: one schedule whose pieces are all small gives the local charts, with the whole
sphere as the neighbourhood. Stars are controlled by the flag mesh, limit pieces by
`HasMosaicLimits`. The support is a product of almost all neutral marks and one rank list. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01

/-- One schedule and one rank list work for almost all neutral marks: eventually the chart
is admissible and every piece has diameter below `δ`. -/
def FineSchedule {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (δ : ℝ) : Prop :=
  ∃ (h : ℕ) (r : List ℕ), ∀ᵐ u ∂seedsLaw, ∀ᶠ j in atTop,
    finiteMosaicAdmissible (p.finite j ω) (p.scale j) h (u, r) ∧
      ∀ i, ∀ x ∈ retainedCell p j ω h (u, r) i, ∀ y ∈ retainedCell p j ω h (u, r) i, dist x y < δ

def FlagsSmall {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  S09.placedFlagMesh (fun j => ⟨ST4.size (p.finite j ω).1,(p.finite j ω).2.1.1⟩) (p.placement ω)

/-- `HasMosaicLimits` at one sample. -/
def LimitsAt {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (h : ℕ)
    (m : MosaicMarks) : Prop :=
  eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length,
    SpatialSetLimit (fun j => retainedCell p j ω h m i)
      (spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∧
    SpatialSetLimit (fun j => retainedStar p j ω h m i)
      (spatialUpperLimit (fun j => retainedCell p j ω h m i))

/-- Every point of a star is near the cell. -/
theorem star_near {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hf : FlagsSmall p ω) {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, ∀ h m i,
      ∀ y ∈ retainedCell p j ω h m i ∪ retainedStar p j ω h m i,
        ∃ x ∈ retainedCell p j ω h m i, dist y x < η := by
  filter_upwards [hf η hη] with j hj h m i y hy
  rcases hy with hy | hy
  · exact ⟨y, hy, by simpa using hη⟩
  · unfold retainedStar at hy
    unfold retainedCell
    cases hp : mosaicPieceAt (p.finite j ω) (p.scale j) h m i with
    | none => simp [hp] at hy
    | some a =>
      simp only [hp, Option.map_some, Option.getD_some] at hy ⊢
      obtain ⟨q, hq, rfl⟩ := hy
      simp only [MosaicPiece.star, mem_iUnion] at hq
      obtain ⟨t, ⟨c, hc⟩, ⟨s, rfl⟩⟩ := hq
      exact ⟨_, ⟨_, hc, rfl⟩, hj t s (ST1.triangleCorner c)⟩

theorem piece_out {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (h : ℕ)
    (m : MosaicMarks) {i : ℕ} (hi : (mosaicRequests h).length ≤ i) (j : ℕ) :
    retainedCell p j ω h m i = ∅ ∧ retainedStar p j ω h m i = ∅ := by
  have : mosaicPieceAt (p.finite j ω) (p.scale j) h m i = none := by
    simp [mosaicPieceAt, finiteMosaicPieces, hi]
  simp [retainedCell, retainedStar, this]

theorem upper_near {A : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere} (hA : SpatialSetLimit A K)
    {η : ℝ} (hη : 0 < η) {x : ST1.Sphere} (hx : x ∈ spatialUpperLimit A) :
    ∃ y ∈ K, dist x y < 2 * η := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hA η hη)
  obtain ⟨z, hz, hxz⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hx k) η hη
  obtain ⟨j, hj, hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨y, hy, hzy⟩ := (hk j hj).1 z hz
  exact ⟨y, hy, by linarith [dist_triangle x z y]⟩

/-- Small cells give the mesh of `P537`, near every set, finite and in the limit. -/
theorem smallNear_of_cells {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hf : FlagsSmall p ω) {h : ℕ} {m : MosaicMarks} (hl : LimitsAt p ω h m) {δ : ℝ} (hδ : 0 < δ)
    (ha : eventuallyAdmissible p ω h m)
    (hs : ∀ᶠ j in atTop, ∀ i, ∀ x ∈ retainedCell p j ω h m i,
      ∀ y ∈ retainedCell p j ω h m i, dist x y < δ / 4) :
    P537.SmallNear p ω h m univ δ := by
  have hη : 0 < δ / 16 := by positivity
  constructor
  · intro i _ x hx y hy
    change x ∈ spatialUpperLimit _ ∪ spatialUpperLimit _ at hx
    change y ∈ spatialUpperLimit _ ∪ spatialUpperLimit _ at hy
    rcases lt_or_ge i (mosaicRequests h).length with hi | hi
    · obtain ⟨hc, ht⟩ := hl ha i hi
      have near : ∀ z ∈ spatialUpperLimit (fun j => retainedCell p j ω h m i) ∪
          spatialUpperLimit (fun j => retainedStar p j ω h m i),
          ∃ w ∈ spatialUpperLimit (fun j => retainedCell p j ω h m i),
            dist z w < 2 * (δ / 16) := by
        rintro z (hz | hz)
        · exact upper_near hc hη hz
        · exact upper_near ht hη hz
      obtain ⟨x', hx', hxx⟩ := near x hx
      obtain ⟨y', hy', hyy⟩ := near y hy
      obtain ⟨j, hj, hjs⟩ := ((hc _ hη).and hs).exists
      obtain ⟨x₁, hx₁, h1⟩ := hj.2 x' hx'
      obtain ⟨y₁, hy₁, h2⟩ := hj.2 y' hy'
      have h3 := hjs i x₁ hx₁ y₁ hy₁
      have := dist_triangle4 x x' x₁ y₁
      have := dist_triangle4 x y₁ y' y
      rw [dist_comm] at h1 h2
      rw [dist_comm y y'] at hyy
      rw [dist_comm] at h2
      linarith [dist_comm x₁ x', dist_comm y₁ y']
    · simp [piece_out p ω h m hi, spatialUpperLimit] at hx
  · filter_upwards [star_near hf hη, hs] with j hj hjs i _ x hx y hy
    obtain ⟨x', hx', h1⟩ := hj h m i x hx
    obtain ⟨y', hy', h2⟩ := hj h m i y hy
    have h3 := hjs i x' hx' y' hy'
    have := dist_triangle4 x x' y' y
    rw [dist_comm] at h2
    linarith

instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
instance : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

/-- A property of almost all neutral marks, at one rank list, has positive finite support. -/
theorem support_of_ae {Q : MosaicMarks → Prop} (r : List ℕ) (h : ∀ᵐ u ∂seedsLaw, Q (u, r)) :
    ∃ A, MeasurableSet A ∧ S12.positiveChartSupport mosaicMarkLaw A ∧ ∀ m ∈ A, Q m := by
  let N := toMeasurable seedsLaw {u | ¬ Q (u, r)}
  have hN : seedsLaw N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp h
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  refine ⟨Nᶜ ×ˢ {r}, hNm.compl.prod (measurableSet_singleton r), ?_, ?_⟩
  · have : mosaicMarkLaw (Nᶜ ×ˢ {r}) = 1 := by
      rw [mosaicMarkLaw, Measure.prod_prod, prob_compl_eq_one_sub hNm, hN]
      simp
    simp [S12.positiveChartSupport, this]
  · rintro ⟨u, s⟩ ⟨hu, hs⟩
    obtain rfl : s = r := hs
    by_contra hq
    exact hu (subset_toMeasurable _ _ hq)

theorem slice_ae {Q : MosaicMarks → Prop} (h : ∀ᵐ m ∂mosaicMarkLaw, Q m) (r : List ℕ) :
    ∀ᵐ u ∂seedsLaw, Q (u, r) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with u hu
  by_contra hq
  have h0 : Measure.count {s | ¬ Q (u, s)} = 0 := ae_iff.mp hu
  exact (Measure.count_eq_zero_iff.mp h0 ▸ (show r ∈ {s | ¬ Q (u, s)} from hq) : r ∈ (∅ : Set _))

/-- Fine schedules give local charts; the neighbourhood is the whole sphere. -/
theorem localCharts_of_fine {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hf : FlagsSmall p ω) (hl : ∀ h, ∀ᵐ m ∂mosaicMarkLaw, LimitsAt p ω h m)
    (hs : ∀ δ : ℝ, 0 < δ → FineSchedule p ω δ) :
    ∀ δ : ℝ, 0 < δ → P537.Supported p ω (fun h m => P537.SmallNear p ω h m univ δ) := by
  intro δ hδ
  obtain ⟨h, r, hr⟩ := hs (δ / 4) (by positivity)
  have : ∀ᵐ u ∂seedsLaw, eventuallyAdmissible p ω h (u, r) ∧
      P537.SmallNear p ω h (u, r) univ δ := by
    filter_upwards [hr, slice_ae (hl h) r] with u hu hlu
    have ha : eventuallyAdmissible p ω h (u, r) := hu.mono fun _ hj => hj.1
    exact ⟨ha, smallNear_of_cells hf hlu hδ ha (hu.mono fun _ hj => hj.2)⟩
  obtain ⟨A, hA, hpos, hh⟩ := support_of_ae
    (Q := fun m => eventuallyAdmissible p ω h m ∧ P537.SmallNear p ω h m univ δ) r this
  exact ⟨h, A, hA, hpos, hh⟩

/-- Everything around one sample, for a marked extraction. -/
theorem charts_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p)
    (hs : ∀ᵐ ω ∂p.law, ∀ δ : ℝ, 0 < δ → FineSchedule p ω δ) :
    ∀ᵐ ω ∂p.law, ∀ δ : ℝ, 0 < δ →
      P537.Supported p ω (fun h m => P537.SmallNear p ω h m univ δ) := by
  have hc : PrimaryCellComparison p := hp.1.2.2.2.2.2.2.1
  filter_upwards [hs, hc, ae_all_iff.mpr hp.2] with ω h1 h2 h3
  refine localCharts_of_fine h2.2 (fun h => ?_) h1
  filter_upwards [h3 h] with m hm ha i hi
  exact ⟨(hm ha i hi).1, (hm ha i hi).2.1⟩

theorem localCharts_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p)
    (hs : ∀ᵐ ω ∂p.law, ∀ δ : ℝ, 0 < δ → FineSchedule p ω δ) :
    ∀ᵐ ω ∂p.law, P537.LocalCharts p ω := by
  filter_upwards [charts_ae hp hs] with ω h δ hδ x
  exact ⟨univ, isOpen_univ, mem_univ x, h δ hδ⟩

end CriticalFK.P872

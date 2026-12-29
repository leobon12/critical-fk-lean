import CriticalFK.P1836Sample
import CriticalFK.P1836Law
import CriticalFK.P701FieldsLaw
import CriticalFK.P539Positive

/-! P1836: the facts which hold for almost every sample. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1836
open I01 P704 P1830 ST3 S09

variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem scale_atTop (hx : IsSurface κ x) : Tendsto x.primary.scale atTop atTop := by
  cases κ with
  | free => exact hx.1.1.1.1
  | unit n =>
    rw [hx.1.2.1]
    exact (tendsto_atTop_mono (fun n => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))).comp hx.1.1

/-- Intrinsic length in the chart of the marks. -/
theorem length_marks {S : SphereMarked} {η : Loop} (hη : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace)
    (hi' : (OnePoint.infty : ST3.Sphere) ∉ (η.map (S16.prescribedNormalization S.1.2)).trace) (h : 0 < intrinsicLength S.1.1.1 η)
    (h' : 0 < intrinsicLength (P513.normalized S.1).1 (η.map (S16.prescribedNormalization S.1.2))) :
    intrinsicLength (P513.normalized S.1).1 (η.map (S16.prescribedNormalization S.1.2)) = intrinsicLength S.1.1.1 η :=
  P539.length_moved (N := ST2.normalizingMap S.1.2) (N' := Homeomorph.refl _) (P46.normalizingMap_mobius _) P46.isMobius_id
    (P46.recoordinate_id (P513.normalized S.1).1.1).symm hη hi hi' h h'

/-- Convergence in the chart of the limit sphere, with the marks. -/
theorem normalizes_of {ω : Ω} (h : x.SpatialComparison ω) {r : ℕ → ℕ} (hr : StrictMono r)
    (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, dist (surfaceMap .marks x ω (r j) z) z ≤ ε) :
    P539.Normalizes (fun j => x.primary.finite (r j) ω) (x.sphere ω) ∧
      P539.CentralNear (fun j => x.primary.finite (r j) ω) (x.sphere ω) := by
  obtain ⟨c1, c2, c3, ⟨η, c4, c5⟩, c6, ⟨ζ, c7, c7'⟩, -, -⟩ := h
  have ht := hr.tendsto_atTop
  have hu : TendstoUniformly (fun j w => ST4.uniformization (ST1.representative (x.primary.finite (r j) ω).2.1.1.1).1
      (x.primary.finite (r j) ω).2.1.1.2 ((x.primary.placement ω (r j)).symm w))
      (S16.prescribedNormalization (x.sphere ω).1.2) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hn (ε / 2) (half_pos hε)] with j hj w
    have h1 := hj (primaryCoordinate x.primary ω (r j) w)
    have h2 : surfaceMap .marks x ω (r j) (primaryCoordinate x.primary ω (r j) w) =
        S16.prescribedNormalization (x.sphere ω).1.2 w := by
      simp [surfaceMap, stageMap, gaugeMap]
    rw [h2, coordinate_eq] at h1
    exact h1.trans_lt (half_lt_self hε)
  exact ⟨⟨fun j => x.primary.placement ω (r j), fun j => c1 (r j), fun ε hε => ht.eventually (c2 ε hε),
      ⟨fun j => c3.1 (r j), c3.2.1, fun f hf hb => (c3.2.2 f hf hb).comp ht⟩,
      ⟨fun j => η (r j), fun j => c4 (r j), fun ε hε => ht.eventually (c5 ε hε)⟩, fun k => (c6 k).comp ht, hu⟩,
    ⟨fun j => x.primary.placement ω (r j), fun j => ζ (r j), fun j => c7 (r j), c7'.comp ht, hu⟩⟩

/-- The central loop in the chart of the marks. -/
def centre (x : RawSurfaceData Ω) (ω : Ω) : Loop := (x.sphere ω).2.1.map (S16.prescribedNormalization (x.sphere ω).1.2)

/-- What holds for almost every limit. -/
structure Good (ℓ : ST2.State × Loop → ℝ) (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  compare : x.SpatialComparison ω
  pos : ∀ i : Occurrence (label .marks x ω).1.1.2, 0 < ℓ ((label .marks x ω).1.1.1,occurrenceLoop i)
  inj : Function.Injective (occurrenceLoop (Γ := (label .marks x ω).1.1.2))
  central : ∃ i : Occurrence (label .marks x ω).1.1.2, occurrenceLoop i = centre x ω
  size : ∃ e' : Occurrence (x.sphere ω).1.1.2 ≃ Occurrence (label .marks x ω).1.1.2,
    (∀ i, occurrenceLoop (e' i) = (occurrenceLoop i).map (S16.prescribedNormalization (x.sphere ω).1.2)) ∧
    ∀ i, ℓ ((label .marks x ω).1.1.1,occurrenceLoop i) = intrinsicLength (x.sphere ω).1.1.1 (occurrenceLoop (e'.symm i))

theorem good_facts (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) {ℓ : ST2.State × Loop → ℝ} (hℓ : P1758.IsLength ℓ)
    (hp : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, 0 < ℓ (T.1,occurrenceLoop i)) : ∀ᵐ ω ∂x.primary.law, Good ℓ x ω := by
  obtain ⟨m1, m2, -⟩ := P701.target_law hC hx
  have h0 : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2,
      0 < ℓ (T.1,occurrenceLoop i) ∧ ℓ (T.1,occurrenceLoop i) = intrinsicLength T.1 (occurrenceLoop i) := by
    filter_upwards [hp, hℓ.eq] with T a b i using ⟨a i, b i⟩
  have h1 : ∀ᵐ X : P701.Target × ℝ ∂P701.sphereLoops.prod (P701.heightLaw κ), ∀ i : Occurrence X.1.2,
      0 < ℓ (X.1.1,occurrenceLoop i) ∧ ℓ (X.1.1,occurrenceLoop i) = intrinsicLength X.1.1 (occurrenceLoop i) :=
    Measure.quasiMeasurePreserving_fst.ae h0
  have h2 := ae_of_ae_map m1.aemeasurable (m2.ae_le h1)
  have h3 : ∀ᵐ y ∂sphereSamplingLaw, ∀ i : Occurrence y.1.2, 0 < intrinsicLength y.1.1 (occurrenceLoop i) :=
    (P189.length_core h9.1 P192.intrinsic_version_closed).2.2.2
  filter_upwards [comparison_ae hx, h2, good_ae hC h9 hx, sphere_ae hx (P192.marked_of_sample (P705.good_sample hC h9)),
    sphere_ae hx (P192.marked_of_sample h3), sphere_ae hx P192.marked_is_loop] with ω a1 a2 a3 a4 a5 ⟨k, a6⟩
  have hl : (label .marks x ω).1.1 = P513.normalized (x.sphere ω).1 := marks_state _
  change ∀ i : Occurrence (label .marks x ω).1.1.2, 0 < ℓ ((label .marks x ω).1.1.1,occurrenceLoop i) ∧
    ℓ ((label .marks x ω).1.1.1,occurrenceLoop i) = intrinsicLength (label .marks x ω).1.1.1 (occurrenceLoop i) at a2
  have b1 : ∃ e' : Occurrence (x.sphere ω).1.1.2 ≃ Occurrence (label .marks x ω).1.1.2,
      ∀ i, occurrenceLoop (e' i) = (occurrenceLoop i).map (S16.prescribedNormalization (x.sphere ω).1.2) := by
    rw [hl]; exact mapCollection_spec (S16.prescribedNormalization (x.sphere ω).1.2) (x.sphere ω).1.1.2
  obtain ⟨e', he'⟩ := b1
  refine ⟨a1, fun i => (a2 i).1, fun i j hij => ?_, ⟨e' k, by rw [he', a6]; rfl⟩, e', he', fun i => ?_⟩
  · by_contra hne
    have h4 := a3.disjoint.2 i j hne
    rw [hij, disjoint_self] at h4
    exact (range_nonempty _).ne_empty h4
  · obtain ⟨i, rfl⟩ := e'.surjective i
    have c1 := a2 (e' i)
    have c2 := a3.planar (e' i)
    rw [he', hl] at c1
    rw [he'] at c2
    rw [Equiv.symm_apply_apply, he', hl, c1.2]
    exact length_marks (S := x.sphere ω) (a4.2 i).1 (a4.2 i).2.1 c2 (a5 i) (c1.2 ▸ c1.1)

/-- One good sample along one sequence of stages. -/
theorem Good.tracks {ℓ : ST2.State × Loop → ℝ} {ω : Ω} (h : Good ℓ x ω) {r : ℕ → ℕ} (hr : StrictMono r)
    (hP : Tendsto x.primary.scale atTop atTop)
    (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, dist (surfaceMap .marks x ω (r j) z) z ≤ ε)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i : Loops (bare x (r j) ω),
      ε * x.primary.scale (r j) ≤ S03.bluePerimeter (ST1.representative (bare x (r j) ω).2.1) i →
      S03.centralWindow (S03.bluePerimeter (ST1.representative (bare x (r j) ω).2.1) i)
        (S03.redPerimeter (ST1.representative (bare x (r j) ω).2.1) i)) :
    Tracks ℓ (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) := by
  obtain ⟨e', he', hlen⟩ := h.size
  have hN := (normalizes_of h.compare hr hn).1
  have hl : (label .marks x ω).1.1 = P513.normalized (x.sphere ω).1 := marks_state _
  refine ⟨?_, hP.comp hr.tendsto_atTop, ?_, hw⟩
  · simp only [hlen]
    revert e'
    rw [hl]
    intro e' he' _
    exact loopsTo_of hN e' he'
  · refine P1702.scale_limit (hP.comp hr.tendsto_atTop) ((h.compare.2.2.2.2.2.2.2.comp hr.tendsto_atTop).congr fun j => ?_)
    simp [ST4.size, bare, bareOf]

theorem Good.centre_limit {ℓ : ST2.State × Loop → ℝ} {ω : Ω} (h : Good ℓ x ω) {r : ℕ → ℕ} (hr : StrictMono r)
    (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ z, dist (surfaceMap .marks x ω (r j) z) z ≤ ε) :
    Tendsto (fun j => P539.centralRead (x.primary.finite (r j) ω)) atTop (𝓝 (centre x ω)) :=
  P539.central_limit (normalizes_of h.compare hr hn).2

theorem Good.centre_pos {ℓ : ST2.State × Loop → ℝ} {ω : Ω} (h : Good ℓ x ω) : 0 < (centre x ω).diameter := by
  obtain ⟨i, hi⟩ := h.central
  rw [← hi]; exact i.val.1.property

end CriticalFK.P1836

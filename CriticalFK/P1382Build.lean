import CriticalFK.P1382Follow
import CriticalFK.P1382Place

/-! P1382: the recoupled surface exists for every list of events. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1382
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The surface which is read from a limit sample and the copies of the stages. -/
def rebuilt (x : RawSurfaceData Ω) (r : ℕ → ℕ) (Q : Measure (Ω × (ℕ → RawStage × Bits))) (s : ℕ → ℕ) :
    RawSurfaceData (Ω × (ℕ → RawStage × Bits)) where
  primary :=
    { law := Q
      scale := x.primary.scale ∘ r
      finite := fun k z => (z.2 (s k)).1.1
      limit := fun z => x.primary.limit z.1
      placement := fun z k => placeOf (z.2 (s k)).1.1 (homeoOf (z.2 (s k)).1.2.1) }
  sphere := fun z => x.sphere z.1
  height := fun z => x.height z.1

theorem coordinate_rebuilt (x : RawSurfaceData Ω) (r : ℕ → ℕ) (Q) (s : ℕ → ℕ) (z) (k : ℕ) :
    primaryCoordinate (rebuilt x r Q s).primary z k = homeoOf (z.2 (s k)).1.2.1 :=
  coordinate_placeOf _ z k _ rfl

theorem finite_measurable {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (j : ℕ) :
    Measurable (x.primary.finite j) := by
  cases κ with
  | free => exact (hx.1.1.1.2.1 j).2.1
  | unit n => exact (hx.1.2.2.1 j).1

theorem charts_measurable {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    HasMeasurableCharts x.primary := by
  cases κ with
  | free => exact hx.2.1
  | unit n => exact hx.2.2.2.2.2.2.2.2.1

theorem height_measurable {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    Measurable x.height := by
  cases κ with
  | free => exact hx.1.2.2.1
  | unit n => exact hx.2.2.2.1

theorem stage_measurable {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (j : ℕ) :
    Measurable (rawStage x j) :=
  (finite_measurable hx j).prodMk (((charts_measurable hx j).1.prodMk (charts_measurable hx j).2).prodMk
    ((P589.surface_core κ x hx).2.2.1.prodMk (height_measurable hx)))

/-- **The recoupling**, for surfaces of both kinds, all length units and all lists of events. -/
theorem exists_follows {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (unit : ℕ → ℝ)
    {e : Events Ω} (he : e.Valid x) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ),
      Follows x e y r ∧ HasMeasurableCharts y.primary ∧ IsNeutralEmbedding y ∧
      HasRawELLimits y (unit ∘ r) := by
  obtain ⟨hP, hpast, -, q, hq, hn⟩ := P589.surface_core κ x hx
  have hE : AEMeasurable (embeddedPart x) x.primary.law :=
    measurable_snd.comp_aemeasurable (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  let E := hE.mk _
  have hst := stage_measurable hx
  have hw : Measurable fun ω => fun c => decide (ω ∈ e.limit c) := measurable_pi_iff.2 fun c =>
    measurable_to_bool (by
      have : (fun ω => decide (ω ∈ e.limit c)) ⁻¹' {true} = e.limit c := by ext; simp
      rw [this]; exact (he c).2.1)
  have hq1 : x.primary.law.map (fun ω => (((x.primary.limit ω).tree,
      fun j => forgetMarks (rawStage x j ω).1), E ω)) =
      x.primary.law.map (fun ω => ((x.primary.limit ω).tree, fun j => forgetMarks (rawStage x j ω).1)) ⊗ₘ
        q.comap Prod.fst measurable_fst := by
    refine (Measure.map_congr ?_).trans hn
    filter_upwards [hE.ae_eq_mk] with ω hω
    exact Prod.ext rfl hω.symm
  obtain ⟨r₀, hr₀, Q, hQ, hQ1, hQ0, hQ2, hQ3, hQ4, hQ5⟩ := neutral_coupling x.primary.law hpast.fst
    hE.measurable_mk hst (b := fun p : RawStage => (forgetMarks p.1 : UnmarkedSample)) (P538.forgetMarks_measurable.comp measurable_fst) hq1 hw
    (v := fun j => lengthTests (unit j)) fun j => measurable_lengthTests _
  have hz : ∀ j, Measurable fun z : Ω × (ℕ → RawStage × Bits) => z.2 j := fun j =>
    (measurable_pi_apply j).comp measurable_snd
  -- a fast subsequence
  have hbad1 : ∀ k, Tendsto (fun j => Q {z | ∃ c ≤ e.count k, (z.2 j).2 c ≠ decide (z.1 ∈ e.limit c)})
      atTop (𝓝 0) := by
    intro k
    have hm : ∀ j, MeasurableSet {z : Ω × (ℕ → RawStage × Bits) |
        ∃ c ≤ e.count k, (z.2 j).2 c ≠ decide (z.1 ∈ e.limit c)} := fun j => by
      have : {z : Ω × (ℕ → RawStage × Bits) | ∃ c ≤ e.count k, (z.2 j).2 c ≠ decide (z.1 ∈ e.limit c)} =
          ⋃ c, ⋃ (_ : c ≤ e.count k), {z | (z.2 j).2 c ≠ decide (z.1 ∈ e.limit c)} := by ext; simp
      rw [this]
      exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => (measurableSet_eq_fun
        ((measurable_pi_apply c).comp (hz j).snd)
        ((measurable_pi_apply c).comp (hw.comp measurable_fst))).compl
    have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := Q) atTop
      MeasurableSet.empty hm (by
        filter_upwards [hQ3] with z h
        filter_upwards [(finite_Iic (e.count k)).eventually_all.2 fun c _ => h c] with j hj
        simp only [mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
        exact fun c hc => hj c hc)
    simpa using this
  have hbad2 : ∀ k, Tendsto (fun j => Q {z | ∃ c ≤ e.count k, (z.2 j).2 c = true ∧ (z.2 j).1 ∉ e.stage c (r₀ j)})
      atTop (𝓝 0) := by
    intro k
    let M : ℕ → Set (RawStage × Bits) := fun i => {p | ∃ c ≤ e.count k, p.2 c = true ∧ p.1 ∉ e.stage c i}
    have hM : ∀ i, MeasurableSet (M i) := fun i => by
      have : M i = ⋃ c, ⋃ (_ : c ≤ e.count k), {p : RawStage × Bits | p.2 c = true} ∩ {p | p.1 ∈ e.stage c i}ᶜ := by
        ext p
        simp only [M, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, exists_prop]
      rw [this]
      refine MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => MeasurableSet.inter ?_ ?_
      · have hc : Measurable fun p : RawStage × Bits => p.2 c := (measurable_pi_apply c).comp measurable_snd
        exact hc (measurableSet_singleton true)
      · have hc : MeasurableSet {p : RawStage × Bits | p.1 ∈ e.stage c i} := measurable_fst ((he c).1 i)
        exact hc.compl
    have hsr : ∀ j, Measurable (stageRead x e j) := fun j => (hst j).prodMk hw
    have h1 : ∀ j, Q {z | z.2 j ∈ M (r₀ j)} = x.primary.law {ω | stageRead x e (r₀ j) ω ∈ M (r₀ j)} := fun j => by
      have := congrArg (fun μ => μ (M (r₀ j))) (hQ2 j)
      change Q.map (fun z => z.2 j) (M (r₀ j)) = x.primary.law.map (stageRead x e (r₀ j)) (M (r₀ j)) at this
      rw [Measure.map_apply (hz j) (hM _), Measure.map_apply (hsr (r₀ j)) (hM _)] at this
      exact this
    have h2 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := x.primary.law) atTop
      MeasurableSet.empty (fun j => hsr j (hM j)) (by
        filter_upwards [ae_all_iff.2 fun c => (he c).2.2] with ω h
        have h3 : ∀ c ∈ Iic (e.count k), ∀ᶠ j in atTop, ω ∈ e.limit c → rawStage x j ω ∈ e.stage c j := by
          intro c _
          by_cases hc : ω ∈ e.limit c
          · exact (h c hc).mono fun j hj _ => hj
          · exact Eventually.of_forall fun j hj => absurd hj hc
        filter_upwards [(finite_Iic (e.count k)).eventually_all.2 h3] with j hj
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        rintro ⟨c, h4, h5, h6⟩
        exact h6 (hj c h4 (by simpa [stageRead] using h5)))
    rw [measure_empty] at h2
    exact (h2.comp hr₀.tendsto_atTop).congr fun j => (h1 j).symm
  obtain ⟨s, hs, hsb⟩ := extraction_forall_of_eventually fun k : ℕ =>
    ((hbad1 k).eventually_le_const (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) k)).and
      ((hbad2 k).eventually_le_const (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) k))
  let y := rebuilt x (r₀ ∘ s) Q s
  have hco : ∀ z k, primaryCoordinate y.primary z k = homeoOf (z.2 (s k)).1.2.1 :=
    fun z k => coordinate_rebuilt x (r₀ ∘ s) Q s z k
  have hpm : Measurable fun p : RawStage × Bits => p.1.2.1 := measurable_fst.snd.fst
  have hcharts : HasMeasurableCharts y.primary := fun k => by
    have h1 : @Measurable _ _ _ pairMeasurable fun z : Ω × (ℕ → RawStage × Bits) =>
        pairOf (homeoOf (z.2 (s k)).1.2.1) := measurable_pairOf_homeoOf.comp (hpm.comp (hz (s k)))
    simp only [hco]
    exact ⟨(@measurable_fst _ _ (borel _) (borel _)).comp h1, (@measurable_snd _ _ (borel _) (borel _)).comp h1⟩
  refine ⟨_, inferInstance, y, r₀ ∘ s, ⟨hr₀.comp hs, hQ, rfl, Prod.fst, fun k z => z.2 (s k),
    ⟨measurable_fst, fun ω => ⟨(ω, fun j => stageRead x e j ω), rfl⟩, hQ0⟩, hQ1, fun z => ⟨rfl, rfl, rfl⟩, fun k => ⟨(hz (s k)).fst.fst, hz (s k), (hst _).prodMk hw, hQ2 (s k)⟩,
    ?_, fun k => (hsb k).1, fun k => (hsb k).2⟩, hcharts, ?_, P538.rawEL_measurable y hcharts, ?_⟩
  · refine ae_all_iff.2 fun k => ?_
    have hI : MeasurableSet {p : RawStage × Bits | Inverse p.1.2.1} := hpm measurableSet_inverse
    have h1 := (ae_map_iff ((hst (r₀ (s k))).prodMk hw).aemeasurable hI).2
      (Eventually.of_forall fun ω => inverse_pairOf (primaryCoordinate x.primary ω (r₀ (s k))) :
        ∀ᵐ ω ∂x.primary.law, _)
    rw [← hQ2 (s k)] at h1
    filter_upwards [(ae_map_iff (hz (s k)).aemeasurable hI).1 h1] with z h
    refine ⟨rfl, ?_⟩
    change _ = pairOf (primaryCoordinate y.primary z k)
    rw [hco, pairOf_homeoOf h]
  · refine ⟨q, hq, ?_⟩
    have hφ : Measurable fun p : S12.PrimaryInput × (ℕ → UnmarkedSample) => (p.1, fun k => p.2 (s k)) :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun k => (measurable_pi_apply (s k)).comp measurable_snd)
    have h1 : Measurable fun z : Ω × (ℕ → RawStage × Bits) =>
        ((x.primary.limit z.1).tree, fun j => forgetMarks (z.2 j).1.1) :=
      (hpast.fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun j =>
        P538.forgetMarks_measurable.comp (hz j).fst.fst)
    have : IsProbabilityMeasure (Q.map fun z : Ω × (ℕ → RawStage × Bits) =>
        ((x.primary.limit z.1).tree, fun j => forgetMarks (z.2 j).1.1)) :=
      (Measure.isProbabilityMeasure_map_iff h1.aemeasurable).2 inferInstance
    have h2 := compProd_comap_map (Q.map fun z : Ω × (ℕ → RawStage × Bits) =>
        ((x.primary.limit z.1).tree, fun j => forgetMarks (z.2 j).1.1)) hφ
      (q.comap Prod.fst (measurable_fst : Measurable
        (Prod.fst : S12.PrimaryInput × (ℕ → UnmarkedSample) → S12.PrimaryInput)))
    have h3 : (q.comap Prod.fst (measurable_fst : Measurable
        (Prod.fst : S12.PrimaryInput × (ℕ → UnmarkedSample) → S12.PrimaryInput))).comap _ hφ =
        q.comap Prod.fst measurable_fst := rfl
    have h4 : Measurable fun z : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart =>
        ((z.1.1, fun k => z.1.2 (s k)), z.2) := (hφ.comp measurable_fst).prodMk measurable_snd
    have h5 : Measurable fun z : Ω × (ℕ → RawStage × Bits) =>
        (((x.primary.limit z.1).tree, fun j => forgetMarks (z.2 j).1.1), E z.1) :=
      h1.prodMk (hE.measurable_mk.comp measurable_fst)
    rw [h3] at h2
    have hQ5' : Q.map (fun z : Ω × (ℕ → RawStage × Bits) =>
        (((x.primary.limit z.1).tree, fun j => forgetMarks (z.2 j).1.1), E z.1)) =
        Q.map (fun z => ((x.primary.limit z.1).tree, fun j => forgetMarks (z.2 j).1.1)) ⊗ₘ
          q.comap Prod.fst measurable_fst := hQ5
    have h6 := (congrArg (Measure.map fun z : (S12.PrimaryInput × (ℕ → UnmarkedSample)) × EmbeddedPart =>
        ((z.1.1, fun k => z.1.2 (s k)), z.2)) hQ5').trans h2
    rw [Measure.map_map h4 h5, Measure.map_map hφ h1] at h6
    refine (Measure.map_congr ?_).trans h6
    have h7 : ∀ᵐ z ∂Q, embeddedPart x z.1 = E z.1 := by
      have h8 : ∀ᵐ ω ∂Q.map Prod.fst, embeddedPart x ω = E ω := by rw [hQ1]; exact hE.ae_eq_mk
      exact ae_of_ae_map measurable_fst.aemeasurable h8
    filter_upwards [h7] with z h8
    exact Prod.ext rfl h8
  · have hI : ∀ᵐ z ∂Q, ∀ j, Inverse (z.2 j).1.2.1 := ae_all_iff.2 fun j => by
      have hI : MeasurableSet {p : RawStage × Bits | Inverse p.1.2.1} := hpm measurableSet_inverse
      have h1 := (ae_map_iff ((hst (r₀ j)).prodMk hw).aemeasurable hI).2
        (Eventually.of_forall fun ω => inverse_pairOf (primaryCoordinate x.primary ω (r₀ j)) :
          ∀ᵐ ω ∂x.primary.law, _)
      rw [← hQ2 j] at h1
      exact (ae_map_iff (hz j).aemeasurable hI).1 h1
    change ∀ᵐ z ∂Q, _
    filter_upwards [hQ4, hI] with z h1 h2 q k
    obtain ⟨l, hl⟩ := lengths_tendsto h1 q k
    have h3 : ∀ j, (rawVariationalArray y z).value j q k / ENNReal.ofReal ((unit ∘ (r₀ ∘ s)) j) =
        P538.bufferedELReader q k (z.2 (s j)).1.2.1.2 / ENNReal.ofReal (unit (r₀ (s j))) := fun j => by
      have h4 : (⟨(primaryCoordinate y.primary z j).symm, (primaryCoordinate y.primary z j).symm.continuous⟩ :
          SphereContinuous) = (z.2 (s j)).1.2.1.2 := by
        rw [hco]; exact congrArg Prod.snd (pairOf_homeoOf (h2 (s j)))
      change P538.bufferedELReader q k ⟨(primaryCoordinate y.primary z j).symm, _⟩ / _ = _
      rw [h4]; rfl
    have h4 := hl.comp hs.tendsto_atTop
    have h5 : Tendsto (fun j => (rawVariationalArray y z).value j q k /
        ENNReal.ofReal ((unit ∘ (r₀ ∘ s)) j)) atTop (𝓝 l) := h4.congr fun j => (h3 j).symm
    rw [h5.liminf_eq]
    exact h5

#print axioms exists_follows
end CriticalFK.P1382

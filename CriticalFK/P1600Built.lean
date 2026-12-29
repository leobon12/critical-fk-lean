import CriticalFK.P1600Glue
import CriticalFK.P1600Late
import CriticalFK.P1600Read
import CriticalFK.P1600Near
import CriticalFK.P1382Use
import CriticalFK.P1382Build

/-! P1600: the surface which is read from a coupled member: charts, neutrality, laws, all readings. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01 hiding stageRead
open P1382

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

def built (x : RawSurfaceData Ω) (r : ℕ → ℕ) (μ : Measure Ω') (π : Ω' → Ω) (Z : Ω' → ℕ → RawStage × Bits) :
    RawSurfaceData Ω' where
  primary :=
    { law := μ
      scale := x.primary.scale ∘ r
      finite := fun k z => (Z z k).1.1
      limit := fun z => x.primary.limit (π z)
      placement := fun z k => placeOf (Z z k).1.1 (homeoOf (Z z k).1.2.1) }
  sphere := fun z => x.sphere (π z)
  height := fun z => x.height (π z)

/-- The member which belongs to a surface: E is a measurable version of the embedded part. -/
def memberOf (x : RawSurfaceData Ω) (T : CostUnits) (e : Events Ω) (E : Ω → EmbeddedPart)
    (q : Kernel S12.PrimaryInput EmbeddedPart) : Member Ω S12.PrimaryInput EmbeddedPart RawStage UnmarkedSample where
  t ω := (x.primary.limit ω).tree
  e := E
  a := rawStage x
  b s := forgetMarks s.1
  w ω c := decide (ω ∈ e.limit c)
  v := readTests T
  q := q

theorem exists_member {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) {T : CostUnits} (hT : T.Positive)
    {e : Events Ω} (he : e.Valid x) : ∃ E q, embeddedPart x =ᵐ[x.primary.law] E ∧
      (memberOf x T e E q).Ok x.primary.law := by
  obtain ⟨hP, hpast, -, q, hq, hn⟩ := P589.surface_core κ x hx
  have hE : AEMeasurable (embeddedPart x) x.primary.law :=
    measurable_snd.comp_aemeasurable (P589.SurfaceInputMeasurable_of κ Ω x hx).2
  refine ⟨hE.mk _, q, hE.ae_eq_mk, ⟨hpast.fst, hE.measurable_mk, stage_measurable hx,
    P538.forgetMarks_measurable.comp measurable_fst, ?_, measurable_readTests hT, hq, ?_⟩⟩
  · refine measurable_pi_iff.2 fun c => measurable_to_bool ?_
    have : (fun ω => decide (ω ∈ e.limit c)) ⁻¹' {true} = e.limit c := by ext; simp
    change MeasurableSet ((fun ω => decide (ω ∈ e.limit c)) ⁻¹' {true})
    rw [this]; exact (he c).2.1
  · refine (neut_iff (q := q) hpast.fst hpast.snd hE.measurable_mk).2 ((Measure.map_congr ?_).trans hn)
    filter_upwards [hE.ae_eq_mk] with ω hω
    exact Prod.ext rfl hω.symm

section
variable {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {e : Events Ω} {E : Ω → EmbeddedPart}
  {q : Kernel S12.PrimaryInput EmbeddedPart} {r : ℕ → ℕ} {μ : Measure Ω'} [IsProbabilityMeasure μ] {π : Ω' → Ω}
  {Z : Ω' → ℕ → RawStage × Bits}

omit [IsProbabilityMeasure μ] in
theorem law_transfer (hx : IsSurface κ x) (hm : (memberOf x T e E q).Ok x.primary.law)
    (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) (j : ℕ) {M : Set (RawStage × Bits)}
    (hM : MeasurableSet M) (hae : ∀ᵐ ω ∂x.primary.law, stageRead x e (r j) ω ∈ M) : ∀ᵐ z ∂μ, Z z j ∈ M := by
  have h1 := (ae_map_iff ((stage_measurable hx (r j)).prodMk hm.w).aemeasurable hM).2 hae
  have h2 := h.law j
  change _ = x.primary.law.map (stageRead x e (r j)) at h2
  exact (ae_map_iff (h.stage j).aemeasurable hM).1 (h2 ▸ h1)

/-- Probability of a wrong copy among the first events. -/
theorem bad_bits (hm : (memberOf x T e E q).Ok x.primary.law)
    (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) (n : ℕ) :
    Tendsto (fun j => μ {z | ∃ c ≤ n, (Z z j).2 c ≠ decide (π z ∈ e.limit c)}) atTop (𝓝 0) := by
  have hM : ∀ j, MeasurableSet {z | ∃ c ≤ n, (Z z j).2 c ≠ decide (π z ∈ e.limit c)} := fun j => by
    have : {z | ∃ c ≤ n, (Z z j).2 c ≠ decide (π z ∈ e.limit c)} =
        ⋃ c, ⋃ (_ : c ≤ n), {z | (Z z j).2 c ≠ decide (π z ∈ e.limit c)} := by ext; simp
    rw [this]
    exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => (measurableSet_eq_fun
      ((measurable_pi_apply c).comp (h.stage j).snd) ((measurable_pi_apply c).comp (hm.w.comp h.mπ))).compl
  have := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop MeasurableSet.empty hM (by
    filter_upwards [h.bits] with z hz
    filter_upwards [(finite_Iic n).eventually_all.2 fun c _ => hz c] with j hj
    simp only [mem_empty_iff_false, iff_false, not_exists, not_and, not_not]
    exact fun c hc => hj c hc)
  simpa using this

omit [IsProbabilityMeasure μ] in
/-- Probability that a stage event fails although its limit event holds. -/
theorem bad_stage (hx : IsSurface κ x) (he : e.Valid x) (hm : (memberOf x T e E q).Ok x.primary.law)
    (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) (hr : StrictMono r) (n : ℕ) :
    Tendsto (fun j => μ {z | ∃ c ≤ n, (Z z j).2 c = true ∧ (Z z j).1 ∉ e.stage c (r j)}) atTop (𝓝 0) := by
  have hP := (P589.surface_core κ x hx).1
  let M : ℕ → Set (RawStage × Bits) := fun i => {p | ∃ c ≤ n, p.2 c = true ∧ p.1 ∉ e.stage c i}
  have hM : ∀ i, MeasurableSet (M i) := fun i => by
    have : M i = ⋃ c, ⋃ (_ : c ≤ n), {p : RawStage × Bits | p.2 c = true} ∩ {p | p.1 ∈ e.stage c i}ᶜ := by
      ext p
      simp only [M, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, exists_prop]
    rw [this]
    refine MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => MeasurableSet.inter ?_ ?_
    · have hc : Measurable fun p : RawStage × Bits => p.2 c := (measurable_pi_apply c).comp measurable_snd
      exact hc (measurableSet_singleton true)
    · have hc : MeasurableSet {p : RawStage × Bits | p.1 ∈ e.stage c i} := measurable_fst ((he c).1 i)
      exact hc.compl
  have hsr : ∀ i, Measurable (stageRead x e i) := fun i => (stage_measurable hx i).prodMk hm.w
  have h1 : ∀ j, μ {z | Z z j ∈ M (r j)} = x.primary.law {ω | stageRead x e (r j) ω ∈ M (r j)} := fun j => by
    have h2 := h.law j
    change _ = x.primary.law.map (stageRead x e (r j)) at h2
    have := congrArg (fun μ => μ (M (r j))) h2
    simp only [Measure.map_apply (h.stage j) (hM _), Measure.map_apply (hsr (r j)) (hM _)] at this
    exact this
  have h2 := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := x.primary.law) atTop
    MeasurableSet.empty (fun i => hsr i (hM i)) (by
      filter_upwards [ae_all_iff.2 fun c => (he c).2.2] with ω h
      have h3 : ∀ c ∈ Iic n, ∀ᶠ j in atTop, ω ∈ e.limit c → rawStage x j ω ∈ e.stage c j := by
        intro c _
        by_cases hc : ω ∈ e.limit c
        · exact (h c hc).mono fun j hj _ => hj
        · exact Eventually.of_forall fun j hj => absurd hj hc
      filter_upwards [(finite_Iic n).eventually_all.2 h3] with j hj
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      rintro ⟨c, h4, h5, h6⟩
      exact h6 (hj c h4 (by simpa [stageRead] using h5)))
  rw [measure_empty] at h2
  exact (h2.comp hr.tendsto_atTop).congr fun j => (h1 j).symm

omit [IsProbabilityMeasure μ] in
theorem coordinate_built (z : Ω') (k : ℕ) :
    primaryCoordinate (built x r μ π Z).primary z k = homeoOf (Z z k).1.2.1 := coordinate_placeOf _ z k _ rfl

omit [IsProbabilityMeasure μ] in
theorem built_charts (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) :
    HasMeasurableCharts (built x r μ π Z).primary := fun k => by
  have hpm : Measurable fun p : RawStage × Bits => p.1.2.1 := measurable_fst.snd.fst
  have h1 : @Measurable _ _ _ pairMeasurable fun z => pairOf (homeoOf (Z z k).1.2.1) :=
    measurable_pairOf_homeoOf.comp (hpm.comp (h.stage k))
  simp only [coordinate_built]
  exact ⟨(@measurable_fst _ _ (borel _) (borel _)).comp h1, (@measurable_snd _ _ (borel _) (borel _)).comp h1⟩

omit [IsProbabilityMeasure μ] in
/-- The stages of the new surface are the copies, up to the copy of the sphere. -/
theorem built_stage (hx : IsSurface κ x) (hm : (memberOf x T e E q).Ok x.primary.law)
    (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) :
    ∀ᵐ z ∂μ, ∀ k, (Z z k).1.1 = (built x r μ π Z).primary.finite k z ∧
      (Z z k).1.2.1 = (rawStage (built x r μ π Z) k z).2.1 := by
  have hpm : Measurable fun p : RawStage × Bits => p.1.2.1 := measurable_fst.snd.fst
  refine ae_all_iff.2 fun k => ?_
  filter_upwards [law_transfer hx hm h k (hpm measurableSet_inverse)
    (Eventually.of_forall fun ω => inverse_pairOf (primaryCoordinate x.primary ω (r k)))] with z hz
  refine ⟨rfl, ?_⟩
  change _ = pairOf (primaryCoordinate (built x r μ π Z).primary z k)
  rw [coordinate_built, pairOf_homeoOf hz]

theorem built_neutral (hE : embeddedPart x =ᵐ[x.primary.law] E) (hm : (memberOf x T e E q).Ok x.primary.law)
    (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) : IsNeutralEmbedding (built x r μ π Z) := by
  have := hm.q
  refine ⟨q, hm.q, ?_⟩
  have h1 := (neut_iff (hm.t.comp h.mπ) (h.past hm) (hm.e.comp h.mπ)).1 h.neut
  refine (Measure.map_congr ?_).trans h1
  have h2 : ∀ᵐ z ∂μ, embeddedPart x (π z) = E (π z) := ae_of_ae_map h.mπ.aemeasurable (h.base.symm ▸ hE)
  filter_upwards [h2] with z hz
  exact Prod.ext rfl hz

/-- The bounds from some stage on. -/
theorem built_late (hx : IsSurface κ x) (hm : (memberOf x T e E q).Ok x.primary.law)
    (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) (hr : StrictMono r)
    (hs : Function.Surjective π) (ho : ∀ A, μ (π ⁻¹' A) = x.primary.law A) {N : ℕ}
    (b1 : ∀ j, N ≤ j → μ {z | ∃ c ≤ e.count j, (Z z j).2 c ≠ decide (π z ∈ e.limit c)} ≤ (2⁻¹ : ℝ≥0∞) ^ j)
    (b2 : ∀ j, N ≤ j → μ {z | ∃ c ≤ e.count j, (Z z j).2 c = true ∧ (Z z j).1 ∉ e.stage c (r j)} ≤ (2⁻¹ : ℝ≥0∞) ^ j) :
    FollowsLate x e (built x r μ π Z) r :=
  ⟨hr, ‹IsProbabilityMeasure μ›, rfl, π, fun j z => Z z j, N, ⟨h.mπ, hs, ho⟩, h.base, fun _ => ⟨rfl, rfl, rfl⟩, fun j =>
    ⟨(h.stage j).fst.fst, h.stage j, (stage_measurable hx _).prodMk hm.w, h.law j⟩, built_stage hx hm h, b1, b2⟩

end

end CriticalFK.P1600

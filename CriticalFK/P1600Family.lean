import CriticalFK.P1600Built

/-! P1600: a family over one input is recoupled at once: all readings of all members converge, and every member follows its
own list of events. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01 hiding stageRead
open P1382

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem read_congr {g : ReadChart} (T : CostUnits) (i : ℕ) {s t : RawStage} (h1 : s.1 = t.1)
    (h2 : ownMap g s = ownMap g t) : read g T i s = read g T i t := by
  have h3 : mapOf s = mapOf t := by unfold mapOf; rw [h1]
  unfold read
  rw [h2, h3]

theorem ownMap_congr {g : ReadChart} (hg : g ≠ .marks) {s t : RawStage} (h : s.2.1 = t.2.1) :
    ownMap g s = ownMap g t := by
  cases g with
  | marks => exact absurd rfl hg
  | finite => rfl
  | sphere =>
    refine ContinuousMap.ext fun z => ?_
    change s.2.1.2 z = t.2.1.2 z
    rw [h]

theorem surfaceValues_read (g : ReadChart) (y : RawSurfaceData Ω) (T : CostUnits) (r : ℕ → ℕ) (j : ℕ) (ω : Ω) :
    surfaceValues g y (T.restrict r) j ω = read g T (r j) (rawStage y j ω) := rfl

theorem profiles_measurable {g : ReadChart} {y : RawSurfaceData Ω} {T : CostUnits}
    (hv : ∀ j, Measurable (surfaceValues g y T j)) : Measurable (surfaceProfiles g y T) := by
  have hc : ∀ j a q k, Measurable fun ω => surfaceValues g y T j ω a q k :=
    fun j a q k => (measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply a).comp (hv j)))
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun q => ?_
  exact ((Measurable.iSup fun k => Measurable.liminf fun j => (hc j a q k).fst).prodMk
    (Measurable.iSup fun k => Measurable.limsup fun j => (hc j a q k).fst)).prodMk
    ((Measurable.iSup fun k => Measurable.liminf fun j => (hc j a q k).snd).prodMk
    (Measurable.iSup fun k => Measurable.limsup fun j => (hc j a q k).snd))

section
variable {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {e : Events Ω} {E : Ω → EmbeddedPart}
  {q : Kernel S12.PrimaryInput EmbeddedPart} {r : ℕ → ℕ} {μ : Measure Ω'} {π : Ω' → Ω}
  {Z : Ω' → ℕ → RawStage × Bits}

theorem built_raw_measurable (hx : IsSurface κ x) (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) (j : ℕ) :
    Measurable (rawStage (built x r μ π Z) j) :=
  (h.stage j).fst.fst.prodMk (((built_charts h j).1.prodMk (built_charts h j).2).prodMk
    (((P589.surface_core κ x hx).2.2.1.comp h.mπ).prodMk ((height_measurable hx).comp h.mπ)))

/-- All readings converge; in the chart `marks` lower and upper profile agree. -/
theorem built_reads (hT : T.Positive) (hx : IsSurface κ x) (hm : (memberOf x T e E q).Ok x.primary.law)
    (h : Coupled (memberOf x T e E q) x.primary.law r μ π Z) {B : ℕ → Set (S09.SphereMarked × ℝ)}
    (hBm : ∀ c, MeasurableSet (B c))
    (hB : ∀ (p : ℕ → S09.SphereMarked × ℝ) (q : S09.SphereMarked × ℝ),
      (∀ c, ∀ᶠ j in atTop, (p j ∈ B c ↔ q ∈ B c)) →
      TendstoUniformly (fun j z => S16.prescribedNormalization (p j).1.1.2 z)
        (S16.prescribedNormalization q.1.1.2) atTop)
    {φ : ℕ → ℕ} (hφ : ∀ c, e.limit (φ c) = {ω | (x.sphere ω, x.height ω) ∈ B c}) :
    HasSurfaceLimits (built x r μ π Z) (T.restrict r) := by
  have hbits : ∀ᵐ z ∂μ, ∀ j c, ((Z z j).2 (φ c) = true ↔ (Z z j).1.2.2 ∈ B c) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun c => ?_
    have m1 : MeasurableSet {p : RawStage × Bits | p.2 (φ c) = true} :=
      ((measurable_pi_apply (φ c)).comp measurable_snd :
        Measurable fun p : RawStage × Bits => p.2 (φ c)) (measurableSet_singleton true)
    have m2 : MeasurableSet {p : RawStage × Bits | p.1.2.2 ∈ B c} := measurable_fst.snd.snd (hBm c)
    refine law_transfer hx hm h j (M := {p : RawStage × Bits | p.2 (φ c) = true ↔ p.1.2.2 ∈ B c}) (m1.iff m2)
      (Eventually.of_forall fun ω => ?_)
    change decide (ω ∈ e.limit (φ c)) = true ↔ (x.sphere ω, x.height ω) ∈ B c
    rw [hφ, decide_eq_true_iff]; rfl
  have hst := built_stage hx hm h
  have htest : ∀ᵐ z ∂μ, Settles fun j => readTests T (r j) (Z z j).1 := h.tests
  intro g
  have hv : ∀ j, Measurable (surfaceValues g (built x r μ π Z) (T.restrict r) j) := fun j => by
    have h1 : Measurable (read g T (r j)) := measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun q =>
      measurable_pi_iff.2 fun k => (measurable_read g hT (r j) a q k).1.prodMk (measurable_read g hT (r j) a q k).2
    exact h1.comp (built_raw_measurable hx h j)
  have hlim : g ≠ .marks → ∀ᵐ z ∂μ, ∃ v : StageValues,
      Tendsto (fun j => surfaceValues g (built x r μ π Z) (T.restrict r) j z) atTop (𝓝 v) := fun hg => by
    filter_upwards [hst, htest] with z h1 h2
    obtain ⟨v, h3⟩ := read_tendsto h2 g
    refine ⟨v, h3.congr fun j => ?_⟩
    rw [surfaceValues_read]
    exact read_congr T (r j) (h1 j).1 (ownMap_congr hg (h1 j).2)
  refine ⟨hv, profiles_measurable hv, hlim, ?_⟩
  by_cases hg : g = .marks
  swap
  · exact (hlim hg).mono fun _ ⟨_, h1⟩ => envelopes_of_tendsto h1
  subst hg
  change ∀ᵐ z ∂μ, _
  filter_upwards [hst, htest, hbits, h.bits] with z h1 h2 h3 h4
  obtain ⟨v, h5⟩ := read_tendsto h2 .marks
  refine envelopes_of_near (X := surfaceStage (built x r μ π Z) z) (f := surfaceMap .marks (built x r μ π Z) z)
    (g := fun j => ownMap .marks (Z z j).1) (T.restrict r) (v := v)
    (fun j => ⟨(primaryCoordinate (built x r μ π Z).primary z j).symm.trans (gaugeMap .marks (x.sphere (π z)).1), fun w => by
      simp [surfaceMap, stageMap, built]⟩)
    (fun j => ⟨(primaryCoordinate (built x r μ π Z).primary z j).symm.trans (gaugeMap .marks (Z z j).1.2.2.1.1), fun w => by
      change gaugeMap .marks _ ((Z z j).1.2.1.2 w) = _
      rw [(h1 j).2]; rfl⟩) (h5.congr fun j => ?_) ?_
  · have h6 : surfaceStage (built x r μ π Z) z j = mapOf (Z z j).1 := by
      unfold mapOf; rw [(h1 j).1]; rfl
    change _ = valuesOf (surfaceStage (built x r μ π Z) z) (fun j => ownMap .marks (Z z j).1) (T.restrict r) j
    have h7 : surfaceStage (built x r μ π Z) z = fun j => mapOf (Z z j).1 := funext fun j => by
      unfold mapOf; rw [(h1 j).1]; rfl
    rw [h7]; rfl
  · have h6 := hB (fun j => (Z z j).1.2.2) (x.sphere (π z), x.height (π z)) fun c => by
      filter_upwards [h4 (φ c)] with j hj
      rw [← h3 j c, hj]
      change decide (π z ∈ e.limit (φ c)) = true ↔ _
      rw [hφ, decide_eq_true_iff]; rfl
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1 h6 ε hε] with j hj w
    have h8 := hj ((rawStage (built x r μ π Z) j z).2.1.2 w)
    rw [← (h1 j).2] at h8
    have e1 : surfaceMap .marks (built x r μ π Z) z j w =
        S16.prescribedNormalization (x.sphere (π z)).1.2 ((Z z j).1.2.1.2 w) := by
      rw [(h1 j).2]; rfl
    rw [e1]
    exact h8.le

/-- The law of the chart at a stage. -/
theorem late_chart_law {y : RawSurfaceData Ω'} (h : FollowsLate x e y r) (j : ℕ) :
    y.primary.law.map (P557.chartStage y j) = x.primary.law.map (P557.chartStage x (r j)) := by
  obtain ⟨-, -, -, π, Z, N, -, -, -, a4, a5, -⟩ := h
  let _ : MeasurableSpace SphereContinuous := borel _
  have hf : Measurable fun p : RawStage × Bits => p.1.2.1.1 := measurable_fst.snd.fst.fst
  have h1 := congrArg (Measure.map fun p : RawStage × Bits => p.1.2.1.1) (a4 j).2.2.2
  rw [Measure.map_map hf (a4 j).2.1, Measure.map_map hf (a4 j).2.2.1] at h1
  refine (Measure.map_congr ?_).trans h1
  filter_upwards [a5] with ω hω
  exact congrArg Prod.fst (hω j).2.symm

end

/-- **The family coupling.** For events `ev e` of the members there is one recoupling along one subsequence. -/
theorem exists_family {y : ℕ → RawSurfaceData Ω} (hy : P557.OverOneInput y) {T : ℕ → CostUnits}
    (hT : ∀ e, (T e).Positive) {ev : ℕ → Events Ω} (hev : ∀ e, (ev e).Valid (y e)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (z : ℕ → RawSurfaceData Ω') (r : ℕ → ℕ),
      (StandardBorelSpace Ω → StandardBorelSpace Ω') ∧ StrictMono r ∧ ∀ e,
      FollowsLate (y e) (ev e) (z e) r ∧ HasMeasurableCharts (z e).primary ∧ IsNeutralEmbedding (z e) ∧
      HasSurfaceLimits (z e) ((T e).restrict r) ∧ (z e).primary.law = (z 0).primary.law ∧
      ∀ᵐ ω ∂(z 0).primary.law, surfaceInput (z e) ω = surfaceInput (z 0) ω := by
  obtain ⟨B, hBm, hB⟩ := exists_normTests
  have hs : ∀ e, IsSurface .free (y e) := fun e => (hy e).1
  have hP0 := (P589.surface_core _ _ (hs 0)).1
  let f : ℕ → Events Ω := fun e => (ev e).join (nearEvents (y e) B)
  have hf : ∀ e, (f e).Valid (y e) := fun e =>
    (hev e).join (nearEvents_valid (P589.surface_core _ _ (hs e)).2.2.1 (height_measurable (hs e)) hBm)
  choose E q hE hok using fun e => exists_member (hs e) (hT e) (hf e)
  obtain ⟨t, ht, μ, hμ, hμ1, hZ⟩ := family_coupling (P := (y 0).primary.law)
    (m := fun e => memberOf (y e) (T e) (f e) (E e) (q e)) fun e => (hy e).2.1 ▸ hok e
  choose Z hZ using hZ
  have hZ' : ∀ e, Coupled (memberOf (y e) (T e) (f e) (E e) (q e)) (y e).primary.law t μ Prod.fst (Z e) := fun e => by
    rw [(hy e).2.1]; exact hZ e
  -- a fast subsequence
  have h1 : ∀ k : ℕ, ∀ᶠ j in atTop, ∀ e ∈ Iic k,
      μ {z | ∃ c ≤ (f e).count k, (Z e z j).2 c ≠ decide (z.1 ∈ (f e).limit c)} ≤ (2⁻¹ : ℝ≥0∞) ^ k ∧
      μ {z | ∃ c ≤ (f e).count k, (Z e z j).2 c = true ∧ (Z e z j).1 ∉ (f e).stage c (t j)} ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
    fun k => (finite_Iic k).eventually_all.2 fun e _ =>
      ((bad_bits (hok e) (hZ' e) _).eventually_le_const (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) k)).and
        ((bad_stage (hs e) (hf e) (hok e) (hZ' e) ht _).eventually_le_const
          (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) k))
  obtain ⟨s, hsm, hsb⟩ := extraction_forall_of_eventually h1
  have hC := fun e => (hZ' e).sub hsm
  refine ⟨_, inferInstance, fun e => built (y e) (t ∘ s) μ Prod.fst fun z j => Z e z (s j), t ∘ s,
    fun _ => inferInstance, ht.comp hsm,
    fun e => ⟨?_, built_charts (hC e), built_neutral (hE e) (hok e) (hC e), ?_, rfl, ?_⟩⟩
  · exact (built_late (N := e) (hs e) (hok e) (hC e) (ht.comp hsm) (fun ω => ⟨(ω, fun _ => 0), rfl⟩)
      (fun A => by rw [hμ1, (hy e).2.1]) (fun j hj => (hsb j e hj).1) fun j hj => (hsb j e hj).2).left
  · exact built_reads (hT e) (hs e) (hok e) (hC e) hBm hB (φ := fun c => 2 * c + 1) fun c => by
      have a1 : (2 * c + 1) % 2 = 1 := by omega
      have a2 : (2 * c + 1) / 2 = c := by omega
      simp [f, Events.join, nearEvents, a1, a2]
  · change ∀ᵐ z ∂μ, surfaceInput (y e) z.1 = surfaceInput (y 0) z.1
    exact ae_of_ae_map measurable_fst.aemeasurable ((hZ 0).base.symm ▸ (hy e).2.2)

end CriticalFK.P1600

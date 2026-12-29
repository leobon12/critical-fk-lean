import CriticalFK.P1599Input
import CriticalFK.P1600End
import CriticalFK.P535Budgets
import CriticalFK.P534Levels

/-! P534: **limits of all readings for exact sizes** along a subsequence (after `P1600.exists_family` and `P1382.UnitRecoupling_plan`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open I01 hiding stageRead
open P1382 P1600

variable {Ω : Type} [MeasurableSpace Ω]

/-- The member of a surface with additional tests on odd places. -/
def moreTests (x : RawSurfaceData Ω) (T : CostUnits) (e : Events Ω) (E : Ω → EmbeddedPart) (q : Kernel S12.PrimaryInput EmbeddedPart)
    (u : ℕ → RawStage → Bits) : Member Ω S12.PrimaryInput EmbeddedPart RawStage UnmarkedSample :=
  { memberOf x T e E q with v := fun i s n => if n % 2 = 0 then readTests T i s (n / 2) else u i s (n / 2) }

theorem moreTests_ok {x : RawSurfaceData Ω} {T : CostUnits} {e : Events Ω} {E : Ω → EmbeddedPart} {q : Kernel S12.PrimaryInput EmbeddedPart}
    {u : ℕ → RawStage → Bits} {P : Measure Ω} (h : (memberOf x T e E q).Ok P) (hu : ∀ i, Measurable (u i)) :
    (moreTests x T e E q u).Ok P where
  t := h.t
  e := h.e
  a := h.a
  b := h.b
  w := h.w
  q := h.q
  neut := h.neut
  v i := measurable_pi_iff.2 fun n => by
    by_cases hn : n % 2 = 0
    · have h1 : Measurable (readTests T i) := h.v i
      simp only [moreTests, hn, ite_true]; exact measurable_pi_iff.1 h1 (n / 2)
    · simp only [moreTests, hn, ite_false]; exact (measurable_pi_apply _).comp (hu i)

theorem fewer_tests {Ω' : Type} [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {T : CostUnits} {e : Events Ω} {E : Ω → EmbeddedPart}
    {q : Kernel S12.PrimaryInput EmbeddedPart} {u : ℕ → RawStage → Bits} {P : Measure Ω} {r : ℕ → ℕ} {μ : Measure Ω'} {π : Ω' → Ω}
    {Z : Ω' → ℕ → RawStage × Bits} (h : Coupled (moreTests x T e E q u) P r μ π Z) :
    Coupled (memberOf x T e E q) P r μ π Z ∧ ∀ᵐ z ∂μ, Settles fun j => u (r j) (Z z j).1 := by
  refine ⟨⟨h.mπ, h.mZ, h.base, h.law, h.bits, ?_, h.neut⟩, ?_⟩
  · filter_upwards [h.tests] with z hz n
    obtain ⟨b, hb⟩ := hz (2 * n)
    exact ⟨b, hb.mono fun j hj => by simpa [moreTests, memberOf] using hj⟩
  · filter_upwards [h.tests] with z hz n
    obtain ⟨b, hb⟩ := hz (2 * n + 1)
    refine ⟨b, hb.mono fun j hj => ?_⟩
    have a1 : (2 * n + 1) % 2 = 1 := by omega
    have a2 : (2 * n + 1) / 2 = n := by omega
    simpa [moreTests, a1, a2] using hj

/-- One surface of any kind can be recoupled late so that all its readings converge, and any tests of the finite sample settle. -/
theorem follow_reads {κ : SurfaceKind} {x : RawSurfaceData Ω} (hs : IsSurface κ x) {T : CostUnits} (hT : T.Positive)
    {ev : Events Ω} (hev : ev.Valid x) {u : ℕ → PalmSample → Bits} (hu : ∀ i, Measurable (u i)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (z : RawSurfaceData Ω') (r : ℕ → ℕ),
      (StandardBorelSpace Ω → StandardBorelSpace Ω') ∧ StrictMono r ∧
      FollowsLate x ev z r ∧ HasMeasurableCharts z.primary ∧ IsNeutralEmbedding z ∧ HasSurfaceLimits z (T.restrict r) ∧
      ∀ᵐ ω ∂z.primary.law, Settles fun j => u (r j) (z.primary.finite j ω) := by
  obtain ⟨B, hBm, hB⟩ := exists_normTests
  have hP0 := (P589.surface_core _ _ hs).1
  let f : Events Ω := ev.join (nearEvents x B)
  have hf : f.Valid x := hev.join (nearEvents_valid (P589.surface_core _ _ hs).2.2.1 (height_measurable hs) hBm)
  obtain ⟨E, q, hE, hok⟩ := exists_member hs hT hf
  obtain ⟨t, ht, μ, hμ, hμ1, hZ⟩ := family_coupling (P := x.primary.law) (m := fun _ => moreTests x T f E q fun i s => u i s.1)
    fun _ => moreTests_ok hok fun i => (hu i).comp measurable_fst
  obtain ⟨Z, hZ⟩ := hZ 0
  obtain ⟨hZ, hU⟩ := fewer_tests hZ
  have h1 : ∀ k : ℕ, ∀ᶠ j in atTop,
      μ {z | ∃ c ≤ f.count k, (Z z j).2 c ≠ decide (z.1 ∈ f.limit c)} ≤ (2⁻¹ : ℝ≥0∞) ^ k ∧
      μ {z | ∃ c ≤ f.count k, (Z z j).2 c = true ∧ (Z z j).1 ∉ f.stage c (t j)} ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
    fun k => ((bad_bits hok hZ _).eventually_le_const (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) k)).and
        ((bad_stage hs hf hok hZ ht _).eventually_le_const (ENNReal.pow_pos (by simp : (0 : ℝ≥0∞) < 2⁻¹) k))
  obtain ⟨s, hsm, hsb⟩ := extraction_forall_of_eventually h1
  have hC := hZ.sub hsm
  refine ⟨_, inferInstance, built x (t ∘ s) μ Prod.fst fun z j => Z z (s j), t ∘ s, fun _ => inferInstance, ht.comp hsm, ?_,
    built_charts hC, built_neutral hE hok hC, ?_, ?_⟩
  · exact (built_late (N := 0) hs hok hC (ht.comp hsm) (fun ω => ⟨(ω, fun _ => 0), rfl⟩)
      (fun A => by rw [hμ1]) (fun j _ => (hsb j).1) fun j _ => (hsb j).2).left
  · exact built_reads hT hs hok hC hBm hB (φ := fun c => 2 * c + 1) fun c => by
      have a1 : (2 * c + 1) % 2 = 1 := by omega
      have a2 : (2 * c + 1) / 2 = c := by omega
      simp [f, Events.join, nearEvents, a1, a2]
  · exact hU.mono fun z hz n => by
      obtain ⟨b, hb⟩ := hz n
      exact ⟨b, hsm.tendsto_atTop.eventually hb⟩

/-- A late recoupling of an extraction of exact sizes which has the mixed clauses is one. -/
theorem unit_of_late {Ω' : Type} [MeasurableSpace Ω'] {n : ℕ → ℕ} {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (hx : IsUnitChartExtraction n x) (h : FollowsLate x e y r) (hm : Mixed Ω' y) (hc : HasMeasurableCharts y.primary)
    (hn : IsNeutralEmbedding y) : IsUnitChartExtraction (n ∘ r) y := by
  obtain ⟨⟨t, sc, fl, d, en, me, -, -, -, -, fi, -, -⟩, -, ms, mh, h0, ac1, ac2, -, -, -⟩ := id hx
  have hp := h.plain
  have b1 := fun j => finite_law hp j
  obtain ⟨b2, b3, b4⟩ := sphere_law hp ms mh
  obtain ⟨c1, c2, c3, c4⟩ := limit_clauses hp d en me fi
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hm
  have hsc : y.primary.scale = x.primary.scale ∘ r := h.2.2.1
  have hX : UnitClause (y.primary.law.map (surfaceInput y)) := by
    obtain ⟨-, -, -, π, -, p1, p2, p3, -⟩ := hp
    exact P1599.input_of_read (κ := .unit n) hx p1.1 p2 p3
  have hS : y.primary.law.map y.sphere = x.primary.law.map x.sphere := by
    have := congrArg (Measure.map Prod.fst) b4
    rwa [Measure.map_map measurable_fst (b2.prodMk b3), Measure.map_map measurable_fst (ms.prodMk mh)] at this
  have hH : y.primary.law.map y.height = x.primary.law.map x.height := by
    have := congrArg (Measure.map Prod.snd) b4
    rwa [Measure.map_map measurable_snd (b2.prodMk b3), Measure.map_map measurable_snd (ms.prodMk mh)] at this
  refine ⟨⟨t.comp h.1.tendsto_atTop, ?_, fun j => ⟨(b1 j).1, ?_⟩, c1, c2, c3, d1, d2, d3, d4, c4, d5, d6⟩, d7, b2, b3, ?_, hS ▸ ac1,
    hS ▸ ac2, d8, hc, hn, hX⟩
  · rw [hsc, sc]; rfl
  · rw [(b1 j).2, (fl (r j)).2, hsc]; rfl
  · have h3 : ∀ᵐ z ∂x.primary.law.map x.height, z = 0 := (ae_map_iff mh.aemeasurable (measurableSet_singleton 0)).2 h0
    rw [← hH] at h3
    exact ae_of_ae_map b3.aemeasurable h3

/-- The joint budget readings of a finite sample, as bits. -/
def budgetBits (T : ℕ → ℝ) (s : PalmSample) : Bits := fun c =>
  decide (jointBudget s.2.1 (T s.1) (multiBudgetCode c.unpair.1) c.unpair.2)

theorem budgetBits_measurable (T : ℕ → ℝ) : Measurable (budgetBits T) := by
  refine measurable_pi_iff.2 fun c => measurable_to_bool ?_
  change MeasurableSet[⨅ k, MeasurableSpace.map (Sigma.mk k) inferInstance] _
  refine MeasurableSpace.measurableSet_iInf.2 fun k => ?_
  change MeasurableSet (Sigma.mk (β := fun k : ℕ => FiniteSample k × ST1.Flag (ST4.size k)) k ⁻¹' _)
  have : Sigma.mk (β := fun k : ℕ => FiniteSample k × ST1.Flag (ST4.size k)) k ⁻¹' ((fun s : PalmSample => budgetBits T s c) ⁻¹' {true}) =
      Prod.fst ⁻¹' {s : FiniteSample k | jointBudget s (T k) (multiBudgetCode c.unpair.1) c.unpair.2} := by
    ext s; simp [budgetBits]
  rw [this]
  exact (P535.jointBudget_measurableSet k _ _ _).preimage measurable_fst

/-- **Exact sizes with limits of all readings.** -/
theorem unit_surface (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) {n : ℕ → ℕ} {x : RawSurfaceData Ω}
    (hx : IsUnitChartExtraction n x) {T : ℕ → ℝ} (hT : ∀ k, 0 < T k) {g : S09.SphereMarked → ℝ≥0∞} (hg : Freed id n x g) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (r : ℕ → ℕ), (StandardBorelSpace Ω → StandardBorelSpace Ω') ∧
      StrictMono r ∧ IsUnitChartExtraction (n ∘ r) y ∧ HasSurfaceLimits y (sizeUnits T (n ∘ r)) ∧
      (∀ᵐ ω ∂y.primary.law, Settles fun j => budgetBits T (y.primary.finite j ω)) ∧ Freed id (n ∘ r) y g := by
  have hs : IsSurface (.unit n) x := hx
  obtain ⟨ev, hev, hC⟩ := all_transfer P1650.Gap2_of P1651.Gap3_of P1652.Gap4_of P1653.Gap5_of P1654.Gap6_of P1655.Gap7_of
    P1656.Gap8_of (.unit n) Ω x hs (P1382.Gap1_of_shared (P1513.Gap1_of t f) (P1514.Gap2_of t f) (.unit n) Ω x hs)
  obtain ⟨Ω', m, z, r, hb, hr, a1, a2, a3, a4, a5⟩ := follow_reads hs (T := sizeUnits T n) (fun a j => ⟨hT _, one_pos⟩) (ev := grow (ev.join (levelEvents x g)))
    (Events.Valid.join (e := ev) hev (levelEvents_valid hx.2.2.1 hg.measurable))
    (u := fun _ => budgetBits T) fun _ => budgetBits_measurable T
  obtain ⟨N, hN⟩ := a1.splice
  refine ⟨Ω', m, z, r, hb, hr, unit_of_late hx a1 (mixed_splice fun j hj => hC Ω' _ _ (hN j hj).left) a2 a3, a4, a5, freed_late a1 hx.2.2.1 (φ := fun c => 2 * c + 1) (fun c => ?_) (fun c => ?_) hg⟩
  · have b1 : (2 * c + 1) % 2 = 1 := by omega
    have b2 : (2 * c + 1) / 2 = c := by omega
    simp [grow, Events.join, b1, b2]
  · filter_upwards [eventually_ge_atTop c] with j hj
    refine le_trans ?_ (count_le_grow (ev.join (levelEvents x g)) le_rfl)
    have : j ≤ max (ev.count j) ((levelEvents x g).count j) := le_max_right _ _
    change 2 * c + 1 ≤ 2 * max (ev.count j) ((levelEvents x g).count j) + 1
    omega

end CriticalFK.P534
#print axioms CriticalFK.P534.unit_surface

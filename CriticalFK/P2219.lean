import CriticalFK.P2219Path
import CriticalFK.P2186
import CriticalFK.P2178Plan

/-! P2219: `P2178.Gap3`, names are dense. A fixed level is almost surely missed by the sides of a caller (`P2186.caller_miss`); by Fubini almost every sample misses almost every level, and the rest is deterministic (`plenty_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2219
open S07 S08 I01 P1645 P143 P1644 P2186
open P2036 (nd)
open P1153 (path tot)

/-- The hits, jointly in the path and the level. -/
theorem hits_null (μ : Measure (S12.SidePath × ℝ)) [SFinite μ] : NullMeasurableSet {q | Hit q.2 q.1} μ := by
  have hk : ∀ i, Measurable fun q : (S12.SidePath × ℝ) × ℝ≥0 => side q.1.1 i := fun i => (measurable_pi_apply i).comp (measurable_side.comp measurable_fst.fst)
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ (E := {q : (S12.SidePath × ℝ) × ℝ≥0 | (0 < q.2 ∧ 0 < tot q.1.1 q.2) ∧ ∃ i, Val (side q.1.1 i).val q.2 q.1.2}) ?_
  refine ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_const ((meas_val (hk 0) measurable_snd).add (meas_val (hk 1) measurable_snd)))).inter ?_
  change MeasurableSet {q : (S12.SidePath × ℝ) × ℝ≥0 | ∃ i, Val (side q.1.1 i).val q.2 q.1.2}
  simp only [ofPred_exists]
  exact .iUnion fun i => meas_Val (hk i) measurable_snd measurable_fst.snd

/-- **Fubini**: if every level is almost surely missed, almost every level is missed. -/
theorem swap {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω} [SFinite m] {w : Ω → S12.SidePath} (hw : Measurable w) (h : ∀ c, ∀ᵐ ω ∂m, ¬ Hit c (w ω)) :
    ∀ᵐ ω ∂m, ∀ᵐ c : ℝ, ¬ Hit c (w ω) := by
  have mg : Measurable fun q : ℝ × Ω => (w q.2, q.1) := (hw.comp measurable_snd).prodMk measurable_fst
  have hN : NullMeasurableSet {q : ℝ × Ω | Hit q.1 (w q.2)} ((volume : Measure ℝ).prod m) :=
    (hits_null (((volume : Measure ℝ).prod m).map fun q : ℝ × Ω => (w q.2, q.1))).preimage ⟨mg, Measure.AbsolutelyContinuous.rfl⟩
  have h1 : ∀ᵐ q ∂(volume : Measure ℝ).prod m, q ∉ {q : ℝ × Ω | Hit q.1 (w q.2)} := ae_swap hN (.of_forall h)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1 : ∀ᵐ q ∂m.prod (volume : Measure ℝ), q.swap ∉ {q : ℝ × Ω | Hit q.1 (w q.2)})

/-- Almost every sample is ready. -/
theorem ready_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Ready (surfaceInput x ω) := by
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have hprob : IsProbabilityMeasure x.primary.law := by
    rcases hp with h | ⟨n, h⟩
    exacts [(P964.ext_raw hT hF ⟨h, hm⟩).prob, (P964.ext_exact hT hF h).prob]
  have hC : ChainLaw := P1679.Gap6_of hT hF P1678.Gap5_of
  have mw : ∀ b, Measurable fun ω => path (P661.nodePart ((x.primary.limit ω).tree b)) := fun b =>
    P661.path_measurable.comp (P661.nodePart_continuous.measurable.comp ((measurable_pi_apply b).comp (P1819.tree_measurable hx)))
  have h1 : ∀ᵐ ω ∂x.primary.law, ∀ b : S12.Address, ∀ᵐ c : ℝ, ¬ Hit c (path (P661.nodePart ((x.primary.limit ω).tree b))) :=
    ae_all_iff.2 fun b => swap (mw b) fun c => caller_miss hC hp hm b c
  have hQ : FanAe NodeTyp := fun _ _ _ _ _ _ h => fan_typ h
  have h2 : ∀ᵐ ω ∂x.primary.law, ∀ A, NodeTyp (P1160.val (x.primary.limit ω) A) := by
    rcases hp with h | ⟨n, h⟩
    exacts [raw_has hQ (fun μ _ => nodeTyp_null μ) hT hF ⟨h, hm⟩, exact_has hQ (fun μ _ => nodeTyp_null μ) hT hF h]
  filter_upwards [P2078.fit hT hF hx, h1, h2] with ω a1 a2 a3
  have F := P2066.facts_of a1
  have pos : ∀ b k (t : ℝ≥0), (t : ℝ≥0∞) < P598.lifeOf (nd (surfaceInput x ω) b) → 0 < P598.sideOf (nd (surfaceInput x ω) b) k t := fun b k t ht => by
    by_contra hn
    refine (a3 b).1 0 t 0 ht ⟨k, 1 - k, by fin_cases k <;> decide, .inr (.inl (.inl ?_))⟩
    exact not_lt.1 hn
  refine ⟨F, pos, fun b k t ht => ?_, fun b => ?_⟩
  · have h := a1.sam.tree.stop b _ (F.tree.node b) t ht
    change (path (nd (surfaceInput x ω) b)) t k = 0
    rw [h]; rfl
  · filter_upwards [a2 b] with c hc k t ht h0 hv
    exact hc ⟨t, ⟨h0, add_pos (pos b 0 t ht) (pos b 1 t ht)⟩, k, hv⟩

/-- **`P2178.Gap3`: names are dense.** -/
theorem Gap3_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2178.Gap3 := fun g g' _ _ _ _ hy =>
  (ready_ae hT hF hy).mono fun _ R => plenty_of R g g'

end CriticalFK.P2219
#print axioms CriticalFK.P2219.Gap3_of

import CriticalFK.P1311Chart
import CriticalFK.P552CaseAccounting

/-! P1311: `P552.Gap1` for extractions with balanced ring slices, from one statement about the limit alone. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S08 I01 P1153

/-- No jump of a limit path has the size of a rational cutoff, in the unit of the scale or in the unit of the
blue perimeter. -/
def CutoffFree {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ a v, (p.limit ω).tree a = .inr v → ∀ κ : ℚ, 0 < κ → ∀ τ,
    |G (path v) τ| ≠ κ ∧ |G (path v) τ| ≠ κ * (p.limit ω).perimeter []

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- Almost every sample is good. -/
theorem good_ae (hp : IsMarkedPrimaryExtraction p) (hs : ∀ᵐ ω ∂p.law, SliceBalance p ω)
    (hf : ∀ᵐ ω ∂p.law, CutoffFree p ω) : ∀ᵐ ω ∂p.law, Good p ω := by
  have hreq : PrimaryRequests p := hp.1.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [P872.labels_of_marked hp, P872.mesh_of_marked hp, hreq, hp.1.2.2.1.2.2.1, hs, hf]
    with ω h1 h2 h3 h4 h5 h6
  have hn := fun a => (h1 a).2.2.2
  obtain ⟨⟨root, hr⟩, hL, -⟩ := h4
  exact ⟨hp.1.1, hn, fun a => (h1 a).1, fun a => (h1 a).2.1, h5.ring, h5, fun a v hv => (h2.2.1 a 1 one_pos v hv).1,
    hL, blue_limit hp.1.1 hr (hn []), requested hn h3, h6⟩

/-- **Limits of all listed transports**, with every constant. -/
theorem rows (hp : IsMarkedPrimaryExtraction p) [SFinite p.law] (hs : ∀ᵐ ω ∂p.law, SliceBalance p ω)
    (hf : ∀ᵐ ω ∂p.law, CutoffFree p ω) (c : FiniteChartCode) (hc : c.Compilable) (bound : ℕ) :
    ∀ᵐ z ∂limitChartMeasure p c bound, ∀ (b : Fin c.blocks) s t rev k,
      SlotRowQuery.transport s t rev k ∈ c.rows[b] →
      liminf (fun j => (branchValue p c z s t rev k j : ℝ) / p.scale j) atTop =
        (compiledRow c (.transport s t rev k)).compile.macroscopic (fun i => limitCoordinate p c z i) := by
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hg := good_ae hp hs hf
  have h1 : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, Good p z.1 ∧ SeedRange p z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hg.and (seed_range hp.1))
  have h2 := mark_limits hp.1 (hg.mono fun ω h => h.node)
  have hE : MeasurableSet (stableChartEvent p c bound) := by
    have : stableChartEvent p c bound = ⋃ N, ⋂ j ≥ N, finiteChartEvent p c bound j := by
      ext z; simp [stableChartEvent, eventually_atTop]
    rw [this]
    exact .iUnion fun N => .iInter fun j => .iInter fun _ => P1115.event_measurable p c bound j (hp.1.2.1 j).2.1
  unfold limitChartMeasure
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, ae_restrict_mem hE] with z ⟨g, hu⟩ hm hz b s t rev k hq
  have hr : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.mono fun j hj => hj.2
  have hex : ∃ a, RowCompiles c (.transport s t rev k) a := by
    obtain ⟨i, hi, hq⟩ := List.mem_iff_getElem.mp hq
    have h := hc.2 b ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hq
    simpa only [Fin.getElem_fin, hq] using h
  have ht := P552.compiledRow_liminf p c z (.transport s t rev k) hex hr hp.1.1
    (coordinate_limit g hu hm hr) (discrepancy_limit g hr)
  simpa only [slotRowValue, branchValue] using ht

/-- What is asked of the limit alone. -/
def LimitCutoffs : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
  ∀ᵐ ω ∂p.law, CutoffFree p ω

theorem repaired_of_cutoffs (h : LimitCutoffs) : Gap1_repaired := by
  intro Ω _ p hp hs c hc bound
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  exact rows hp hs (h Ω p hp) c hc bound

end CriticalFK.P1311

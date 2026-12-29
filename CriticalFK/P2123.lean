import CriticalFK.P2123Born
import CriticalFK.P2123Stop

/-! P2123: `P1192.Gap5`, birth and stop. The state at the birth of a designated jump converges, and the entry of a terminal
converges, if the state in front of the piece converges. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2123
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ} {s : ChartScales}

/-- Without keys everything holds surely. -/
theorem surely_void (h : ¬ ∃ κ, AlongKeys p c bound s κ) (A : ℕ → Ω × MosaicMarks → Prop) : Surely p c bound s A :=
  fun κ hκ => absurd ⟨κ, hκ⟩ h

/-- One good sample which shows the code of a chart with mass in the limit. -/
theorem good_sample (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : IsBlockExtraction p F L)
    (h0 : limitChartMeasure p c bound ≠ 0) : ∃ x₀ P₀ m₀, P1684.Nice c x₀ P₀ m₀ ∧ Distinct m₀ ∧ MarksSeparate (P865.reqs c) m₀ := by
  have pS := P551.seeds_probability
  have sM : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have pr : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have hn := P1801.nice_ae h1 h3 (.inl h.1.1) h.1.2
  have hd := Measure.ae_ae_of_ae_prod (distinct_ae p.law)
  have hS : MeasurableSet (stableChartEvent p c bound) := P1291.stable_measurable p (fun j => (h.1.1.2.1 j).2.1) c bound
  have h0' : (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) ≠ 0 := fun q => h0 (Measure.restrict_eq_zero.2 q)
  rw [Ne, Measure.measure_prod_null hS] at h0'
  by_contra hno
  refine h0' ?_
  filter_upwards [hn, hd] with ω q1 q2
  refine measure_mono_null (t := {m | ¬ ((∀ c : FiniteChartCode, (∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) →
      P1338.Good p ω c.key.requests m ∧ ∀ᶠ j in atTop, P1684.Nice c (p.finite j ω) (p.scale j) m) ∧ Distinct m)}) ?_ (ae_iff.1 (q1.and q2))
  intro m hm hgood
  have hev : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m := (show ∀ᶠ j in atTop, (ω, m) ∈ finiteChartEvent p c bound j from hm).mono fun j hj => hj.2
  obtain ⟨j, j1, j2⟩ := (hev.and (hgood.1 c hev).2).exists
  exact hno ⟨_, _, _, j2, hgood.2, j1.1.1.2.2⟩

/-- **`P1192.Gap5`.** -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1192.Gap5 := by
  intro Ω _ p F L h c hc bound
  by_cases h0 : limitChartMeasure p c bound = 0
  · exact ⟨∅, by rw [h0]; simp, fun s hs => absurd hs (by simp)⟩
  obtain ⟨x₀, P₀, m₀, N, hD, hm₀⟩ := good_sample h1 h3 h h0
  refine ⟨{s | (∃ κ, AlongKeys p c bound s κ) → Picks p c bound s}, picks_ae h1 h3 h hc, fun s hs => ⟨fun t b hb hg => ?_, fun t a u hr hg => stop_converges h hc hr hg⟩⟩
  by_cases hκ : ∃ κ, AlongKeys p c bound s κ
  · exact born_converges h hc (hs hκ) N hD hm₀ hb hg
  · exact ⟨freshFrame b 1 true, one_pos, ⟨freshFrame_arc _ _ _, ⟨hb.2.1, 1, one_pos, surely_void hκ _⟩, fun k _ => ⟨1, one_pos, surely_void hκ _⟩⟩,
      fun ε _ => surely_void hκ _⟩

end CriticalFK.P2123
#print axioms CriticalFK.P2123.Gap5_of

import CriticalFK.P1630Install
import CriticalFK.P878Columns
import CriticalFK.P1160
import CriticalFK.P966Fine

/-! P1630: Lemma 7.11 for both kinds of extraction at once (random size, exactly n edges). Vocabulary, what holds at
almost every sample of both kinds, and the passage from a chart law which is not zero to one good retained sample. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1630
open I01

/-- Both kinds of common extraction, with the limits of the mosaics. -/
def Extr {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  IsMarkedPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p ∧ HasMosaicLimits p

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem Extr.prob (h : Extr p) : IsProbabilityMeasure p.law := by
  rcases h with h | ⟨n, h, -⟩
  · exact h.1.2.2.1.1
  · exact h.2.2.2.1.1

theorem Extr.meas (h : Extr p) (j : ℕ) : Measurable (p.finite j) := by
  rcases h with h | ⟨n, h, -⟩
  · exact (h.1.2.1 j).2.1
  · exact (h.2.2.1 j).1

theorem Extr.limits (h : Extr p) : HasMosaicLimits p := by
  rcases h with h | ⟨n, -, h⟩
  · exact h.2
  · exact h

theorem Extr.mesh (h : Extr p) : ExplorationMesh p := by
  rcases h with h | ⟨n, h, -⟩
  · exact h.1.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1

/-- The clauses at one sample which `P1374.follow` needs. -/
theorem Extr.base (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h : Extr p) :
    ∀ᵐ ω ∂p.law, P1374.Base p ω := by
  rcases h with h | ⟨n, h, -⟩
  · have pp : IsProbabilityMeasure p.law := h.1.2.2.1.1
    have hs : ∀ᵐ ω ∂p.law, SliceBalance p ω := h.1.2.2.2.2.2.2.2.2.1.mono fun ω h => h.2.2.2.2
    have hready := P1341.ready_ae h1 h3 h
    have hne : ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, P1341.Ready p (ω, m) := by
      have : SFinite mosaicMarkLaw := by
        have := P551.seeds_probability
        unfold mosaicMarkLaw; infer_instance
      exact Measure.ae_ae_of_ae_prod hready
    have h0 : (ae mosaicMarkLaw).NeBot := by
      have := P551.seeds_probability
      refine ae_neBot.2 fun h => ?_
      have h2 : mosaicMarkLaw (Set.univ ×ˢ {([] : List ℕ)}) = 1 := by
        rw [mosaicMarkLaw, Measure.prod_prod]; simp
      rw [h] at h2; simp at h2
    filter_upwards [hne] with ω hω
    obtain ⟨m, hm⟩ := hω.exists
    exact P966.base_of hm.good
  · exact (P1160.exact_base h1 h3 h).mono fun ω h => h.1

theorem stable_measurable (h : Extr p) (c : FiniteChartCode) (bound : ℕ) :
    MeasurableSet (stableChartEvent p c bound) := by
  have : stableChartEvent p c bound = ⋃ N, ⋂ j ≥ N, finiteChartEvent p c bound j := by
    ext z; simp [stableChartEvent, eventually_atTop]
  rw [this]
  exact .iUnion fun N => .iInter fun j => .iInter fun _ => P1115.event_measurable p c bound j (h.meas j)

/-- `Q` holds at almost every retained sample of every compilable chart, from some size on. -/
def OnRetained (Q : FiniteChartCode → PalmSample → ℝ → MosaicMarks → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), Extr p →
    ∀ (B : ℕ) (b : S12.PrivateBuffers B ST1.Sphere), b.Separated →
      ∀ (c : FiniteChartCode) (bound : ℕ), ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), P878.Supported p b c bound z →
        ∀ᶠ j in atTop, Q c (p.finite j z.1) (p.scale j) z.2

/-- **A chart law which is not zero has a retained sample with every almost sure property.** -/
theorem exists_sample (h : Extr p) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (k : ℕ)
    (hk : compiledChartLaw p b k ≠ 0) {Q : Ω × MosaicMarks → Prop}
    (hQ : ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), P878.Supported p b (chartIndex k).1 (chartIndex k).2 z → Q z) :
    ∃ z, P878.Supported p b (chartIndex k).1 (chartIndex k).2 z ∧ Q z := by
  have hc : (chartIndex k).1.Compilable := by
    by_contra hn
    exact hk (ite_eq_right hn)
  rw [compiledChartLaw_of p b k hc] at hk
  by_contra hno
  apply hk
  rw [Measure.restrict_eq_zero, limitChartMeasure, Measure.restrict_apply' (stable_measurable h _ _)]
  refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hQ)
  intro H
  have hs : P878.Supported p b (chartIndex k).1 (chartIndex k).2 z := ⟨hc, hz.2, hz.1.2⟩
  exact hno ⟨z, hs, H hs⟩

end CriticalFK.P1630

import CriticalFK.P1640Observe
import CriticalFK.P1640Spatial
import CriticalFK.P1640Still
import CriticalFK.P969
import CriticalFK.P1513

/-! P1640: the change lemma. If z has the law, sphere, height and limit of an extraction x, almost surely the stages of x
from some size on, and units whose quotient with those of x tends to one, then z is an extraction. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1640
open S08 I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The limit with the numerical readouts of the tree at rational times. -/
def reread (L : PrimaryLimit) : PrimaryLimit := { L with read := fun n => P661.timeRead (P661.readTime n) (L.tree (P661.readAddress n)) }

/-- All samples are ripe. -/
theorem ripe_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {x : PrimaryData Ω} (hx : IsMarkedPrimaryExtraction x) :
    ∀ᵐ ω ∂x.law, Ripe x ω := by
  have X := P964.ext_raw h1 h3 hx
  filter_upwards [P964.base_ae X, X.conv, X.mesh, X.req, hx.1.2.2.2.2.2.2.1] with ω a1 a2 a3 a4 a5
  exact ⟨a1, a2, a3, a4, a5.2⟩

/-- The old observations are Cauchy, for all lists of ranks at once. -/
theorem old_cauchy {x : PrimaryData Ω} (h : PrimaryObservationCauchy x) :
    ∀ᵐ ω ∂x.law, ∀ᵐ m ∂mosaicMarkLaw, ∀ l, CauchyAt x ω (m.1, l) := by
  filter_upwards [ae_all_iff.2 h] with ω hω
  have := P657.seeds_probability
  have h2 : ∀ᵐ m ∂mosaicMarkLaw, CauchyAt x ω m := by
    filter_upwards [ae_all_iff.2 hω] with m hm k i hv hi
    exact hm k hv i hi
  have h3 : ∀ᵐ s ∂seedsLaw, ∀ l, CauchyAt x ω (s, l) := by
    unfold mosaicMarkLaw at h2
    exact (Measure.ae_ae_of_ae_prod h2).mono fun s hs => Measure.ae_count_iff.1 hs
  exact Measure.quasiMeasurePreserving_fst.ae h3

theorem change (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hm : CriticalFK.I01.MosaicLimitsExist)
    {x z : RawSurfaceData Ω} (hx : IsRawChartExtraction x) (hl : z.primary.law = x.primary.law)
    (hlim : ∀ ω, z.primary.limit ω = reread (x.primary.limit ω)) (hs : z.sphere = x.sphere) (hh : z.height = x.height)
    (hr : Ratio atTop z.primary.scale x.primary.scale)
    (hf : ∀ j, 0 < z.primary.scale j ∧ Measurable (z.primary.finite j) ∧ z.primary.law.map (z.primary.finite j) = pairLaw (z.primary.scale j))
    (hev : ∀ᵐ ω ∂x.primary.law, ∀ᶠ j in atTop, (⟨z.primary.finite j ω, z.primary.placement ω j⟩ : Stage) =
      ⟨x.primary.finite j ω, x.primary.placement ω j⟩)
    (hz : ∀ᵐ ω ∂x.primary.law, ∀ j, FineStage ⟨z.primary.finite j ω, z.primary.placement ω j⟩)
    (hc : HasMeasurableCharts z.primary) (hn : IsNeutralEmbedding z) : IsRawChartExtraction z := by
  have hX : K13.HasExploration (z.primary.law.map (surfaceInput z)) := by
    refine K15.explored_congr ?_ hx.2.2.2
    have e : surfaceInput z = surfaceInput x := funext fun ω => by
      have e1 : primaryPlaces z.primary ω = primaryPlaces x.primary ω := by unfold primaryPlaces; rw [hlim]; rfl
      simp only [surfaceInput, embeddedPart, placedCells, hlim, hs, hh, e1, reread]
    rw [e, hl]
  obtain ⟨⟨hp, e1, e2, e3, e4, e5⟩, -, -⟩ := hx
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hp.1
  have pr : IsProbabilityMeasure x.primary.law := a3.1
  have hS : ∀ᵐ ω ∂x.primary.law, Shift x.primary z.primary ω := hev.mono fun ω h => ⟨a1, hr, ⟨_, hlim ω⟩, h⟩
  have hR := ripe_ae h1 h3 hp
  have hL : z.primary.limit = fun ω => reread (x.primary.limit ω) := funext hlim
  have mt : Measurable fun ω => (z.primary.limit ω).tree := by rw [hL]; exact a3.2.1
  have hP : IsPrimaryExtraction z.primary := by
    refine ⟨ratio_top a1 hr, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨law, scale, finite, limit, placement⟩, sphere, height⟩ := z
      dsimp only at hl hL ⊢
      subst hl hL
      exact a3
    · obtain ⟨⟨law, scale, finite, limit, placement⟩, sphere, height⟩ := z
      dsimp only at hl hL ⊢
      subst hl hL
      exact a4
    · obtain ⟨⟨law, scale, finite, limit, placement⟩, sphere, height⟩ := z
      dsimp only at hl hL ⊢
      subst hl hL
      exact a5
    · refine P661.joint_of z.primary (hl ▸ a3.1) (fun j => ?_) mt (fun ω n => by rw [hlim]; rfl) ?_ ?_
      · exact (Measurable.of_eval fun a => P505.finitePrimary_measurable (z.primary.scale j) (pairAreaUnit (z.primary.scale j)) a).comp (hf j).2.1
      · rw [hl]
        filter_upwards [still_ae h1 h3 hp] with ω h
        rw [hlim]; exact h
      · rw [hl]
        filter_upwards [hS, hR] with ω S R using S.node R.base.node
    · unfold PrimaryCellComparison
      rw [hl]
      filter_upwards [hS, hR, a7] with ω S R h
      refine ⟨fun a ε hε => ?_, S.flags R⟩
      filter_upwards [h.1 a ε hε, S.cell_ev a] with j h1 h2
      rw [h2, S.cell]; exact h1
    · unfold PrimaryLabels
      rw [hl]
      filter_upwards [hS, hR, a8] with ω S R h a
      obtain ⟨b1, b2, b3, -⟩ := h a
      refine ⟨?_, fun i => ?_, ?_, S.node R.base.node a⟩
      · rw [S.sources]; exact b1.congr' (S.finite.mono fun j h => by simp only [h])
      · rw [S.targets]; exact (b2 i).congr' (S.finite.mono fun j h => by simp only [h])
      · rw [S.tree, S.fresh, S.perimeter, S.sources]; exact b3
    · unfold ExplorationMesh
      rw [hl]
      filter_upwards [hS, a9] with ω S h
      exact ⟨S.sweepMesh h.1, S.endMesh h.2.1, S.ringMesh h.2.2.1, S.ringBalance h.2.2.2.1, S.sliceBalance h.2.2.2.2⟩
    · unfold PrimaryCellsFill
      rw [hl]
      filter_upwards [hS, a10] with ω S h
      rw [S.tree, S.cell, S.perimeter, S.area]; exact h
    · unfold PrimaryRequests
      rw [hl]
      filter_upwards [hS, a11] with ω S h
      exact S.requests h
    · have hq := Measure.ae_ae_of_ae_prod (P1160.quiet_ae (p := x.primary) a3.2.1 (hR.mono fun ω h => h.conv.good))
      intro k
      rw [hl]
      filter_upwards [hS, hR, old_cauchy a12, hq] with ω S R b1 b2
      filter_upwards [b1, b2] with m b1 b2 hv i hi
      exact S.cauchy R b1 b2 k i hv hi
  refine ⟨⟨⟨hP, hm Ω _ hP⟩, hs ▸ e1, hh ▸ e2, ?_, ?_, ?_⟩, hc, hn, hX⟩
  · rw [hl, hs, hh]; exact e3
  · rw [hl, hs, hh]; exact e4
  · rw [hl]
    filter_upwards [hS, hz, e5] with ω S h1 h2
    exact spatial_change S (by rw [hs]) (by rw [hh]) h1 h2

end CriticalFK.P1640

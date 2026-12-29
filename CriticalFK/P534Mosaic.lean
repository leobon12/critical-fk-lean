import CriticalFK.P534Bare
import CriticalFK.P1160
import CriticalFK.P1456
import CriticalFK.P1457
import CriticalFK.P590Hyp

/-! P534: **mosaic limits for exact sizes** (after P1456, P1457 and P538Stars). Input besides the primary clauses: no area is lost in the limit tree. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open I01 S48 P1153

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {n : ℕ → ℕ}

theorem unit_scale_top (hp : IsUnitPrimaryExtraction n p) : Tendsto p.scale atTop atTop := by
  rw [hp.2.1]; exact unitScale_tendsto.comp hp.1

/-- Almost every sample is good. -/
theorem unit_good (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsUnitPrimaryExtraction n p) :
    ∀ᵐ ω ∂p.law, P1311.Good p ω := by
  have hs := unit_scale_top hp
  have hg := P1160.exact_good h1 h3 hp
  obtain ⟨-, -, -, hD, -, -, -, -, hlab, hmesh, -, hreq, -⟩ := hp
  filter_upwards [hlab, hmesh, hreq, hD.2.2.1, hg] with ω k1 k2 k3 k4 k5
  have hn := fun a => (k1 a).2.2.2
  obtain ⟨⟨root, hr⟩, hL, -⟩ := k4
  refine ⟨hs, hn, fun a => (k1 a).1, fun a => (k1 a).2.1, k2.2.2.2.1, k2.2.2.2.2,
    fun a v hv => (k2.2.1 a 1 one_pos v hv).1, hL, blue_limit hs hr (hn []), requested hn k3, fun a v hv κ hκ τ => ?_⟩
  have h2 := (k5 a).free κ hκ τ
  unfold P1160.val at h2
  rw [hv] at h2
  exact h2

/-- **Mosaic limits**, on the given experiment. -/
theorem unit_mosaics (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsUnitPrimaryExtraction n p)
    (hw : ∀ᵐ ω ∂p.law, P1456.Conserves (p.limit ω).tree) : HasMosaicLimits p := by
  have hg := unit_good h1 h3 hp
  have hs := unit_scale_top hp
  have hprob : IsProbabilityMeasure p.law := hp.2.2.2.1.1
  have hf : ∀ j, Measurable (p.finite j) := fun j => (hp.2.2.1 j).1
  have hcell : PrimaryCellComparison p := hp.2.2.2.2.2.2.2.1
  have hC : PrimaryObservationCauchy p := hp.2.2.2.2.2.2.2.2.2.2.2.2
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  intro h
  filter_upwards [hg, hw, hC h, hcell, Measure.ae_ae_of_ae_prod (P590.mark_limits hs hf (hg.mono fun ω h => h.node))]
    with ω g hcons hcau hmesh hmark
  filter_upwards [hcau, hmark, P1456.avoids_ae p ω] with m hm hm' hav hadm i hi
  have hl : P1311.Legal p ω m h := hadm.mono fun j hj => hj.2.1
  have c1 : SpatialSetLimit (fun j => retainedCell p j ω h m i) (spatialUpperLimit (fun j => retainedCell p j ω h m i)) :=
    P538.spatialSetLimit_of_cauchy (hm hl i hi)
  have c2 : SpatialSetLimit (fun j => retainedStar p j ω h m i) (spatialUpperLimit (fun j => retainedCell p j ω h m i)) := by
    refine P538.spatialSetLimit_of_enlargement c1 (fun j => P538.retainedCell_subset_star p j ω h m i) fun ε hε => ?_
    filter_upwards [P538.star_near_cell hmesh.2 hε] with j hj
    exact hj h m i
  refine ⟨c1, c2, ?_, ?_⟩
  · obtain ⟨r, hr⟩ : ∃ r, (mosaicRequests h)[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
    obtain ⟨w, hw⟩ := P1456.piece_limit g hcons hav hl hr
    have e : ∀ j, retainedArea p j ω h m i = ENNReal.ofReal (P1456.ar (p.scale j)
        (P1456.fc (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).cell)) := fun j => by
      rcases P1311.piece_at h i with h0 | ⟨r', hr', h0⟩
      · have := h0 (p.finite j ω) (p.scale j) m
        simp [finiteMosaicPieces, List.getElem?_zipIdx, hr] at this
      · cases hr.symm.trans hr'
        simp only [retainedArea, mosaicPieceAt, h0, Option.map_some, Option.getD_some]
        rfl
    have h4 := (ENNReal.continuous_ofReal.tendsto w).comp hw
    have h5 : Tendsto (fun j => retainedArea p j ω h m i) atTop (𝓝 (ENNReal.ofReal w)) := by
      simp_rw [e]; exact h4
    rw [h5.liminf_eq]
    exact h5
  · obtain ⟨w, hw⟩ := P1457.perimeter_limit g hm' hl hi
    rwa [hw.liminf_eq]

end CriticalFK.P534
#print axioms CriticalFK.P534.unit_mosaics

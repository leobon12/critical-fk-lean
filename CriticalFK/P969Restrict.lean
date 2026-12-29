import CriticalFK.P542Restrict
import CriticalFK.I01StatementsCoupling

/-! P969: a raw extraction along a subsequence. Every clause is formal except the convergence of the primitive
observations: its premise "valid from some size on" becomes weaker along a subsequence, so one needs that validity
is eventually constant (`ValidSettles`). The mosaic limits come back from `I01.MosaicLimitsExist`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P969
open I01

/-- Validity of all pieces of a request is eventually constant. This is the body of `P548.Gap1` at primary extractions. -/
def ValidSettles {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
    (∃ᶠ j in atTop, P542.PiecesValid p ω h m j) → ∀ᶠ j in atTop, P542.PiecesValid p ω h m j

variable {Ω : Type} [MeasurableSpace Ω]

theorem cauchy_restrict {p : PrimaryData Ω} (hs : ValidSettles p) (h : PrimaryObservationCauchy p) {r : ℕ → ℕ}
    (hr : StrictMono r) : PrimaryObservationCauchy (P542.restrictPrimary p r) := by
  intro q
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h q, hs q] with ω h1 h2
  filter_upwards [h1, h2] with m h1 h2 hv i hi ε hε
  obtain ⟨N, hN⟩ := h1 (h2 (P542.frequently_subseq (P := P542.PiecesValid p ω q m) hr hv)) i hi ε hε
  exact ⟨N, fun j hj k hk => hN (r j) (hj.trans (hr.id_le j)) (r k) (hk.trans (hr.id_le k))⟩

theorem primary_restrict {p : PrimaryData Ω} (hs : ValidSettles p) (h : IsPrimaryExtraction p) {r : ℕ → ℕ}
    (hr : StrictMono r) : IsPrimaryExtraction (P542.restrictPrimary p r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1.comp hr.tendsto_atTop, fun j => h2 (r j), h3, h4, h5, P542.joint_restrict h6 hr,
    P542.cells_restrict h7 hr, P542.labels_restrict h8 hr, P542.explorationMesh_restrict h9 hr, h10,
    P542.requests_restrict h11 hr, cauchy_restrict hs h12 hr⟩

theorem raw_restrict (hm : MosaicLimitsExist) {x : RawSurfaceData Ω} (hs : ValidSettles x.primary)
    (hx : IsRawChartExtraction x) {r : ℕ → ℕ} (hr : StrictMono r) : IsRawChartExtraction (x.restrict r) := by
  have hn := P542.neutral_restrict (κ := .free) hx r
  have hX := hx.2.2.2
  obtain ⟨⟨⟨hp, -⟩, h5, h6, h7, h8, h9⟩, h10, -⟩ := hx
  have hp' : IsPrimaryExtraction (x.restrict r).primary := primary_restrict hs hp hr
  refine ⟨⟨⟨hp', hm Ω _ hp'⟩, h5, h6, h7, h8, ?_⟩, fun j => h10 (r j), hn, hX⟩
  filter_upwards [h9] with ω hω using P542.spatial_restrict hω hr

end CriticalFK.P969

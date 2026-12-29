import CriticalFK.P548Main
import CriticalFK.P524Plan
import CriticalFK.P705Sides
import CriticalFK.P589Profiles
import CriticalFK.I01TopMetric

/-! P548: U9.6e for the actual maps (one factor for the area-one maps) and P9.9, from named statements and three gaps.
The subsequence in the statement is the whole sequence: the readings of a common extraction converge along it, and
rigidity is a property of the limiting profiles and the limiting field only (`rigid_of_reads`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

/-- "All pieces of request h are valid" is eventually constant (p.113), for random and for exact sizes. The event is a
finite conjunction. Existence of a caller, a designated jump or a stop: the number of steps with size above a rational
cutoff converges, because the node paths converge up to and beyond the lifetime (`PrimaryLabels`, topology J1), inner and
outer lengths agree (`RingBalance`), and no limit jump has the size cutoff or cutoff times the central perimeter
(S08.P5_11). A chronological child is a ranked child of the primary tree (`PrimaryRequests`, distinct limit sizes). Order
of two steps: compare the limit times; jump times are distinct, positive and differ from all neutral marks and from the
lifetime, equal selectors give equal steps. Floors of ring positions: lengths tend to infinity, marks are distinct or the
same. Freshness: the types of the target labels converge. For exact sizes the limit law is absolutely continuous.
Tools: P551Stability, P551Finite; shares lemmas with P551.Gap3 (`MarkKeysStable`, P964). -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
      (∃ᶠ j in atTop, P542.PiecesValid p ω h m j) → ∀ᶠ j in atTop, P542.PiecesValid p ω h m j

/-- If all pieces are valid from some stage on, "the mosaic is admissible" is eventually constant (pp.113--116). Shape of
the marks, `Ordered`, `NoTerminalReuse` and `Nodup` do not depend on the stage. `Interior`, the disjointness and the
covering of the sphere, and "one name for one caller" depend only on the genealogy of the finitely many callers named by
the request, on the order of their designated steps and stops, on coincidence of jumps, and on the cyclic order of the
ring positions; these are eventually constant as in Gap1 (no ties in the limit, S08.P5_11), and a sweep of positive
length in the limit has children with darts. The combinatorial half is `FiniteFanRealization`. This is the half
"admissible or not" of P551.Gap4 (`BoundaryTypesStable`, P965), without its boundary signatures, but also for
exact sizes. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p →
    ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw, (∀ᶠ j in atTop, P542.PiecesValid p ω h m j) →
      (∃ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m) →
        ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m

/-- The upper comparison factor of ordinary extractions with bounded backward quantile ratios is finite. Idea: S17.L9_2_upper
with all sufficiently late labels and the bounded ratio constant; winding-law bounds by OrdinaryCostMarginals and buffered
records; `QuantileLevelChange` for the small probability level of the cover; P9_7_optima to read C. -/
def Gap3 : Prop := P524.Gap3

theorem settled_of (h1 : Gap1) (h2 : Gap2) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) (hm : HasMosaicLimits p) : P542.Settled p := by
  intro h
  filter_upwards [h1 Ω p hp hm h, h2 Ω p hp hm h] with ω a b
  filter_upwards [a, b] with m a b
  exact ⟨a, fun hf => b (a (hf.mono fun j hj => hj.2.1)) hf⟩

theorem surfacesSettle_of (h1 : Gap1) (h2 : Gap2) : SurfacesSettle := by
  intro κ Ω _ x hx
  cases κ with
  | free => exact settled_of h1 h2 (Or.inl hx.1.1.1) hx.1.1.2
  | unit n => exact settled_of h1 h2 (Or.inr ⟨n, hx.1⟩) hx.2.1

/-- U9.6e: one deterministic factor for the area-one maps, in all charts away from the marks. -/
theorem U9_6e_actual_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (h59 : S08.P5_9) (h61 : S10.P6_1) (hX : WholeWallExhaustion) (h29 : S01.P2_9) (hex : OrdinaryExtractionExists)
    (hcomp : OrdinarySurfaceCompanion) (hfam : SurfaceFamilyExists) (h26 : L7_26_actual) (h27 : L7_27_actual)
    (h87 : P8_7_actual) (h85 : P8_5_surface) (hP : P8_5) (hm : SpatialProfilesMeasurable) (h98 : L9_8) (h97 : P9_7)
    (hb : U9_6b) (hc : U9_6c) (h13 : E9_13_actual) : U9_6e_actual := by
  intro ξ D hD
  obtain ⟨lo, hi, hlo, hle, hord⟩ := rigid_ordinary hex h98 h97 hb hc h13 hD (h3 fixedLevels fixedLevels_positive ξ D hD)
  refine ⟨lo, hi * expo ξ (Real.log 2), hlo, hle.trans (le_mul_of_one_le_right bot_le ?_), fun Ω _ x hx => ?_⟩
  · exact Real.one_le_exp (mul_nonneg (le_of_lt ξ.2) (Real.log_nonneg one_le_two))
  obtain ⟨c, hc1, hc2, hr⟩ := rigid_of_ordinary (surfacesSettle_of h1 h2) hC hU (P705.BothColours_of hC h59 h61 hX)
    h29 hcomp hfam h26 h27 h87 h85 hP hm hD hlo hord hx
  exact ⟨id, c, strictMono_id, hc1, hc2, hx, hr⟩

/-- P9.9 from E9.13 and U9.6e. -/
theorem P9_9_of (hgrowth : E9_13_actual) (hrigid : U9_6e_actual) : P9_9 := ⟨hgrowth, hrigid⟩

theorem P9_9_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b)
    (h59 : S08.P5_9) (h61 : S10.P6_1) (hX : WholeWallExhaustion) (h29 : S01.P2_9) (hex : OrdinaryExtractionExists)
    (hcomp : OrdinarySurfaceCompanion) (hfam : SurfaceFamilyExists) (h26 : L7_26_actual) (h27 : L7_27_actual)
    (h87 : P8_7_actual) (h85 : P8_5_surface) (hP : P8_5) (hm : SpatialProfilesMeasurable) (h98 : L9_8) (h97 : P9_7)
    (hb : U9_6b) (hc : U9_6c) (h13 : E9_13_actual) : P9_9 :=
  P9_9_of h13 (U9_6e_actual_plan h1 h2 h3 hC hU h59 h61 hX h29 hex hcomp hfam h26 h27 h87 h85 hP hm h98 h97 hb hc h13)

end CriticalFK.P548

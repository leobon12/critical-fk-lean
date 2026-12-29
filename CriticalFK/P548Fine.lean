import CriticalFK.P570Area
import CriticalFK.P526Mesh
import CriticalFK.P548Rigid

/-! P548: drawn edges become short on the sphere, for the ordinary maps and for the maps of area one. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

theorem fineWalks_of_fine {s : Stages} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, P570.Fine (s j).2 ε) : FineWalks s := by
  intro ε hε
  filter_upwards [h ε hε] with j hj w hw a ha t ht t' ht'
  have hL : (0 : ℝ) < w.steps.length := by exact_mod_cast (Nat.zero_le a).trans_lt ha
  have h1 : ((a : ℝ) + 1) / w.steps.length ≤ 1 := (div_le_one hL).2 (by exact_mod_cast ha)
  exact (P570.near hw hε hj (c := a) (ht.2.trans h1) (ht'.2.trans h1) ((div_le_iff₀ hL).1 ht.1)
    ((le_div_iff₀ hL).1 ht.2) ((div_le_iff₀ hL).1 ht'.1) ((le_div_iff₀ hL).1 ht'.2)).le

/-- The maps of an ordinary extraction at offset 0. -/
def ordinaryStages {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ω : Ω) : Stages :=
  fun j => ⟨(x.finite 0 j ω).1,(x.finite 0 j ω).2.1⟩

/-- The maps of area one. -/
def spatialStages {Ω : Type} [MeasurableSpace Ω] (x : SpatialData Ω) (ω : Ω) : Stages :=
  fun j => ⟨x.index j,x.finite j ω⟩

theorem ordinary_fine {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) :
    ∀ᵐ ω ∂x.law, FineWalks (ordinaryStages x ω) := by
  filter_upwards [hx.2.2.2.2.2.2.2.2.1] with ω hω
  exact fineWalks_of_fine fun ε hε => P570.fine_eventually (hω 0).2.2 hε

theorem spatial_fine (hP : P8_5) {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} (hx : IsCommonExtraction x) :
    ∀ᵐ ω ∂x.law, FineWalks (spatialStages x ω) := by
  filter_upwards [P526.flagFine_ae hP x hx] with ω hω
  refine fineWalks_of_fine fun ε hε => ?_
  filter_upwards [hω (ε / 2) (half_pos hε)] with j hj d s t
  have key (r : ℝ) : dist (edgePoint (x.finite j ω) d r) (edgePoint (x.finite j ω) d (1/2)) < ε / 2 := by
    have hE (r : ℝ) : edgePoint (x.finite j ω) d r = P526.place (P526.samp x ω j) (P502.liftEdge (x.finite j ω).1.1 d r) := by
      refine Eq.trans ?_ (P508.placement_apply _ _ _).symm
      simp only [edgePoint, P502.liftEdge]; rfl
    obtain ⟨g, p, q, e1, e2⟩ := P570.edge_flag (x.finite j ω).1.1 d r
    rw [hE, hE, e1, e2]
    exact hj g p q
  calc _ ≤ _ := dist_triangle_right _ _ (edgePoint (x.finite j ω) d (1/2))
    _ < ε / 2 + ε / 2 := add_lt_add (key s) (key t)
    _ = ε := add_halves ε

end CriticalFK.P548

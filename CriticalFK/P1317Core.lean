import CriticalFK.P1246Plan
import CriticalFK.P1317Average

/-! P1317: the deterministic and countable assembly of the union comparison. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1317
open S10 P801 P1018 P1065 P1246

/-- A child's open side is contained in the union of the child cells, even before
imposing any validity hypothesis on the wall system. -/
theorem child_le {S : WallSystem} {W X : S10.Wall} {s u : Side} {n : ℕ}
    (hX : ChildAt S W s n X u) : sideWindow X u ≤ childWindow S W s :=
  interior_mono fun _ hz => ⟨n, X, u, hX, hz⟩

/-- Restrict the union's harmonic mean to every child intersection simultaneously.
The quantifiers over walls do not require a measurable wall selection. -/
theorem child_harmonic {d : Overlap} {P : Measure d.Ω} {ℛ 𝒰 : MeasurableSpace d.Ω}
    {g' : d.Ω → PlaneField} {v' : d.Ω → ℂ → ℝ}
    (hb : IsBase d P) (hu : IsUnion d P ℛ 𝒰 g' v') :
    ∀ᵐ ω ∂P, ω ∈ d.G → ∀ n X u, ChildAt (d.system ω) (d.wall ω) d.side n X u →
      X.Valid ∧ Harmonic (points (sideWindow X u ⊓ d.V ω)) (v' ω) := by
  filter_upwards [hb.valid, hb.layer, hu.mean] with ω hvalid hlayer hmean hG n X u hX
  refine ⟨(hvalid.1.1 X ⟨n, hX.1⟩).1, ?_⟩
  have hsub : sideWindow X u ≤ d.childOpen ω := hlayer.1 ▸ child_le hX
  exact fun z hz => (hmean hG).1 z ⟨hsub hz.1, hz.2⟩

/-- A child and a rational base point in its intersection with the other side. -/
def At (d : Overlap) (ω : d.Ω) (n : ℕ) (X : S10.Wall) (u : Side) (i : ℕ) : Prop :=
  ChildAt (d.system ω) (d.wall ω) d.side n X u ∧
    rationalPoint i ∈ points (sideWindow X u ⊓ d.V ω)

/-- Domination of the child-side error by a single envelope. It is the component at
`rationalPoint i`, rather than the slot `n`, that determines this envelope. -/
def ChildControl (d : Overlap) (P : Measure d.Ω) (v' : d.Ω → ℂ → ℝ)
    (i k m : ℕ) (F : ℕ → ℕ → d.Ω → ℝ≥0∞) : Prop :=
  ∀ᵐ ω ∂P, ω ∈ d.G → ∀ n X u, At d ω n X u i →
    P1209.sid (rationalPoint k) X u ≤ P1209.dsk m → ∀ a j,
      P1209.Err k m X (d.other ω) u d.oside (d.heights ω n) (v' ω) (rationalPoint i)
        (P25.dn a) (P25.rn j) ≤ F a j ω

/-- The other-side error consists of the Gaussian difference of the two recorded
means, plus a boundary remainder whose normalized average tends to zero. -/
def OtherControl (d : Overlap) (P : Measure d.Ω) (v' : d.Ω → ℂ → ℝ)
    (i k m : ℕ) (F : ℕ → ℕ → d.Ω → ℝ≥0∞) : Prop :=
  ∀ᵐ ω ∂P, ω ∈ d.G → closure ((d.other ω).side d.oside.opp) ⊆ (d.wall ω).side d.side →
    ∀ n X u, At d ω n X u i →
      P1209.sid (rationalPoint k) (d.other ω) d.oside ≤ P1209.dsk m →
      ∀ a, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        P1209.Err k m (d.other ω) X d.oside u ((d.wall ω).datum d.side + d.gap ω)
          (v' ω) (rationalPoint i) (P25.dn a) (P25.rn j) ≤
            2 * F a j ω + ENNReal.ofReal ε * weight j

/-- The averaged smallness clause, from the two families of envelopes. Countable
intersection is taken only over base points and charts, never over walls or functions. -/
theorem ae_small {d : Overlap} {P : Measure d.Ω} {v' : d.Ω → ℂ → ℝ}
    (h1 : ∀ i k m, ∃ F : ℕ → ℕ → d.Ω → ℝ≥0∞,
      @Envelope d.Ω d.mΩ P F ∧ ChildControl d P v' i k m F)
    (h2 : ∀ i k m, ∃ F : ℕ → ℕ → d.Ω → ℝ≥0∞,
      @Envelope d.Ω d.mΩ P F ∧ OtherControl d P v' i k m F) :
    ∀ᵐ ω ∂P, ω ∈ d.G → closure ((d.other ω).side d.oside.opp) ⊆ (d.wall ω).side d.side →
      ∀ n X u i, At d ω n X u i → ∀ k m k' m',
        P1209.sid (rationalPoint k) X u ≤ P1209.dsk m →
        P1209.sid (rationalPoint k') (d.other ω) d.oside ≤ P1209.dsk m' →
        ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t < ε ∧ ∃ᶠ j in atTop,
          P1209.Err k m X (d.other ω) u d.oside (d.heights ω n) (v' ω) (rationalPoint i)
            t (P25.rn j) +
          P1209.Err k' m' (d.other ω) X d.oside u ((d.wall ω).datum d.side + d.gap ω)
            (v' ω) (rationalPoint i) t (P25.rn j) ≤ ENNReal.ofReal ε * weight j := by
  choose F hF hC using h1
  choose F' hF' hC' using h2
  have hsmall := ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_all_iff.2 fun m =>
    ae_all_iff.2 fun k' => ae_all_iff.2 fun m' =>
      ((hF i k m).add (hF' i k' m').twice).ae_small
  have hchild := ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_all_iff.2 fun m => hC i k m
  have hother := ae_all_iff.2 fun i => ae_all_iff.2 fun k => ae_all_iff.2 fun m => hC' i k m
  filter_upwards [hsmall, hchild, hother] with ω hs hc ho hG hK n X u i hi k m k' m' hk hk'
  exact small_of_envelopes (hs i k m k' m') (hc i k m hG n X u hi hk)
    (ho i k' m' hG hK n X u hi hk')

end CriticalFK.P1317

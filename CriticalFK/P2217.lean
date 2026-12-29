import CriticalFK.P2217Eat
import CriticalFK.P1644Law
import CriticalFK.P590

/-! P2217: **`P2178.Gap1`**, slots go into children. Almost every sample is `P1860.Fit` and all its limit paths are typical (`P1644.NodeTyp`); then `eat_of` and `turn_of` apply. The direction of counting is `rule`:
with the depth on the left side (0), against it on the right side (1). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2217
open I01 P1153 P1644 P2178
open P2036 (nd)

/-- The limit paths of almost every sample are typical. -/
theorem fine_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} (hy : IsSurface κ y) :
    ∀ᵐ ω ∂y.primary.law, ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A) := by
  obtain ⟨hp, hm⟩ := P590.extraction_of hy
  have hQ : P1644.FanAe NodeTyp := P1798.fan_typ'
  rcases hp with h | ⟨n, h⟩
  exacts [P1644.raw_has hQ (fun μ _ => nodeTyp_null μ) h1 h3 ⟨h, hm⟩, P1644.exact_has hQ (fun μ _ => nodeTyp_null μ) h1 h3 h]

/-- The clauses at one good sample. -/
theorem steps_of {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} (S : P1860.Fit y ω) (hF : ∀ A, NodeTyp (P1160.val (y.primary.limit ω) A)) : Steps rule y ω := by
  have F := P2066.facts_of S
  have hF' : ∀ a, Fine (side (path (nd (surfaceInput y ω) a)), life (nd (surfaceInput y ω) a)) := fun a => by
    have h := (hF a).1
    have hv : (y.primary.limit ω).tree a = _ := F.tree.node a
    unfold P1160.val at h; rw [hv] at h; exact h
  refine ⟨fun a s f p hp hf k c i T e q k' c' hE hq hO n hn => eat_of S hF' hp hf hE hq hO hn, fun a p x k c hp h0 h1 hO n hn => ?_⟩
  cases Option.some.inj ((F.node_at a).symm.trans hp)
  exact turn_of S (F.tree.node a) (hF' a) h0 h1 hO hn

/-- **`P2178.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2178.Gap1 := by
  refine ⟨rule, fun Ω _ _ y hy => ?_⟩
  filter_upwards [P2078.fit h1 h3 hy, fine_ae h1 h3 hy] with ω a1 a2 using steps_of a1 a2

end CriticalFK.P2217
#check (CriticalFK.P2217.Gap1_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2178.Gap1)
#print axioms CriticalFK.P2217.Gap1_of

import CriticalFK.P2186Path
import CriticalFK.P2186Law
import CriticalFK.P2114Plan
import CriticalFK.P1644Law
import CriticalFK.P590

/-! P2186: `P2114.Gap3`, the sides of the callers. Almost every sample misses all positive rational levels (`caller_miss`), has positive sides (`P1644.NodeTyp`) and the facts on births (`P2066.Facts`); the rest is deterministic (`sides_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2186
open I01 P1645 P1644
open P2036 (nd)

/-- **`P2114.Gap3`.** -/
theorem Gap3_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2114.Gap3 := by
  intro κ Ω _ x hx _
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have hprob : IsProbabilityMeasure x.primary.law := by
    rcases hp with h | ⟨n, h⟩
    exacts [(P964.ext_raw hT hF ⟨h, hm⟩).prob, (P964.ext_exact hT hF h).prob]
  have hC : ChainLaw := P1679.Gap6_of hT hF P1678.Gap5_of
  have h1 : ∀ᵐ ω ∂x.primary.law, ∀ (b : S12.Address) (q : ℚ), ¬ Hit q (P1153.path (P661.nodePart ((x.primary.limit ω).tree b))) :=
    ae_all_iff.2 fun b => ae_all_iff.2 fun q => caller_miss hC hp hm b q
  have hQ : FanAe NodeTyp := fun _ _ _ _ _ _ h => fan_typ h
  have h2 : ∀ᵐ ω ∂x.primary.law, ∀ A, NodeTyp (P1160.val (x.primary.limit ω) A) := by
    rcases hp with h | ⟨n, h⟩
    exacts [raw_has hQ (fun μ _ => nodeTyp_null μ) hT hF ⟨h, hm⟩, exact_has hQ (fun μ _ => nodeTyp_null μ) hT hF h]
  filter_upwards [P1860.fit_ae hT hF hx, h1, h2] with ω a1 a2 a3
  have pos : ∀ b s (t : ℝ≥0), (t : ℝ≥0∞) < P598.lifeOf (nd (surfaceInput x ω) b) → 0 < sideVal (P1153.path (nd (surfaceInput x ω) b)) s t := fun b s t ht => by
    by_contra hn
    refine (a3 b).1 0 t 0 ht ⟨ix s, 1 - ix s, by cases s <;> decide, .inr (.inl (.inl ?_))⟩
    exact not_lt.1 hn
  exact sides_of (P2066.facts_of a1.1) ⟨pos, fun b s t ht h0 q _ hv => a2 b q ⟨t, ⟨h0, add_pos (pos b .left t ht) (pos b .right t ht)⟩, ix s, hv⟩⟩

end CriticalFK.P2186
#print axioms CriticalFK.P2186.Gap3_of

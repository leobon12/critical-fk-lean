import CriticalFK.P930Plan
import CriticalFK.P474Prefixes

/-! The fork identification reduces to rebasing a raw cut and identifying a
component whose closure contains the untouched second target. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P972
open S05 S07 P474

/-- Raw cuts use the disk payload only in their quantum data. Their index,
capacity time and chart depend only on the marks and geometry. -/
def Rebase : Prop := ∀ (d : MarkedD) (g : Geometry) (n : ℕ)
    (ch : PinchDisk S05.D),
  rawCut 2 (geometricMarks d.1.2 d.2) g n = some ch →
  ∃ f, rawCut 2 d g n = some f ∧ f.time = ch.time ∧ f.chart = ch.chart

/-- A circle value at the second target identifies the raw child whenever the
two complements agree. Tameness keeps a small target cap off the common past. -/
def BoundaryTarget : Prop := ∀ (d e : MarkedD) (g h : Geometry),
  P112.Marks d → P112.Marks e → P100.Fair g → P103.Tame h →
  ∀ n (f : PinchDisk S05.D) t, rawCut 2 d g n = some f →
    complementAt d g f.time = complementAt e h t →
    (∃ q : ℂ, ‖q‖ = 1 ∧ f.chart q = e.2) →
    f.chart '' IGBlueprint.D = targetComponent e h t

theorem Gap1_of_outline (hR : Rebase) (hT : BoundaryTarget) : P930.Gap1 := by
  intro c d y J hd he hg hh hfork
  obtain ⟨n, ch, hraw, -, -, t, hsame, hcont⟩ := hfork
  obtain ⟨f, hf, htime, hchart⟩ := hR d _ n ch hraw
  have hcomp : complementAt d (S44.geo c d.1.2 d.2 J) f.time =
      complementAt (d.1, y) (S44.geo c d.1.2 y J) t := by
    obtain ⟨φ, hc, hm, h0, ht, htrace⟩ := hsame
    rw [htime, ← ht]
    exact (complement_prefix (d := d) (e := (d.1, y)) hc hm h0
      (fun r hr => (htrace r hr).1) le_rfl).symm
  refine ⟨n, f, t, hf, hcomp, hT d (d.1, y) _ _ hd he hg hh.1 n f t hf hcomp ?_⟩
  refine ⟨primePreimage ch.chart y, hcont.1.2.1, ?_⟩
  rw [hchart]
  exact hcont.2.1

end CriticalFK.P972

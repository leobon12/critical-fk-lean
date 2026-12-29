import CriticalFK.P1469Compact
import CriticalFK.P1694Read
import CriticalFK.P1819Unique

/-! P1469: the entries of the cuts converge along a good sequence, and the limit depends on tree and marks only. Two subsequences, of one or
of two good sequences with the same tree and marks, are runs with the same limit axes (`P1819.limit_unique`), so their limit cuts agree
(`P1694.readUnique_proper`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1469
open S08 I01 P1153 P1159 P1819

/-- A good sequence: `P1819.Track` with what a run needs. -/
structure Strong (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (m : MosaicMarks) : Prop where
  track : Track c P x t m
  fine : P560.Fine t
  proper : P1694.Proper t
  weight : ∀ j, palmWeight (P j) (x j) ≠ 0
  long : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, P560.LongParts c (finiteChartCut c (x j) (P j) m) δ
  seeds : ∀ a, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, P560.SeedGap (x j) a δ

variable {c : FiniteChartCode} {P P' : ℕ → ℝ} {x x' : ℕ → PalmSample} {t : S12.PrimaryInput} {m : MosaicMarks}

/-- A subsequence with convergent entries gives a run. -/
theorem Strong.run (g : Strong c P x t m) {A : ChartScales} (hA : Tendsto (fun j => finiteScales c (x j) (P j) m) atTop (𝓝 A)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {w : P591.CutEntries c}
    (hw : Tendsto (fun j => (finiteChartCut c (x (φ j)) (P (φ j)) m).2) atTop (𝓝 w)) :
    ∃ P₁ x₁, P560.Run c P₁ x₁ (fun _ => m) t (A, w) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.eventually ((g.track.scale.eventually_gt_atTop 1).and g.track.real))
  have hs : Tendsto (fun j => j + N) atTop atTop := tendsto_add_atTop_nat N
  have hψ : Tendsto (fun j => φ (j + N)) atTop atTop := hφ.comp hs
  refine ⟨fun j => P (φ (j + N)), fun j => x (φ (j + N)), g.fine,
    ⟨g.track.scale.comp hψ, fun a => (g.track.node a).comp hψ, fun a ε hε => hψ.eventually (g.track.ring a ε hε)⟩,
    fun n => (hN _ (Nat.le_add_left _ _)).1, fun n => g.track.place _, fun n => g.weight _, fun n => (hN _ (Nat.le_add_left _ _)).2, ?_, fun a => ?_, ?_⟩
  · obtain ⟨δ, h1, h2⟩ := g.long
    exact ⟨δ, h1, hψ.eventually h2⟩
  · obtain ⟨δ, h1, h2⟩ := g.seeds a
    exact ⟨δ, h1, hψ.eventually h2⟩
  · exact (hA.comp hψ).prodMk_nhds (hw.comp hs)

/-- **Limits of entries along subsequences agree.** -/
theorem Strong.unique (hc : c.Separable) (g : Strong c P x t m) (g' : Strong c P' x' t m) {φ φ' : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hφ' : Tendsto φ' atTop atTop) {w w' : P591.CutEntries c}
    (hw : Tendsto (fun j => (finiteChartCut c (x (φ j)) (P (φ j)) m).2) atTop (𝓝 w))
    (hw' : Tendsto (fun j => (finiteChartCut c (x' (φ' j)) (P' (φ' j)) m).2) atTop (𝓝 w')) : w = w' := by
  obtain ⟨A, hA⟩ := g.track.limit
  obtain ⟨A', hA'⟩ := g'.track.limit
  obtain rfl := limit_unique g.track g'.track hA hA'
  obtain ⟨P₁, x₁, r⟩ := g.run hA hφ hw
  obtain ⟨P₂, x₂, r'⟩ := g'.run hA' hφ' hw'
  exact (Prod.mk.inj (P1694.readUnique_proper hc g.proper r r' rfl)).2

/-- **The entries converge.** -/
theorem Strong.limit (hc : c.Separable) (g : Strong c P x t m) {K : Set (P591.CutEntries c)} (hK : IsCompact K)
    (h : ∀ j, (finiteChartCut c (x j) (P j) m).2 ∈ K) : ∃ w, Tendsto (fun j => (finiteChartCut c (x j) (P j) m).2) atTop (𝓝 w) := by
  have i1 := (P591.entries_nice c).metric
  have i2 := (P591.entries_nice c).second
  obtain ⟨w, -, φ, hφ, hw⟩ := hK.tendsto_subseq h
  refine ⟨w, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  obtain ⟨w', -, ψ, hψ, hw'⟩ := hK.tendsto_subseq fun j => h (ns j)
  refine ⟨ψ, ?_⟩
  obtain rfl := g.unique hc g hφ.tendsto_atTop (hns.comp hψ.tendsto_atTop) hw hw'
  exact hw'

end CriticalFK.P1469
#print axioms CriticalFK.P1469.Strong.limit

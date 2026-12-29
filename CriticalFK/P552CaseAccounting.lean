import CriticalFK.P552Cases
import CriticalFK.P552Accounting

/-! The existing arc-accounting formula follows from the finite compiler
once the normalized coordinate limits have been supplied. -/
noncomputable section
open Filter Topology
namespace CriticalFK.P552

theorem viableCase_accounting_of_row {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (c : I01.FiniteChartCode) (b : Fin c.blocks)
    (z : Ω × I01.MosaicMarks) (s t : I01.BoundaryPort) (rev : Bool) (k : ℕ)
    (ht : liminf (fun j => (I01.branchValue p c z s t rev k j : ℝ) / p.scale j) atTop =
      (I01.compiledRow c (.transport s t rev k)).compile.macroscopic
        (fun i => I01.limitCoordinate p c z i)) :
    (I01.viableCase p c b z s t rev k).ArcAccounting := by
  dsimp only [I01.viableCase, S12.ViableCase.ArcAccounting]
  rw [thresholdRow_eq_transportRow]
  simp only [add_sub_cancel_right]
  exact ⟨ht.symm, ht.symm⟩

theorem viableCase_accounting_of_limits {Ω : Type} [MeasurableSpace Ω]
    (p : I01.PrimaryData Ω) (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) (z : Ω × I01.MosaicMarks)
    (s t : I01.BoundaryPort) (rev : Bool) (k : ℕ)
    (hq : I01.SlotRowQuery.transport s t rev k ∈ c.rows[b])
    (hr : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2)
    (hP : Tendsto p.scale atTop atTop)
    (hY : ∀ i : Fin c.key.schema.first.length,
      Tendsto (fun j => ((I01.chartCoordinates c.key (p.finite j z.1)
        (p.scale j) z.2).Y i : ℝ) / p.scale j) atTop
          (𝓝 (I01.limitCoordinate p c z i)))
    (he : ∀ i : Fin c.key.schema.chunks,
      Tendsto (fun j => ((I01.chartCoordinates c.key (p.finite j z.1)
        (p.scale j) z.2).e i : ℝ) / p.scale j) atTop (𝓝 0)) :
    (I01.viableCase p c b z s t rev k).ArcAccounting := by
  have hex : ∃ a, I01.RowCompiles c (.transport s t rev k) a := by
    obtain ⟨i, hi, hq⟩ := List.mem_iff_getElem.mp hq
    have h := hc.2 b ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hq
    simpa only [Fin.getElem_fin, hq] using h
  have ht := compiledRow_liminf p c z (.transport s t rev k) hex hr hP hY he
  apply viableCase_accounting_of_row p c b z s t rev k
  simpa only [I01.slotRowValue, I01.branchValue] using ht

#print axioms viableCase_accounting_of_limits

end CriticalFK.P552

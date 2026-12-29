import CriticalFK.P2070Lifts
import CriticalFK.P1824Step
import CriticalFK.P1160Small

/-! P2070: a chart which holds along a typical sequence has a request in the blue root (`blue_occurs`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2070
open I01 P866

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

theorem blue_occurs {c : FiniteChartCode} (T : P1514.Typ p ω m c.key.requests) (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) : P865.Occurs (reqs c) [] := by
  have h1 := P1160.area_tendsto T.base T.good []
  have h0 : (0 : ℝ≥0∞) < P1160.area (p.limit ω) [] := (T.good []).area_pos
  obtain ⟨j, h2, h3⟩ := ((h1.eventually_const_lt h0).and hc).exists
  have h4 : 0 < P594.diskSize [] (p.finite j ω) := Nat.pos_of_ne_zero fun h => by rw [h] at h2; simp at h2
  unfold P594.diskSize at h4
  cases hd : finiteCaller (p.finite j ω) [] with
  | none => rw [hd] at h4; simp at h4
  | some d =>
    rw [hd] at h4
    obtain ⟨y, hy⟩ := P1159.flag_of (P872.exact_caller _ _ hd).good h4
    exact P1824.root_occurs (P865.adm_of h3.1) (.inl rfl) (P874.root_names.1.trans hd) hy

end CriticalFK.P2070

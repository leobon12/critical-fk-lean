import CriticalFK.F01RectangleGluing
import CriticalFK.F01RectangleNeighborhood

/-! Analytic coordinates on neighborhoods of compact sets, and stability under
joining adjacent rectangles. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

def HasChartNeighborhood (K : Set X) : Prop :=
  ∃ c : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart c ∧ K ⊆ c.source

theorem HasChartNeighborhood.mono {K L : Set X} (h : A.HasChartNeighborhood K) (hLK : L ⊆ K) :
    A.HasChartNeighborhood L := by
  obtain ⟨c, hc, hK⟩ := h
  exact ⟨c, hc, hLK.trans hK⟩

theorem join_rectangle_neighborhoods (T : X ≃ₜ Sph) {a b c d m : ℝ}
    (ham : a < m) (hmb : m < b) (hcd : c < d)
    (hleft : A.HasChartNeighborhood (diskParameter T '' closedRect a m c d))
    (hright : A.HasChartNeighborhood (diskParameter T '' closedRect m b c d)) :
    A.HasChartNeighborhood (diskParameter T '' closedRect a b c d) := by
  obtain ⟨L, hL, hLs⟩ := hleft
  obtain ⟨R, hR, hRs⟩ := hright
  obtain ⟨εL, hεL, hleft⟩ := closedRect_enlarge_subset ham.le hcd.le
    (L.open_source.preimage (diskParameter_continuous T))
    (fun z hz => hLs (mem_image_of_mem (diskParameter T) hz))
  obtain ⟨εR, hεR, hright⟩ := closedRect_enlarge_subset hmb.le hcd.le
    (R.open_source.preimage (diskParameter_continuous T))
    (fun z hz => hRs (mem_image_of_mem (diskParameter T) hz))
  let δ := min εL εR / 2
  have hδ : 0 < δ := half_pos (lt_min hεL hεR)
  have hδL : δ ≤ εL := (half_le_self (le_of_lt (lt_min hεL hεR))).trans (min_le_left _ _)
  have hδR : δ ≤ εR := (half_le_self (le_of_lt (lt_min hεL hεR))).trans (min_le_right _ _)
  have hsubL : diskParameter T '' closedRect (a - δ) (m + δ) (c - δ) (d + δ) ⊆ L.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hleft (closedRect_mono (by linarith) (by linarith) (by linarith) (by linarith) hz)
  have hsubR : diskParameter T '' closedRect (m - δ) (b + δ) (c - δ) (d + δ) ⊆ R.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hright (closedRect_mono (by linarith) (by linarith) (by linarith) (by linarith) hz)
  obtain ⟨e, he, hes⟩ := A.glue_rectangles T
    (a := a - δ) (b := b + δ) (c := c - δ) (d := d + δ) (s := m - δ) (t := m + δ)
    (by linarith) (by linarith) (by linarith) (by linarith) L R hL hR hsubL hsubR
  refine ⟨e, he, ?_⟩
  rw [hes]
  apply image_mono
  intro z hz
  rcases hz with ⟨h1, h2, h3, h4⟩
  change a - δ < z.re ∧ z.re < b + δ ∧ c - δ < z.im ∧ z.im < d + δ
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end CriticalFK.F01.ComplexAtlas

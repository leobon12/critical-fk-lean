import CriticalFK.P192Jordan
import CriticalFK.P190Countable
import Mathlib.MeasureTheory.Measure.Regular

noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal Classical
namespace CriticalFK.P192
open ST3 S09

/-- Compact inner approximation and the tube lemma make the mass bound
uniform over every sufficiently nearby parameter. -/
theorem open_mass_lower {Y : Type*} [MetricSpace Y]
    {μ : ℕ → Measure ST3.Sphere} {ν : Measure ST3.Sphere} (hw : FiniteWeakly μ ν)
    (D : Y → Set ST3.Sphere) (hD : IsOpen {p : Y × ST3.Sphere | p.2 ∈ D p.1})
    (y : Y) {d : ℝ≥0∞} (hd : d < ν (D y)) :
    ∃ ε > 0, ∀ᶠ n in atTop, ∀ z : Y, dist z y < ε → d < μ n (D z) := by
  have := hw.2.1
  have ho : IsOpen (D y) := hD.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨K, hKD, hK, hdK⟩ := ho.exists_lt_isCompact hd
  obtain ⟨U, V, hU, hV, hyU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hD (by
      rintro ⟨z, x⟩ ⟨hz, hx⟩
      obtain rfl := mem_singleton_iff.1 hz
      exact hKD hx)
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (hyU (mem_singleton y)))
  have hdV := hdK.trans_le (measure_mono hKV)
  have he := eventually_lt_of_lt_liminf (hdV.trans_le (P190.open_le_liminf hw hV))
  refine ⟨ε, hε, he.mono fun n hn z hz => hn.trans_le (measure_mono ?_)⟩
  exact fun x hx => @hUV (z, x) ⟨hεU (mem_ball.2 hz), hx⟩

end CriticalFK.P192

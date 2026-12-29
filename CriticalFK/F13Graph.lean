import CriticalFK.F13Definitions

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

theorem graph_uniform {S : Type*} [MetricSpace S] [CompactSpace S]
    {V : ℕ → Type*} (i : ∀ n, V n → S) (d : ∀ n, V n → V n → ℝ)
    (D : S × S → ℝ) (hD : Continuous D)
    (hgraph : Tendsto (fun n => hausdorffEDist (distanceGraph (i n) (d n))
      (distanceGraph id (fun x y => D (x, y)))) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ u v : V n, |d n u v - D (i n u, i n v)| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hD)
    (ε / 2) (by positivity)
  have ht := hgraph.eventually_lt_const
    (ENNReal.ofReal_pos.mpr (show 0 < min δ (ε / 2) by positivity))
  filter_upwards [ht] with n hn
  intro u v
  obtain ⟨q, ⟨⟨x, y⟩, rfl⟩, hq⟩ := exists_edist_lt_of_hausdorffEDist_lt
    (show ((i n u, i n v), d n u v) ∈ distanceGraph (i n) (d n) from
      ⟨(u, v), rfl⟩) hn
  have hq' : dist ((i n u, i n v), d n u v) ((x, y), D (x, y)) < min δ (ε / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (by simpa [edist_dist] using hq)
  have hxy : dist (i n u, i n v) (x, y) < δ :=
    (le_max_left _ _).trans_lt ((lt_min_iff.mp hq').1)
  have hd : |d n u v - D (x, y)| < ε / 2 := by
    exact (le_max_right _ _).trans_lt ((lt_min_iff.mp hq').2)
  have hD' : |D (x, y) - D (i n u, i n v)| < ε / 2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hmod hxy
  calc
    |d n u v - D (i n u, i n v)| ≤
        |d n u v - D (x, y)| + |D (x, y) - D (i n u, i n v)| := abs_sub_le _ _ _
    _ < ε := by linarith

theorem graph_dense {S : Type*} [MetricSpace S]
    {V : ℕ → Type*} (i : ∀ n, V n → S) (d : ∀ n, V n → V n → ℝ)
    (D : S × S → ℝ)
    (hgraph : Tendsto (fun n => hausdorffEDist (distanceGraph (i n) (d n))
      (distanceGraph id (fun x y => D (x, y)))) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ z : S, ∃ u : V n, dist (i n u) z < ε := by
  intro ε hε
  filter_upwards [hgraph.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with n hn
  intro z
  rw [hausdorffEDist_comm] at hn
  obtain ⟨q, ⟨⟨u, v⟩, rfl⟩, hq⟩ := exists_edist_lt_of_hausdorffEDist_lt
    (show ((z, z), D (z, z)) ∈ distanceGraph id (fun x y => D (x, y)) from
      ⟨(z, z), rfl⟩) hn
  have hq' : dist ((z, z), D (z, z)) ((i n u, i n v), d n u v) < ε :=
    (ENNReal.ofReal_lt_ofReal_iff hε).mp (by simpa [edist_dist] using hq)
  refine ⟨u, ?_⟩
  rw [dist_comm]
  exact (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hq')

end CriticalFK.F13

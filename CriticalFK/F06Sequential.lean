import CriticalFK.F06Definitions
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # The sequential criterion used in Proposition 5.16 -/

namespace CriticalFK.F06

open Filter Topology

theorem sequential_lifts_of_uniform {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] {G : ∀ n, X n → Y} (h : UniformLifts G) :
    SequentialLifts G := by
  intro r hr x y z hx hy ε hε
  obtain ⟨δ, hδ, N, hN⟩ := h (ε / 2) (by positivity)
  have hx' := Metric.tendsto_nhds.1 hx (min (δ / 2) (ε / 2)) (by positivity)
  have hy' := Metric.tendsto_nhds.1 hy (δ / 2) (by positivity)
  have hn := (Filter.tendsto_atTop.1 hr) N
  apply Filter.eventually_atTop.1
  filter_upwards [hx', hy', hn] with j hxj hyj hj
  obtain ⟨p, hp⟩ := hN (r j) hj (x j) (y j) (by
    have htri := dist_triangle (G (r j) (x j)) z (G (r j) (y j))
    rw [dist_comm z] at htri
    have := hxj.trans_le (min_le_left _ _)
    linarith)
  refine ⟨p, fun t => ?_⟩
  have htri := dist_triangle (G (r j) (p t)) (G (r j) (x j)) z
  have := hxj.trans_le (min_le_right _ _)
  have := hp t
  linarith

/-- Compactness makes the sequential joining criterion uniform in all source points. -/
theorem uniform_lifts_of_sequential {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {G : ∀ n, X n → Y} (h : SequentialLifts G) : UniformLifts G := by
  classical
  by_contra hnot
  simp only [UniformLifts, not_forall, not_exists, not_and] at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  have bad : ∀ j : ℕ, ∃ n ≥ j, ∃ x y : X n,
      dist (G n x) (G n y) < 1 / ((j : ℝ) + 1) ∧
      ¬ ∃ p : Path x y, ∀ t, dist (G n (p t)) (G n x) < ε := by
    intro j
    obtain ⟨n, hn, x, y, hxy, hp⟩ := hbad (1 / ((j : ℝ) + 1)) (by positivity) j
    refine ⟨n, hn, x, y, hxy, ?_⟩
    rintro ⟨p, hp'⟩
    obtain ⟨t, ht⟩ := hp p
    exact ht (hp' t)
  choose r hr x y hxy hno using bad
  have hr' : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  obtain ⟨z, s, hs, hz⟩ := CompactSpace.tendsto_subseq (fun j => G (r j) (x j))
  have hs' : Tendsto s atTop atTop := hs.tendsto_atTop
  have hsmall : Tendsto (fun j => 1 / ((s j : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hs'
  have hy : Tendsto (fun j => G (r (s j)) (y (s j))) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.2
    intro η hη
    have h₁ := Metric.tendsto_nhds.1 hz (η / 2) (by positivity)
    have h₂ := hsmall.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 2))
    filter_upwards [h₁, h₂] with j hj hj'
    have htri := dist_triangle (G (r (s j)) (y (s j))) (G (r (s j)) (x (s j))) z
    have hdist := hxy (s j)
    rw [dist_comm] at hdist
    change dist (G (r (s j)) (x (s j))) z < η / 2 at hj
    linarith
  obtain ⟨J, hJ⟩ := h (r ∘ s) (hr'.comp hs') (fun j => x (s j))
    (fun j => y (s j)) z hz hy (ε / 2) (by positivity)
  obtain ⟨J', hJ'⟩ := Metric.tendsto_atTop.1 hz (ε / 2) (by positivity)
  let j := max J J'
  obtain ⟨p, hp⟩ := hJ j (le_max_left _ _)
  apply hno (s j)
  refine ⟨p, fun t => ?_⟩
  have htri := dist_triangle (G (r (s j)) (p t)) z (G (r (s j)) (x (s j)))
  rw [dist_comm z] at htri
  have h₁ := hp t
  have h₂ := hJ' j (le_max_right _ _)
  change dist (G (r (s j)) (p t)) z < ε / 2 at h₁
  change dist (G (r (s j)) (x (s j))) z < ε / 2 at h₂
  linarith

/-- Equivalence of (5.2) and the sequential test (5.3) on a compact metric target. -/
theorem uniform_lifts_iff_sequential {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)]
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] (G : ∀ n, X n → Y) :
    UniformLifts G ↔ SequentialLifts G :=
  ⟨sequential_lifts_of_uniform, uniform_lifts_of_sequential⟩

end CriticalFK.F06

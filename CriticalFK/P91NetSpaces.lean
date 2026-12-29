import CriticalFK.P91Net
import CriticalFK.P98WeakBorel
import CriticalFK.P99Weak

/-! P91: countable networks of measurable sets for distributions with the weak-* topology, for finite measures with the
weak topology, and for the state space of a disk. -/

noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace LQGMetric
open scoped ENNReal NNReal Distributions BoundedContinuousFunction

namespace CriticalFK.P91
open CriticalFK.S04

theorem net_dist (U : Opens ℂ) : @Net (DistOn U) (weakStarTop U) _ := by
  let _ : TopologicalSpace (DistOn U) := weakStarTop U
  let G : (ℕ × ℕ × ℕ) ⊕ (Finset (CoordJ × ℚ) × ℕ) → Set (DistOn U) :=
    Sum.elim (fun k => P98.polar U k.1 k.2.1 k.2.2) fun k => P98.cyl U k.1 k.2
  refine Net.of_family G ?_ fun h₀ => ?_
  · rintro (k | k)
    exacts [P98.measurableSet_polar U _ _ _, P98.measurableSet_cyl U _ _]
  set l : Filter (DistOn U) := ⨅ i : {i // h₀ ∈ G i}, 𝓟 (G i) with hl
  have mem : ∀ i, h₀ ∈ G i → ∀ᶠ h in l, h ∈ G i := fun i hi => mem_iInf_of_mem ⟨i, hi⟩ (mem_principal_self _)
  show l ≤ @nhds _ (weakStarTop U) h₀
  have e : @nhds _ (weakStarTop U) h₀ = comap (fun (h : DistOn U) (φ : TestOn U) => h φ) (𝓝 fun φ => h₀ φ) := nhds_induced _ _
  rw [e, ← tendsto_iff_comap, tendsto_pi_nhds]
  intro φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  obtain ⟨C, N, h0⟩ := P98.exists_polar U h₀ n
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 8 by positivity)
  obtain ⟨p, hp0, hp⟩ := P98.one_test U φ hn hε hm h0
  filter_upwards [mem (.inl (n, C, N)) h0, mem (.inr ({p}, m)) (by intro q hq; rw [Finset.mem_singleton.1 hq]; exact hp0)] with h h1 h2
  rw [Real.dist_eq]
  exact hp h h1 (h2 p (Finset.mem_singleton_self p))

theorem net_finiteMeasure : Net (FiniteMeasure ℂ) := by
  let I (i : P99.TestIndex ℂ) (ν : FiniteMeasure ℂ) : ℝ≥0∞ := ∫⁻ x, P99.testFamily i x ∂(ν : Measure ℂ)
  have mI : ∀ i, Measurable (I i) := fun i =>
    (Measure.measurable_lintegral (P99.testFamily i).continuous.measurable.coe_nnreal_ennreal).comp measurable_subtype_coe
  have hb := isBasis_countableBasis ℝ≥0∞
  let G : P99.TestIndex ℂ × countableBasis ℝ≥0∞ → Set (FiniteMeasure ℂ) := fun k => I k.1 ⁻¹' k.2
  refine Net.of_family G (fun k => mI _ (hb.isOpen k.2.2).measurableSet) fun ν => ?_
  set l : Filter (FiniteMeasure ℂ) := ⨅ i : {i // ν ∈ G i}, 𝓟 (G i) with hl
  have mem : ∀ i, ν ∈ G i → ∀ᶠ h in l, h ∈ G i := fun i hi => mem_iInf_of_mem ⟨i, hi⟩ (mem_principal_self _)
  have hc : l.IsCountablyGenerated := Filter.iInf.isCountablyGenerated _
  suffices H : Tendsto id l (𝓝 ν) from H
  refine P99.tendsto_of_testFamily (L := l) (m := id) fun i => ?_
  refine hb.nhds_hasBasis.tendsto_right_iff.2 fun B hB => ?_
  exact mem (i, ⟨B, hB.1⟩) hB.2

/-- The state space of a disk. -/
theorem net_diskState : Net DiskState := (net_dist IGBlueprint.quantumStrip).prod (net_finiteMeasure.prod net_finiteMeasure)

end CriticalFK.P91

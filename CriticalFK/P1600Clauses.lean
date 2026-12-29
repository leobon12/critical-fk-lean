import CriticalFK.P1600Splice

/-! P1600: the clauses of a primary extraction pass from the subsequences `splice N j₀` to the whole sequence. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1600
open I01 P1382 P542

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {N : ℕ}

theorem upper_splice (A : ℕ → Set ST1.Sphere) (N j₀ : ℕ) (h : j₀ ≤ N) :
    spatialUpperLimit (fun n => A (splice N j₀ n)) = spatialUpperLimit A := by
  refine Subset.antisymm (iInter_mono fun k => closure_mono ?_) (subset_iInter fun k => ?_)
  · exact iUnion₂_subset fun j hj => subset_iUnion₂_of_subset (splice N j₀ j) (hj.trans ((splice_mono h).id_le j)) Subset.rfl
  · refine (iInter_subset _ (k + 1 + N)).trans (closure_mono (iUnion₂_subset fun j hj => ?_))
    have hj' : k + 1 + N ≤ j := hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 + N := ⟨j - N - 1, by omega⟩
    exact subset_iUnion₂_of_subset (n + 1) (by change k ≤ n + 1; omega) Subset.rfl

theorem mosaicLimits_splice (h : HasMosaicLimits (restrictPrimary p (splice N 0))) : HasMosaicLimits p := by
  intro q
  have h' : ∀ᵐ ω ∂p.law, _ := h q
  filter_upwards [h'] with ω h1
  filter_upwards [h1] with m h1 hadm i hi
  obtain ⟨a, b, c, d⟩ := h1 ((splice_mono (Nat.zero_le N)).tendsto_atTop.eventually hadm) i hi
  have hu := upper_splice (fun j => retainedCell p j ω q m i) N 0 (Nat.zero_le N)
  change SpatialSetLimit (fun j => retainedCell p (splice N 0 j) ω q m i)
      (spatialUpperLimit fun j => retainedCell p (splice N 0 j) ω q m i) at a
  change SpatialSetLimit (fun j => retainedStar p (splice N 0 j) ω q m i)
      (spatialUpperLimit fun j => retainedCell p (splice N 0 j) ω q m i) at b
  rw [hu] at a b
  have c' : Tendsto (fun j => retainedArea p j ω q m i) atTop _ := tend (N := N) (j₀ := 0) c
  have d' : Tendsto (fun j => retainedPerimeter p j ω q m i) atTop _ := tend (N := N) (j₀ := 0) d
  exact ⟨fun ε hε => ev (N := N) (j₀ := 0) (a ε hε), fun ε hε => ev (N := N) (j₀ := 0) (b ε hε),
    c'.liminf_eq.symm ▸ c', d'.liminf_eq.symm ▸ d'⟩

theorem explorationMesh_splice (h : ExplorationMesh (restrictPrimary p (splice N 0))) : ExplorationMesh p := by
  have h' : ∀ᵐ ω ∂p.law, _ := h
  filter_upwards [h'] with ω hω
  refine ⟨fun a ε hε => ?_, fun a ε hε v hv => ?_, fun ε hε => ⟨?_, fun a => ?_⟩, fun a ε hε =>
    ev (N := N) (j₀ := 0) (hω.2.2.2.1 a ε hε), fun ε hε => ⟨ev (N := N) (j₀ := 0) (hω.2.2.2.2 ε hε).1,
    fun a => ev (N := N) (j₀ := 0) ((hω.2.2.2.2 ε hε).2 a)⟩⟩
  · obtain ⟨s, hs, h1⟩ := hω.1 a ε hε
    exact ⟨s, hs, ev (N := N) (j₀ := 0) h1⟩
  · obtain ⟨h0, t, h1, h2, h3⟩ := hω.2.1 a ε hε v hv
    exact ⟨h0, t, h1, h2, ev (N := N) (j₀ := 0) h3⟩
  · obtain ⟨s, hs, h1⟩ := (hω.2.2.1 ε hε).1
    exact ⟨s, hs, ev (N := N) (j₀ := 0) h1⟩
  · obtain ⟨s, hs, h1⟩ := (hω.2.2.1 ε hε).2 a
    exact ⟨s, hs, ev (N := N) (j₀ := 0) h1⟩

theorem requests_splice (h : PrimaryRequests (restrictPrimary p (splice N 0))) : PrimaryRequests p := by
  have h' : ∀ᵐ ω ∂p.law, _ := h
  filter_upwards [h'] with ω hω a i hai hv
  obtain ⟨face, ε, ε', k, k', t, η, h1, h2, h3, h4, h5⟩ := hω a i hai hv
  exact ⟨face, ε, ε', k, k', t, η, h1, h2, h3, h4, ev (N := N) (j₀ := 0) h5⟩

theorem cauchy_splice (h : PrimaryObservationCauchy (restrictPrimary p (splice N 0))) :
    PrimaryObservationCauchy p := by
  intro q
  have h' : ∀ᵐ ω ∂p.law, _ := h q
  filter_upwards [h'] with ω h1
  filter_upwards [h1] with m h1 hv i hi ε hε
  obtain ⟨M, hM⟩ := h1 ((splice_mono (Nat.zero_le N)).tendsto_atTop.eventually hv) i hi ε hε
  refine ⟨M + 1 + N, fun j hj k hk => ?_⟩
  obtain ⟨a, rfl⟩ : ∃ n, j = n + 1 + N := ⟨j - N - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ n, k = n + 1 + N := ⟨k - N - 1, by omega⟩
  exact hM (a + 1) (by omega) (b + 1) (by omega)

theorem cells_splice (h : PrimaryCellComparison (restrictPrimary p (splice N 0))) : PrimaryCellComparison p := by
  have h' : ∀ᵐ ω ∂p.law, _ := h
  filter_upwards [h'] with ω hω
  refine ⟨fun a ε hε => ?_, fun ε hε => ev (N := N) (j₀ := 0) (hω.2 ε hε)⟩
  have h1 := hω.1 a ε hε
  simp only [cell_restrict] at h1
  exact ev (N := N) (j₀ := 0) h1

theorem labels_splice (h : PrimaryLabels (restrictPrimary p (splice N 0))) : PrimaryLabels p := by
  have h' : ∀ᵐ ω ∂p.law, _ := h
  filter_upwards [h'] with ω hω a
  obtain ⟨h1, h2, h3, h4⟩ := hω a
  exact ⟨tend (N := N) (j₀ := 0) h1, fun i => tend (N := N) (j₀ := 0) (h2 i), h3, tend (N := N) (j₀ := 0) h4⟩

theorem joint_splice (h : ∀ j₀ ≤ N, S12.L7_2_joint_repaired (primaryExperiment (restrictPrimary p (splice N j₀)))) :
    S12.L7_2_joint_repaired (primaryExperiment p) := by
  obtain ⟨⟨-, b, -, d, e⟩, -, g, i, k⟩ := h 0 (Nat.zero_le N)
  have hread : ∀ j₀ n, (primaryExperiment (restrictPrimary p (splice N j₀))).finiteRead n =
      (primaryExperiment p).finiteRead (splice N j₀ n) := fun j₀ => finiteRead_restrict p _
  refine ⟨⟨every (N := N) fun j hj => (h j hj).1.1, b, every (N := N) fun j hj => (h j hj).1.2.2.1, d, fun n φ hφ hb => ?_⟩,
    every (N := N) fun j hj n => ?_, g, i, k⟩
  · have h1 := e n φ hφ hb
    simp only [hread] at h1
    exact tend (N := N) (j₀ := 0) h1
  · rw [← hread]; exact (h j hj).2.1 n

end CriticalFK.P1600

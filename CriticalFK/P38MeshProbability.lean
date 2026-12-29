import CriticalFK.P38MeshEvents
import CriticalFK.P38NestedContainment
import CriticalFK.P38ConformalReadout

/-! The exact probabilistic diameter estimate sufficient for the disk
construction. These helpers do not supply that estimate. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38

theorem ae_exists_notMem_of_antitone_limit_zero
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) (ha : Antitone E)
    (ht : Tendsto (fun n => μ (E n)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, ∃ n, ω ∉ E n := by
  have hi := tendsto_measure_iInter_atTop (fun n => (hE n).nullMeasurableSet)
    ha ⟨0, measure_ne_top μ _⟩
  have hz : μ (⋂ n, E n) = 0 := tendsto_nhds_unique hi ht
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hz] with ω hω
  simpa only [mem_iInter, not_forall] using hω

theorem antitone_limit_zero_of_ae_exists_notMem
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) (ha : Antitone E)
    (h : ∀ᵐ ω ∂μ, ∃ n, ω ∉ E n) :
    Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
  have hz : μ (⋂ n, E n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [h] with ω hω
    simpa only [mem_iInter, not_forall] using hω
  simpa only [hz, Function.comp_def] using
    tendsto_measure_iInter_atTop (fun n => (hE n).nullMeasurableSet)
      ha ⟨0, measure_ne_top μ _⟩

theorem ae_meshShrinks_iff_level_prob
    (hF : S10.TwoValuedFamilySpec S10.twoValuedFamily)
    {U : Window} (hU : Bornology.IsBounded (points U)) (c : ℝ)
    (μ : Measure (Fld U)) [IsFiniteMeasure μ] :
    (∀ᵐ k ∂μ, MeshShrinks U c k) ↔
      ∀ ε > 0, Tendsto (fun n => μ {k | LargeLevel U c k n ε}) atTop (𝓝 0) := by
  have hm (n : ℕ) (ε : ℝ) : MeasurableSet {k : Fld U | LargeLevel U c k n ε} :=
    (measurable_const.prodMk measurable_id) (measurableSet_largeLevel hF U n ε)
  constructor
  · intro h ε hε
    apply antitone_limit_zero_of_ae_exists_notMem μ (fun n => hm n ε)
      (largeLevel_antitone hU c ε)
    filter_upwards [h] with k hk
    obtain ⟨N, hN⟩ := hk ε hε
    exact ⟨N, hN N le_rfl⟩
  · intro h
    have hj (j : ℕ) : ∀ᵐ k ∂μ,
        ∃ n, ¬ LargeLevel U c k n (1 / ((j : ℝ) + 1)) :=
      ae_exists_notMem_of_antitone_limit_zero μ (fun n => hm n _)
        (largeLevel_antitone hU c _) (h _ Nat.one_div_pos_of_nat)
    filter_upwards [ae_all_iff.2 hj] with k hk
    exact (meshShrinks_iff_countable hU c k).2 hk

theorem s43_ae_branchesShrink_iff_level_prob (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    (∀ᵐ k ∂gffLaw U (fun _ => c), BranchesShrink U c k) ↔
      ∀ ε > 0, Tendsto (fun n => (gffLaw U (fun _ => c))
        {k | LargeLevel U c k n ε}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (gffLaw U (fun _ => c)) :=
    P202.isProbability_gff (LQGMetric.zbAdmissible_of_isBounded hU.2) c
  rw [← ae_meshShrinks_iff_level_prob h.1 hU.2]
  have hf := s43_ae_finite_large_levels h hU c
  constructor
  · intro hb
    filter_upwards [hf, hb] with k hk hkb
    exact (meshShrinks_iff_branchesShrink hU.2 hk).2 hkb
  · intro hm
    exact hm.mono fun _ => meshShrinks_branchesShrink

theorem s43_disk_exists_unique_of_level_prob (h : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U)
    (ht : ∀ ε > 0, Tendsto (fun n => (gffLaw U (fun _ => 0))
      {k | LargeLevel U 0 k n ε}) atTop (𝓝 0)) :
    ∃! ν : ProbabilityMeasure ST3.LoopCollection,
      S43.IsNestedCLE4In (onSphere U) ν :=
  s43_disk_exists_unique_of_shrink h hU
    ((s43_ae_branchesShrink_iff_level_prob h hU 0).2 ht)

theorem s43_nestedDisk_of_level_prob (h : S43.U6_1a)
    (ht : ∀ U : Window, S43.BoundedDisk U → ∀ ε > 0,
      Tendsto (fun n => (gffLaw U (fun _ => 0))
        {k | LargeLevel U 0 k n ε}) atTop (𝓝 0)) : S43.NestedDisk :=
  ⟨fun U hU => s43_disk_exists_unique_of_level_prob h hU (ht U hU),
    s43_nestedDisk_conformal h⟩

#print axioms ae_meshShrinks_iff_level_prob
#print axioms s43_ae_branchesShrink_iff_level_prob
#print axioms s43_nestedDisk_of_level_prob

end CriticalFK.P38

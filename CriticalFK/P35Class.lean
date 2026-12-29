import CriticalFK.P35SlabNull

/-! P35: **the bridge-and-tail class** (pages 154-155). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S24_N7

/-- The middle pieces with end points below `K` which are good. -/
def goodEnds (K : ℝ) (T : ℝ≥0) (N : Set C(ℝ, ℝ)) : Set MoT.HalfPath := {x | x 0 < K → x (2 * T) < K → x ∈ Good K T N}

theorem measurableSet_goodEnds (K : ℝ) (T : ℝ≥0) {N : Set C(ℝ, ℝ)} (hN : MeasurableSet N) : MeasurableSet (goodEnds K T N) := by
  have h (t : ℝ≥0) : MeasurableSet {x : MoT.HalfPath | x t < K} := measurable_eval t measurableSet_Iio
  have e : goodEnds K T N = {x : MoT.HalfPath | x 0 < K}ᶜ ∪ ({x : MoT.HalfPath | x (2 * T) < K}ᶜ ∪ Good K T N) := by
    ext x
    change (_ → _ → _) ↔ _ ∨ _ ∨ _
    simp only [mem_compl_iff, imp_iff_not_or]
    rfl
  rw [e]
  exact (h 0).compl.union ((h _).compl.union (measurableSet_Good K T hN))

theorem goodEnds_stop (K : ℝ) (T : ℝ≥0) (N : Set C(ℝ, ℝ)) (x : MoT.HalfPath) :
    stopPath (2 * T) x ∈ goodEnds K T N ↔ x ∈ goodEnds K T N := by
  have h1 : stopPath (2 * T) x 0 = x 0 := by change x (min 0 (2 * T)) = _; rw [min_eq_left zero_le]
  have h2 : stopPath (2 * T) x (2 * T) = x (2 * T) := by change x (min (2 * T) (2 * T)) = _; rw [min_self]
  change (_ → _ → _) ↔ (_ → _ → _)
  rw [h1, h2, Good_stop]

/-- The slab law and Brownian motion from a Lebesgue point. -/
theorem slab_null_motion {K : ℝ} {T : ℝ≥0} (hT : 0 < T) {ends : Measure (ℝ × ℝ)} [IsProbabilityMeasure ends]
    (he : S14.SameFieldClass ends (volume.restrict (Iio K ×ˢ Iio K))) {N : Set S01.CylinderField} (hN : MeasurableSet N) :
    S16.slabSampler T K ends N = 0 ↔ ∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener, up x w ∈ goodEnds K T (pathNull N) := by
  have hT2 : 0 < 2 * T := by positivity
  rw [slab_null hT he hN, bridge_class hT2 (measurableSet_goodEnds K T (measurableSet_pathNull hN)) (goodEnds_stop K T _)]
  refine eventually_congr (ae_of_all _ fun p => ?_)
  have key : (∀ᵐ w ∂MoT.wiener, brid (2 * T) p.1 p.2 w ∈ goodEnds K T (pathNull N)) ↔
      ∀ᵐ w ∂MoT.wiener, p.1 < K → p.2 < K → brid (2 * T) p.1 p.2 w ∈ Good K T (pathNull N) := by
    refine eventually_congr ?_
    filter_upwards [zero_ae] with w hw
    change (brid (2 * T) p.1 p.2 w 0 < K → brid (2 * T) p.1 p.2 w (2 * T) < K → _) ↔ _
    rw [brid_zero _ _ _ hw, brid_end hT2]
  rw [key]
  constructor
  · intro h
    by_cases h1 : p.1 < K
    · by_cases h2 : p.2 < K
      · exact (h h1 h2).mono fun w hw _ _ => hw
      · exact ae_of_all _ fun w _ h' => absurd h' h2
    · exact ae_of_all _ fun w h' => absurd h' h1
  · exact fun h h1 h2 => h.mono fun w hw => hw h1 h2

/-- Null for the slab law with the barrier `B` gives null for the paths with maximum below `B`. -/
theorem nullB_of_slab {B : ℝ} {T : ℝ≥0} {N : Set C(ℝ, ℝ)} (hN : MeasurableSet N)
    (h : ∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener, up x w ∈ goodEnds B T N) : NullB B N := by
  rw [null_window B T hN]
  filter_upwards [h] with x hx
  filter_upwards [hx, zero_ae] with w hw w0 h1 _ h2
  refine hw ?_ h2
  change x + w 0 < B
  rwa [w0, add_zero]

/-- Null for all paths gives null for every slab law. -/
theorem slab_of_nullAll {K : ℝ} {T : ℝ≥0} {N : Set C(ℝ, ℝ)} (hN : MeasurableSet N) (h : NullAll N) :
    ∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener, up x w ∈ goodEnds K T N := by
  have h1 : ∀ n : ℕ, ∀ᵐ x : ℝ, ∀ᵐ w ∂MoT.wiener, x < (n : ℝ) + 1 → (∀ t ≤ 2 * T, up x w t ≤ (n : ℝ) + 1) →
      up x w (2 * T) < (n : ℝ) + 1 → up x w ∈ Good ((n : ℝ) + 1) T N := fun n =>
    (null_window ((n : ℝ) + 1) T hN).1 ((nullAll_iff N).1 h n)
  filter_upwards [ae_all_iff.2 h1] with x hx
  filter_upwards [ae_all_iff.2 hx, zero_ae] with w hw w0 h2 h3
  obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 2 * T)).exists_isMaxOn
    ⟨0, le_rfl, zero_le⟩ (up x w).continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (max K (up x w t₀))
  have hK : K < (n : ℝ) + 1 := by have := (le_max_left _ _).trans_lt hn; linarith
  have hM : up x w t₀ < (n : ℝ) + 1 := by have := (le_max_right _ _).trans_lt hn; linarith
  have hx0 : up x w 0 = x := by change x + w 0 = x; rw [w0, add_zero]
  have hall : ∀ t ≤ 2 * T, up x w t ≤ (n : ℝ) + 1 := fun t ht => (hmax ⟨zero_le, ht⟩ : up x w t ≤ up x w t₀).trans hM.le
  refine Good_lower hK T hN h2 h3 (hw n ?_ hall (h3.trans hK))
  rw [← hx0]; exact h2.trans hK

theorem gaussian_class : S14.SameFieldClass (gaussianReal 0 1) volume :=
  ⟨gaussianReal_absolutelyContinuous _ one_ne_zero, gaussianReal_absolutelyContinuous' _ one_ne_zero⟩

theorem half_mass (K : ℝ) : gaussianReal 0 1 (Iio K) ≠ 0 := fun h => by
  have h2 := gaussian_class.2 h
  rw [Real.volume_Iio] at h2
  exact ENNReal.top_ne_zero h2

theorem half_class (K : ℝ) : IsProbabilityMeasure (S16.samplingMeasure ((gaussianReal 0 1).restrict (Iio K))) ∧
    S14.SameFieldClass (S16.samplingMeasure ((gaussianReal 0 1).restrict (Iio K))) (volume.restrict (Iio K)) := by
  have h0 : (gaussianReal 0 1).restrict (Iio K) univ ≠ 0 := by rw [Measure.restrict_apply_univ]; exact half_mass K
  have ht : (gaussianReal 0 1).restrict (Iio K) univ ≠ ∞ := measure_ne_top _ _
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rw [S16.samplingMeasure, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 ht]
  · exact Measure.smul_absolutelyContinuous.trans (gaussian_class.1.restrict _)
  · exact (gaussian_class.2.restrict _).trans (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 ht))

theorem endpoint_class (K : ℝ) : IsProbabilityMeasure (S16.endpointSampler K) ∧
    S14.SameFieldClass (S16.endpointSampler K) (volume.restrict (Iio K ×ˢ Iio K)) := by
  obtain ⟨h1, h2, h3⟩ := half_class K
  have e : (volume : Measure (ℝ × ℝ)).restrict (Iio K ×ˢ Iio K) = (volume.restrict (Iio K)).prod (volume.restrict (Iio K)) := by
    rw [Measure.prod_restrict]; rfl
  refine ⟨?_, ?_, ?_⟩
  · change IsProbabilityMeasure ((S16.samplingMeasure _).prod (S16.samplingMeasure _)); infer_instance
  · rw [e]; exact h2.prod h2
  · rw [e]; exact h3.prod h3

/-- **Pages 154-155**: the maximum description and the bridge-and-tail description of the full field have the same null sets. -/
theorem bridge_and_tail_class : S16.U8_9a := by
  intro height position hh1 hp1 hh hp
  have main : ∀ (m K : ℝ) (ends : Measure (ℝ × ℝ)) [IsProbabilityMeasure ends], 0 < m →
      S14.SameFieldClass ends (volume.restrict (Iio K ×ˢ Iio K)) →
      IsProbabilityMeasure (S16.slabSampler m K ends) ∧ S16.slabSampler m K ends ≪ S16.maximumSampler height position := by
    intro m K ends _ hm he
    lift m to ℝ≥0 using hm.le
    have hT : 0 < m := by exact_mod_cast hm
    refine ⟨prob_slab hT he, Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_⟩
    exact (slab_null_motion hT he hN).2 (slab_of_nullAll (measurableSet_pathNull hN) ((maximum_null hh hp hN).1 h0))
  have up1 : S16.maximumSampler height position ≪ S16.bridgeMixture := by
    refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
    refine (maximum_null hh hp hN).2 ((nullAll_iff _).2 fun n => ?_)
    have h1 : S16.slabSampler ((n : ℝ) + 1) ((n : ℝ) + 1) (S16.endpointSampler ((n : ℝ) + 1)) N = 0 := by
      rw [S16.bridgeMixture, Measure.sum_apply _ hN, ENNReal.tsum_eq_zero] at h0
      have h2 := h0 n
      rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h2
      refine h2.resolve_left ?_
      exact (ENNReal.zpow_pos two_ne_zero ENNReal.ofNat_ne_top _).ne'
    obtain ⟨p1, c1⟩ := endpoint_class ((n : ℝ) + 1)
    have hT : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    have e : ((n : ℝ) + 1) = (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) := by push_cast; ring
    have h3 : S16.slabSampler (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ) ((n : ℝ) + 1) (S16.endpointSampler ((n : ℝ) + 1)) N = 0 := by
      rw [← e]; exact h1
    exact nullB_of_slab (measurableSet_pathNull hN) ((slab_null_motion hT c1 hN).1 h3)
  refine ⟨up1, main, up1, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [S16.bridgeMixture, Measure.sum_apply _ hN, ENNReal.tsum_eq_zero]
  intro n
  obtain ⟨p1, c1⟩ := endpoint_class ((n : ℝ) + 1)
  rw [Measure.smul_apply, (main ((n : ℝ) + 1) ((n : ℝ) + 1) _ (by positivity) c1).2 h0, smul_zero]

end CriticalFK.P35

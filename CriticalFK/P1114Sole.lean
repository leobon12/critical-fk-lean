import CriticalFK.P220Pole
import CriticalFK.P618Pole
import CriticalFK.P38Mobius

/-! P1114: a Möbius invariant law on collections of simple loops does not charge the collections
with exactly one loop. Under the dilations `z ↦ z / (n + 1)` a loop which avoids infinity shrinks
to a point, so the sole loop passes through infinity; by invariance it passes through every point
of a countable dense set, hence it covers the sphere. No property of the field is used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P1114
open P220

/-- The collections with exactly one loop, counted with multiplicity. -/
def Sole : Set ST3.LoopCollection := {Γ | ST3.loopSum Γ (fun _ => 1) = 1}

theorem mem_sole {Γ : ST3.LoopCollection} :
    Γ ∈ Sole ↔ ∃ i : ST3.Occurrence Γ, ∀ j, j = i := by
  show ST3.loopSum Γ (fun _ => 1) = 1 ↔ _
  rw [ST3.loopSum, ENNReal.tsum_const, mul_one]
  rw [show ((ENat.card (ST3.Occurrence Γ) : ℕ∞) : ℝ≥0∞) = 1 ↔ ENat.card (ST3.Occurrence Γ) = 1 by
    exact_mod_cast Iff.rfl, ENat.card_eq_one_iff_unique]
  constructor
  · rintro ⟨h⟩
    exact ⟨h.toInhabited.default, h.uniq⟩
  · rintro ⟨i, hi⟩
    exact ⟨⟨⟨i⟩, hi⟩⟩

theorem measurable_sole : MeasurableSet Sole :=
  P39.loopSum_measurable _ measurable_const (measurableSet_singleton 1)

theorem sole_map (f : Sph ≃ₜ Sph) : ST3.mapCollection f ⁻¹' Sole = Sole := by
  ext Γ
  obtain ⟨e, -⟩ := ST3.mapCollection_spec f Γ
  simp only [mem_preimage, mem_sole]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, fun j => (e.symm_apply_eq.2 (hi (e j)).symm).symm⟩
  · rintro ⟨i, hi⟩
    exact ⟨e i, fun j => e.symm_apply_eq.1 (hi _)⟩

/-- The collections with a loop of diameter at least `ε`. -/
def Big (ε : ℝ) : Set ST3.LoopCollection :=
  {Γ | ∃ i : ST3.Occurrence Γ, ε ≤ (ST3.occurrenceLoop i).diameter}

theorem measurable_big (ε : ℝ) : MeasurableSet (Big ε) := by
  have hc : MeasurableSet {a : ST3.Loop | ε ≤ a.diameter} :=
    measurableSet_le measurable_const P39.diameter_measurable
  have h1 := P39.loopSum_measurable ({a : ST3.Loop | ε ≤ a.diameter}.indicator 1)
    (measurable_one.indicator hc)
  have e : Big ε = {Γ | ST3.loopSum Γ ({a : ST3.Loop | ε ≤ a.diameter}.indicator 1) = 0}ᶜ := by
    ext Γ
    simp only [Big, mem_ofPred_eq, mem_compl_iff, ST3.loopSum, ENNReal.tsum_eq_zero, not_forall]
    refine exists_congr fun i => ?_
    by_cases h : ε ≤ (ST3.occurrenceLoop i).diameter <;> simp [h]
  rw [e]
  exact (h1 (measurableSet_singleton 0)).compl

theorem scale_ne (n : ℕ) : ((n : ℂ) + 1)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_add_one_ne_zero n)

/-- The dilation `z ↦ z / (n + 1)`. -/
def dil (n : ℕ) : Sph ≃ₜ Sph := P38.affineSphere ((n : ℂ) + 1)⁻¹ 0 (scale_ne n)

theorem dil_pt (n : ℕ) (z : ℂ) : dil n (pt z) = pt (((n : ℂ) + 1)⁻¹ * z) := by
  show pt (((n : ℂ) + 1)⁻¹ * z + 0) = _
  rw [add_zero]

theorem dil_mobius (n : ℕ) : ST2.IsMobius (dil n) := by
  refine ⟨((n : ℂ) + 1)⁻¹, 0, 0, 1, by simpa using scale_ne n, fun p => ?_⟩
  cases p using OnePoint.rec with
  | infty =>
    show pole = if (0 : ℂ) = 0 then pole else _
    simp
  | coe w =>
    refine (dil_pt n w).trans ?_
    show _ = if 0 * w + 1 = 0 then pole else pt ((((n : ℂ) + 1)⁻¹ * w + 0) / (0 * w + 1))
    simp

/-- A loop which avoids infinity shrinks to the origin. -/
theorem shrink {a : ST3.Loop} (ha : pole ∉ a.trace) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (a.map (dil n)).diameter < ε := by
  have hK : IsCompact (pt ⁻¹' a.trace) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' (P39.traceCompact a).isCompact ?_
    intro x hx
    cases x using OnePoint.rec with
    | infty => exact (ha hx).elim
    | coe z => exact ⟨z, rfl⟩
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hU : pt ⁻¹' ball (pt 0) (ε / 3) ∈ 𝓝 (0 : ℂ) :=
    OnePoint.continuous_coe.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by positivity))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hlim : Tendsto (fun n : ℕ => |r| * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul |r|
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  have hsub : (a.map (dil n)).trace ⊆ ball (pt 0) (ε / 3) := by
    rw [P38.loop_map_trace]
    rintro - ⟨x, hx, rfl⟩
    cases x using OnePoint.rec with
    | infty => exact (ha hx).elim
    | coe z =>
      show dil n (pt z) ∈ _
      rw [dil_pt]
      refine hball ?_
      rw [mem_ball_zero_iff, norm_mul, norm_inv]
      have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
        rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
      have h2 : ‖z‖ ≤ |r| := (mem_closedBall_zero_iff.1 (hr hx)).trans (le_abs_self r)
      rw [h1, mul_comm, ← one_div]
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_lt hn
  calc (a.map (dil n)).diameter ≤ Metric.diam (ball (pt 0) (ε / 3)) :=
        Metric.diam_mono hsub isBounded_ball
    _ ≤ 2 * (ε / 3) := Metric.diam_ball (by positivity)
    _ < ε := by linarith

variable {μ : Measure ST3.LoopCollection}

/-- The sole loop passes through infinity. -/
theorem sole_through_pole [IsFiniteMeasure μ]
    (hμ : ∀ f : Sph ≃ₜ Sph, ST2.IsMobius f → μ.map (ST3.mapCollection f) = μ) :
    μ (Sole \ through pole) = 0 := by
  have hmap : ∀ f : Sph ≃ₜ Sph, Measurable (ST3.mapCollection f) := fun f =>
    (ST3.mapCollection_continuous f).measurable
  have hT := measurable_through pole
  -- a sole loop of diameter at least `ε`
  have key : ∀ ε : ℝ, 0 < ε → μ (Sole ∩ Big ε) ≤ μ (Sole ∩ through pole) := by
    intro ε hε
    let G : ℕ → Set ST3.LoopCollection := fun n =>
      (Sole \ through pole) ∩ ST3.mapCollection (dil n) ⁻¹' Big ε
    have hG : Tendsto (fun n => μ (G n)) atTop (𝓝 0) := by
      have h := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (A := ∅) (As := G) atTop μ
        (fun n => (measurable_sole.diff hT).inter (hmap _ (measurable_big ε))) (fun Γ => ?_)
      · simpa using h
      by_cases hΓ : Γ ∈ Sole \ through pole
      · obtain ⟨i, hi⟩ := mem_sole.1 hΓ.1
        have hp : pole ∉ (ST3.occurrenceLoop i).trace := fun h => hΓ.2 ⟨i, h⟩
        filter_upwards [shrink hp hε] with n hn
        refine iff_of_false (fun h => ?_) (notMem_empty _)
        obtain ⟨j, hj⟩ := h.2
        obtain ⟨e, he⟩ := ST3.mapCollection_spec (dil n) Γ
        obtain ⟨k, rfl⟩ := e.surjective j
        rw [he, hi k] at hj
        exact hn.not_ge hj
      · exact Eventually.of_forall fun n => iff_of_false (fun h => hΓ h.1) (notMem_empty _)
    have hle : ∀ n, μ (Sole ∩ Big ε) ≤ μ (Sole ∩ through pole) + μ (G n) := by
      intro n
      conv_lhs => rw [← hμ (dil n) (dil_mobius n)]
      rw [Measure.map_apply (hmap _) (measurable_sole.inter (measurable_big ε)),
        preimage_inter, sole_map]
      refine (measure_mono fun Γ h => ?_).trans (measure_union_le _ _)
      by_cases h' : Γ ∈ through pole
      · exact Or.inl ⟨h.1, h'⟩
      · exact Or.inr ⟨⟨h.1, h'⟩, h.2⟩
    have h := ge_of_tendsto' (tendsto_const_nhds.add hG) hle
    rwa [add_zero] at h
  have hall : μ Sole ≤ μ (Sole ∩ through pole) := by
    have hU : Sole = ⋃ k : ℕ, Sole ∩ Big (1 / ((k : ℝ) + 1)) := by
      rw [← inter_iUnion]
      refine (inter_eq_left.2 fun Γ hΓ => ?_).symm
      obtain ⟨i, -⟩ := mem_sole.1 hΓ
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt i.val.1.property
      exact mem_iUnion.2 ⟨k, i, hk.le⟩
    have hmono : Monotone fun k : ℕ => Sole ∩ Big (1 / ((k : ℝ) + 1)) := by
      rintro k l hkl Γ ⟨h1, i, hi⟩
      exact ⟨h1, i, (Nat.one_div_le_one_div hkl).trans hi⟩
    conv_lhs => rw [hU]
    rw [hmono.measure_iUnion]
    exact iSup_le fun k => key _ Nat.one_div_pos_of_nat
  have h := measure_inter_add_sdiff (μ := μ) Sole hT
  refine le_antisymm ?_ zero_le
  refine (ENNReal.add_le_add_iff_left (measure_ne_top μ (Sole ∩ through pole))).1 ?_
  rw [h, add_zero]
  exact hall

/-- **A Möbius invariant law of simple loops never has exactly one loop.** -/
theorem sole_null [IsFiniteMeasure μ]
    (hμ : ∀ f : Sph ≃ₜ Sph, ST2.IsMobius f → μ.map (ST3.mapCollection f) = μ)
    (hs : ∀ᵐ Γ ∂μ, Γ.IsSimpleDisjoint) : ∀ᵐ Γ ∂μ, Γ ∉ Sole := by
  have hz : ∀ z : ℂ, μ (Sole \ through (pt z)) = 0 := by
    intro z
    have h1 := sole_through_pole hμ
    rw [← hμ _ (toPole_mobius z), Measure.map_apply (ST3.mapCollection_continuous _).measurable
      (measurable_sole.diff (measurable_through _)), preimage_sdiff, sole_map,
      ← Lib.SphereTopology.toPole_self z, through_map] at h1
    exact h1
  have hd : ∀ᵐ Γ ∂μ, ∀ n : ℕ, Γ ∉ Sole \ through (pt (TopologicalSpace.denseSeq ℂ n)) :=
    ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (hz _)
  filter_upwards [hs, hd] with Γ hΓ hn hS
  obtain ⟨i, hi⟩ := mem_sole.1 hS
  refine P618.trace_ne_univ (hΓ.1 i) ?_
  have hcl : IsClosed (ST3.occurrenceLoop i).trace := (P39.traceCompact _).isCompact.isClosed
  have hdense : Dense (range fun n : ℕ => pt (TopologicalSpace.denseSeq ℂ n)) :=
    OnePoint.denseRange_coe.comp (TopologicalSpace.denseRange_denseSeq ℂ) OnePoint.continuous_coe
  refine eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_minimal ?_ hcl)
  rintro - ⟨n, rfl⟩
  by_contra hx
  refine hn n ⟨hS, ?_⟩
  rintro ⟨j, hj⟩
  rw [hi j] at hj
  exact hx hj

end CriticalFK.P1114

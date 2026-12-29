import CriticalFK.P38ContinuationDefs
import CriticalFK.P38NearIdentity
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Restricting a plane-supported collection to larger disks converges in the
spherical matching metric, and therefore also in law. Multiplicities are kept. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem loop_trace_bounded_in_plane {a : Loop} (ha : OnePoint.infty ∉ a.trace) :
    ∃ R : ℝ, a.trace ⊆ S43.disk R := by
  have hc : IsCompact a.trace := isCompact_range (Quot.out a).continuous
  have hb := ((OnePoint.isClosed_iff_of_notMem ha).1 hc.isClosed).2.isBounded
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : ℂ)
  refine ⟨R, ?_⟩
  intro x hx
  induction x using OnePoint.rec with
  | infty => exact (ha hx).elim
  | coe z => exact ⟨z, hR hx, rfl⟩

theorem disk_mono {r R : ℝ} (h : r ≤ R) : S43.disk r ⊆ S43.disk R :=
  image_mono (Metric.ball_subset_ball h)

theorem localCollection_sub (U : Set Sphere) (Γ : LoopCollection)
    (a : NonconstantLoop) : (localCollection U Γ).multiplicity a ≤ Γ.multiplicity a := by
  change (if a.val.trace ⊆ U then Γ.multiplicity a else 0) ≤ _
  split_ifs <;> omega

theorem planeSupported_iff_localCollection_eq (Γ : LoopCollection) :
    PlaneSupported Γ ↔ localCollection ({OnePoint.infty}ᶜ : Set Sphere) Γ = Γ := by
  constructor
  · intro h
    apply collection_ext
    intro a
    change (if a.val.trace ⊆ ({OnePoint.infty}ᶜ : Set Sphere)
      then Γ.multiplicity a else 0) = _
    by_cases hz : Γ.multiplicity a = 0
    · simp [hz]
    · rw [if_pos]
      intro x hx he
      exact h a hz ((mem_singleton_iff.1 he) ▸ hx)
  · intro he a ha hp
    have hv := congrArg (fun C : LoopCollection => C.multiplicity a) he
    change (if a.val.trace ⊆ ({OnePoint.infty}ᶜ : Set Sphere)
      then Γ.multiplicity a else 0) = _ at hv
    have hn : ¬ a.val.trace ⊆ ({OnePoint.infty}ᶜ : Set Sphere) :=
      fun hh => hh hp (mem_singleton _)
    rw [if_neg hn] at hv
    exact ha hv.symm

theorem measurableSet_planeSupported :
    MeasurableSet {Γ : LoopCollection | PlaneSupported Γ} := by
  letI := collection_secondCountable
  simp_rw [planeSupported_iff_localCollection_eq]
  exact measurableSet_eq_fun
    (measurable_localCollection (isClosed_singleton.isOpen_compl)) measurable_id

theorem localCollection_tendsto {Γ : LoopCollection} (hΓ : PlaneSupported Γ) :
    Tendsto (fun n : ℕ => localCollection (S43.disk ((n : ℝ) + 1)) Γ)
      atTop (𝓝 Γ) := by
  apply tendsto_of_multiplicity_stabilizes
  · intro n a
    exact localCollection_sub _ _ _
  · intro a
    by_cases hz : Γ.multiplicity a = 0
    · exact Eventually.of_forall fun n =>
        Nat.eq_zero_of_le_zero (hz ▸ localCollection_sub _ Γ a) |>.trans hz.symm
    · obtain ⟨R, hR⟩ := loop_trace_bounded_in_plane (hΓ a hz)
      obtain ⟨N, hN⟩ := exists_nat_ge R
      filter_upwards [eventually_ge_atTop N] with n hn
      have hi : a.val.trace ⊆ S43.disk ((n : ℝ) + 1) :=
        hR.trans (disk_mono (hN.trans (by exact_mod_cast (by omega : N ≤ n + 1))))
      exact if_pos hi

theorem localCollection_law_tendsto (ν : ProbabilityMeasure LoopCollection)
    (hν : ∀ᵐ Γ ∂(ν : Measure LoopCollection), PlaneSupported Γ) :
    Tendsto (fun n : ℕ => ν.map (localCollection (S43.disk ((n : ℝ) + 1))))
      atTop (𝓝 ν) := by
  have ht := tendstoInDistribution_of_ae_tendsto
    (μ' := (ν : Measure LoopCollection))
    (fun n : ℕ => (measurable_localCollection (U := S43.disk ((n : ℝ) + 1))
      (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)).aemeasurable)
    measurable_id.aemeasurable (hν.mono fun _ hΓ => localCollection_tendsto hΓ)
  have ht' := ht.tendsto
  change Tendsto (fun n : ℕ => ν.map (localCollection (S43.disk ((n : ℝ) + 1))))
    atTop (𝓝 (ν.map id)) at ht'
  have hi : ν.map id = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  rwa [hi] at ht'

/-- A small exceptional set and a distance bound on its complement give a
bound for the laws. No measurability of the exceptional set is needed. -/
theorem levyProkhorov_map_le_of_error {Ω X : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] {f g : Ω → X}
    (hf : Measurable f) (hg : Measurable g) {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : P {x | δ < dist (f x) (g x)} ≤ ENNReal.ofReal δ) :
    levyProkhorovDist (P.map f) (P.map g) ≤ δ := by
  apply levyProkhorovDist_le_of_forall_le _ _ hδ
  intro ε B hε hB
  rw [Measure.map_apply hf hB,
    Measure.map_apply hg Metric.isOpen_thickening.measurableSet]
  calc
    P (f ⁻¹' B) ≤ P (g ⁻¹' Metric.thickening ε B ∪
        {x | δ < dist (f x) (g x)}) := by
      apply measure_mono
      intro x hx
      by_cases hd : δ < dist (f x) (g x)
      · exact Or.inr hd
      · exact Or.inl (Metric.mem_thickening_iff.2
          ⟨f x, hx, by simpa only [dist_comm] using (le_of_not_gt hd).trans_lt hε⟩)
    _ ≤ P (g ⁻¹' Metric.thickening ε B) + P {x | δ < dist (f x) (g x)} :=
      measure_union_le _ _
    _ ≤ P (g ⁻¹' Metric.thickening ε B) + ENNReal.ofReal ε :=
      add_le_add_right (hb.trans (ENNReal.ofReal_le_ofReal hε.le)) _

theorem local_law_distance_le (r : ℝ) {μ ν : ProbabilityMeasure LoopCollection}
    (P : ProbabilityMeasure (LoopCollection × LoopCollection))
    (h₁ : (P : Measure (LoopCollection × LoopCollection)).map Prod.fst =
      (μ : Measure LoopCollection))
    (h₂ : (P : Measure (LoopCollection × LoopCollection)).map Prod.snd =
      (ν : Measure LoopCollection))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hb : (P : Measure (LoopCollection × LoopCollection)) {p | ∃ a : NonconstantLoop,
      a.val.trace ⊆ S43.disk r ∧ p.1.multiplicity a ≠ p.2.multiplicity a} ≤
        ENNReal.ofReal ε) :
    levyProkhorovDist (μ.map (localCollection (S43.disk r)) : Measure LoopCollection)
      (ν.map (localCollection (S43.disk r)) : Measure LoopCollection) ≤ ε := by
  have hm := measurable_localCollection (U := S43.disk r)
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
  have hb' : (P : Measure (LoopCollection × LoopCollection))
      {p | ε < dist (localCollection (S43.disk r) p.1)
        (localCollection (S43.disk r) p.2)} ≤ ENNReal.ofReal ε := by
    apply le_trans (measure_mono ?_) hb
    intro p hp
    apply (localCollection_ne_iff _ _ _).1
    intro hn
    change ε < dist (localCollection (S43.disk r) p.1)
      (localCollection (S43.disk r) p.2) at hp
    rw [hn, dist_self] at hp
    exact (not_lt_of_ge hε) hp
  have he := levyProkhorov_map_le_of_error (P : Measure _)
    (hm.comp measurable_fst) (hm.comp measurable_snd) hε hb'
  rw [← Measure.map_map hm measurable_fst, ← Measure.map_map hm measurable_snd,
    h₁, h₂] at he
  exact he

#print axioms localCollection_law_tendsto
#print axioms local_law_distance_le

end CriticalFK.P38

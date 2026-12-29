import CriticalFK.P706Plan
import CriticalFK.P39Surrounding
import CriticalFK.P65Affine

/-! P871: a law of loop collections which is kept by dilations and in which some disk around zero is enclosed
almost surely encloses every fixed ball around zero almost surely. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P871
open S10
open ST3 (LoopCollection Loop Occurrence occurrenceLoop mapCollection)
open P706 (Encloses)

/-- The enclosure condition for one loop. -/
def Good (r : ℝ) (a : Loop) : Prop :=
  pole ∉ closure (connectedComponentIn a.traceᶜ (pt 0)) ∧
    pt '' closedBall (0 : ℂ) r ⊆ connectedComponentIn a.traceᶜ (pt 0)

/-- The component of zero in the plane. -/
abbrev Comp (a : Loop) : Set ℂ := connectedComponentIn (P39.planeTrace a)ᶜ 0

theorem comp_subset {a : Loop} (h0 : pt 0 ∈ a.traceᶜ) :
    pt '' Comp a ⊆ connectedComponentIn a.traceᶜ (pt 0) := by
  refine (isPreconnected_connectedComponentIn.image _
    OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
    ⟨0, mem_connectedComponentIn h0, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (connectedComponentIn_subset _ _ hz : z ∈ (P39.planeTrace a)ᶜ)

/-- The plane component has all its limit points off the trace. -/
theorem comp_closed {a : Loop} {z : ℂ} (hz : z ∈ closure (Comp a))
    (hn : z ∈ (P39.planeTrace a)ᶜ) : z ∈ Comp a := by
  have ho : IsOpen (connectedComponentIn (P39.planeTrace a)ᶜ z) :=
    (P39.complementWindow a).isOpen.connectedComponentIn
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ ho (mem_connectedComponentIn hn)
  have h : Comp a = connectedComponentIn (P39.planeTrace a)ᶜ z :=
    (connectedComponentIn_eq hw').trans (connectedComponentIn_eq hw).symm
  rw [h]
  exact mem_connectedComponentIn hn

/-- The condition read in the plane. -/
theorem good_iff {r : ℝ} (hr : 0 ≤ r) (a : Loop) :
    Good r a ↔ Bornology.IsBounded (Comp a) ∧ closedBall (0 : ℂ) r ⊆ Comp a := by
  constructor
  · rintro ⟨hp, hi⟩
    have h0 : pt 0 ∈ a.traceᶜ :=
      connectedComponentIn_subset _ _ (hi ⟨0, mem_closedBall_self hr, rfl⟩)
    have hcomp := ((OnePoint.isOpen_iff_of_mem (X := ℂ) hp).1
      isClosed_closure.isOpen_compl).2
    refine ⟨hcomp.isBounded.subset fun z hz => ?_, ?_⟩
    · have := subset_closure (comp_subset h0 ⟨z, hz, rfl⟩)
      exact fun hn => hn this
    · let C := connectedComponentIn a.traceᶜ (pt 0)
      have hC : pt '' (pt ⁻¹' C) = C := by
        refine image_preimage_eq_of_subset fun x hx => ?_
        induction x using OnePoint.rec with
        | infty => exact (hp (subset_closure hx)).elim
        | coe z => exact ⟨z, rfl⟩
      have hpre : IsPreconnected (pt ⁻¹' C) := by
        rw [← (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.isPreconnected_image]
        change IsPreconnected (pt '' (pt ⁻¹' C))
        rw [hC]
        exact isPreconnected_connectedComponentIn
      have hsub : pt ⁻¹' C ⊆ Comp a :=
        hpre.subset_connectedComponentIn (mem_connectedComponentIn h0)
          fun z hz => (connectedComponentIn_subset _ _ (show pt z ∈ C from hz) : pt z ∈ a.traceᶜ)
      exact (image_subset_iff.1 hi).trans hsub
  · rintro ⟨hb, hi⟩
    have h0' : (0 : ℂ) ∈ Comp a := hi (mem_closedBall_self hr)
    have h0 : pt 0 ∈ a.traceᶜ := (connectedComponentIn_subset _ _ h0' : (0 : ℂ) ∈ (P39.planeTrace a)ᶜ)
    let K : Set Sph := pt '' closure (Comp a)
    have hKc : IsClosed K := (hb.isCompact_closure.image OnePoint.continuous_coe).isClosed
    have hIo : IsOpen (pt '' Comp a) :=
      OnePoint.isOpenMap_coe _ (P39.complementWindow a).isOpen.connectedComponentIn
    have hd : Disjoint (pt '' Comp a) Kᶜ :=
      disjoint_left.2 fun x hx hn => hn (image_mono subset_closure hx)
    have hsub : connectedComponentIn a.traceᶜ (pt 0) ⊆ pt '' Comp a ∪ Kᶜ := by
      intro x hx
      by_cases hk : x ∈ K
      · obtain ⟨z, hz, rfl⟩ := hk
        exact Or.inl ⟨z, comp_closed hz (connectedComponentIn_subset _ _ hx : pt z ∈ a.traceᶜ), rfl⟩
      · exact Or.inr hk
    have hC : connectedComponentIn a.traceᶜ (pt 0) ⊆ K := by
      rcases IsPreconnected.subset_or_subset hIo hKc.isOpen_compl hd hsub
        isPreconnected_connectedComponentIn with h | h
      · exact h.trans (image_mono subset_closure)
      · exact (h (mem_connectedComponentIn h0) ⟨0, subset_closure h0', rfl⟩).elim
    refine ⟨fun hp => ?_, (image_mono hi).trans (comp_subset h0)⟩
    obtain ⟨z, _, hz⟩ := closure_minimal hC hKc hp
    exact OnePoint.coe_ne_infty z hz

theorem measurable_comp (z : ℂ) : Measurable fun a : Loop => P39.componentWindow a z := by
  have h := P39.component_measurable.comp (measurable_id.prodMk (measurable_const (a := z)))
  exact h

theorem measurableSet_windows (r : ℝ) : MeasurableSet
    {U : Window | Bornology.IsBounded (points U) ∧ closedBall (0 : ℂ) r ⊆ points U} :=
  P39.window_bounded_measurable.inter (MoT.S05M2.meas_sub (isCompact_closedBall 0 r))

theorem points_comp (a : Loop) : points (P39.componentWindow a 0) = Comp a := rfl

theorem measurableSet_good {r : ℝ} (hr : 0 ≤ r) : MeasurableSet {a : Loop | Good r a} := by
  have h := measurable_comp 0 (measurableSet_windows r)
  have he : {a : Loop | Good r a} = (fun a : Loop => P39.componentWindow a 0) ⁻¹'
      {U : Window | Bornology.IsBounded (points U) ∧ closedBall (0 : ℂ) r ⊆ points U} :=
    ext fun a => good_iff hr a
  rw [he]
  exact h

/-- Enclosure is a Borel event: the number of good loops is not zero. -/
theorem measurableSet_encloses {r : ℝ} (hr : 0 ≤ r) :
    MeasurableSet {Γ : LoopCollection | Encloses Γ r} := by
  have hf : Measurable ({a : Loop | Good r a}.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_good hr)
  have he : {Γ : LoopCollection | Encloses Γ r} =
      {Γ | ST3.loopSum Γ ({a : Loop | Good r a}.indicator (fun _ => (1 : ℝ≥0∞))) = 0}ᶜ := by
    ext Γ
    simp only [mem_compl_iff, mem_ofPred_eq, ST3.loopSum, ENNReal.tsum_eq_zero, not_forall]
    refine exists_congr fun i => ?_
    change Good r (occurrenceLoop i) ↔ _
    by_cases h : Good r (occurrenceLoop i) <;> simp [indicator, h]
  rw [he]
  exact (ST3.loopSum_measurable _ hf (measurableSet_singleton 0)).compl

theorem encloses_mono {Γ : LoopCollection} {r s : ℝ} (h : r ≤ s) (hs : Encloses Γ s) :
    Encloses Γ r := by
  obtain ⟨i, hp, hi⟩ := hs
  exact ⟨i, hp, (image_mono (closedBall_subset_closedBall h)).trans hi⟩

/-- The dilation of the sphere. -/
def dil (s : ℝ) (hs : 0 < s) : ST3.Sphere ≃ₜ ST3.Sphere :=
  P65.affineMap (s : ℂ) 0 (by exact_mod_cast hs.ne')

theorem dil_pt (s : ℝ) (hs : 0 < s) (z : ℂ) : dil s hs (pt z) = pt (s * z) := by
  have h := P65.affineMap_pt (s : ℂ) 0 (by exact_mod_cast hs.ne') z
  rw [add_zero] at h
  exact h

theorem dil_pole (s : ℝ) (hs : 0 < s) : dil s hs pole = pole := by
  obtain ⟨x, hx⟩ := (dil s hs).surjective pole
  induction x using OnePoint.rec with
  | infty => exact hx
  | coe z => exact (OnePoint.coe_ne_infty _ ((dil_pt s hs z).symm.trans hx)).elim

theorem encloses_dil {Γ : LoopCollection} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s)
    (h : Encloses Γ r) : Encloses (mapCollection (dil s hs) Γ) (s * r) := by
  obtain ⟨i, hp, hi⟩ := h
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (dil s hs) Γ
  have h0 : pt 0 ∈ (occurrenceLoop i).traceᶜ :=
    connectedComponentIn_subset _ _ (hi ⟨0, mem_closedBall_self hr, rfl⟩)
  have hz : dil s hs (pt 0) = pt 0 := by rw [dil_pt, mul_zero]
  have hC : connectedComponentIn (occurrenceLoop (e i)).traceᶜ (pt 0) =
      dil s hs '' connectedComponentIn (occurrenceLoop i).traceᶜ (pt 0) := by
    rw [(dil s hs).image_connectedComponentIn h0, hz, he, P38.loop_map_trace,
      image_compl_eq (dil s hs).bijective]
  refine ⟨e i, ?_, ?_⟩
  · rw [hC, ← (dil s hs).image_closure]
    rintro ⟨x, hx, hxp⟩
    exact hp ((dil s hs).injective (hxp.trans (dil_pole s hs).symm) ▸ hx)
  · rw [hC]
    rintro _ ⟨z, hzr, rfl⟩
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    refine ⟨pt (z / s), hi ⟨z / s, ?_, rfl⟩, ?_⟩
    · rw [mem_closedBall_zero_iff] at hzr ⊢
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs, mul_comm]
      exact hzr
    · rw [dil_pt, mul_div_cancel₀ _ hsc]

theorem dil_law {ν : ProbabilityMeasure LoopCollection} (hM : P706.MobiusInvariant ν) (s : ℝ)
    (hs : 0 < s) : (ν : Measure LoopCollection).map (mapCollection (dil s hs)) = ν := by
  have h1 := hM s 0 0 1 (by simpa using hs.ne') (dil s hs) fun w _ => by
    rw [zero_mul, zero_add, div_one, add_zero]
    exact dil_pt s hs w
  exact congrArg (fun ν : ProbabilityMeasure LoopCollection => (ν : Measure LoopCollection)) h1

/-- Dilation compares the probabilities of enclosure at two positive radii. -/
theorem prob_le {ν : ProbabilityMeasure LoopCollection} (hM : P706.MobiusInvariant ν) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) :
    (ν : Measure LoopCollection) {Γ | Encloses Γ r} ≤
      (ν : Measure LoopCollection) {Γ | Encloses Γ t} := by
  have hs : 0 < t / r := div_pos ht hr
  conv_rhs => rw [← dil_law hM (t / r) hs]
  rw [Measure.map_apply (ST3.mapCollection_continuous _).measurable (measurableSet_encloses ht.le)]
  refine measure_mono fun Γ hΓ => ?_
  have h := encloses_dil hr.le hs hΓ
  rwa [div_mul_cancel₀ _ hr.ne'] at h

theorem all_radii {ν : ProbabilityMeasure LoopCollection} (hM : P706.MobiusInvariant ν)
    (h : ∀ᵐ Γ ∂(ν : Measure LoopCollection), ∃ δ > (0 : ℝ), Encloses Γ δ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), Encloses Γ t := by
  let A : ℕ → Set LoopCollection := fun n => {Γ | Encloses Γ (1 / ((n : ℝ) + 1))}
  have hA : Monotone A := fun n k hnk Γ hΓ =>
    encloses_mono (one_div_le_one_div_of_le (by positivity) (by gcongr)) hΓ
  have hU : (ν : Measure LoopCollection) (⋃ n, A n) = 1 := by
    rw [← measure_univ (μ := (ν : Measure LoopCollection))]
    refine measure_congr (eventuallyEqSet_univ.2 ?_)
    filter_upwards [h] with Γ hΓ
    obtain ⟨δ, hδ, hE⟩ := hΓ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact mem_iUnion.2 ⟨n, encloses_mono hn.le hE⟩
  have h1 : (1 : ℝ≥0∞) ≤ (ν : Measure LoopCollection) {Γ | Encloses Γ t} := by
    rw [← hU, hA.measure_iUnion]
    exact iSup_le fun n => prob_le hM (by positivity) ht
  exact (mem_ae_iff_prob_eq_one (measurableSet_encloses ht.le)).2 (le_antisymm prob_le_one h1)

theorem Gap4_of : CriticalFK.P706.Gap4 := by
  intro ν hM h m
  filter_upwards [all_radii hM h (t := (m : ℝ) + 1) (by positivity)] with Γ hΓ
  exact encloses_mono (by linarith) hΓ

#check (Gap4_of : CriticalFK.P706.Gap4)
#print axioms Gap4_of
end CriticalFK.P871

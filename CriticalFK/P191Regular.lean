import CriticalFK.P191Presentation
import CriticalFK.P189Length
import CriticalFK.P170Total
import CriticalFK.S02StatementsFinal

/-! Almost every marked loop of the critical sphere is simple, avoids infinity and has no area. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Classical
namespace CriticalFK.P191
open S08 S09

variable {P : Measure ST2.State} {ν : Measure ST3.LoopCollection}

/-- Almost sure properties of the unmarked sample hold for the marked one. -/
theorem marked_of_sampling {q : SphereSample → Prop} (h : ∀ᵐ y ∂P189.samplingOf P ν, q y) :
    ∀ᵐ m ∂P189.markedOf P ν, q m.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  unfold P189.markedOf
  refine P189.ae_bind P189.marking_measurable.aemeasurable (N := Prod.fst ⁻¹' N) (measurable_fst hNm)
    (fun y hy => ?_) ?_
  · by_contra hc; exact hy (hN hc)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    rw [Measure.map_apply measurable_prodMk_left (measurable_fst hNm)]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun p hp => hx hp)

/-- Almost sure properties of the loops hold for the sample. -/
theorem sampling_of_loops [SFinite P] [SFinite ν] {q : ST3.LoopCollection → Prop} (h : ∀ᵐ Γ ∂ν, q Γ) :
    ∀ᵐ y ∂P189.samplingOf P ν, q y.1.2 := by
  have h1 : ∀ᵐ x ∂P.prod ν, q x.2 := Measure.quasiMeasurePreserving_snd.ae h
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
  unfold P189.samplingOf
  refine P189.ae_bind P189.sampling_measurable.aemeasurable (N := Prod.fst ⁻¹' N) (measurable_fst hNm)
    (fun y hy => ?_) ?_
  · by_contra hc; exact hy (hN hc)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    rw [Measure.map_apply measurable_prodMk_left (measurable_fst hNm)]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun p hp => hx hp)

/-- Two sides of total area one: the loop avoids infinity and has no area. -/
theorem planar_of_twoSided {s : ST2.State} {η : ST3.Loop} {b : Bool} (h : P170.TwoSided (s, η, b)) :
    (OnePoint.infty : ST3.Sphere) ∉ η.trace ∧ (s.2 : Measure ST3.Sphere) η.trace = 0 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  simp only at h3
  have : IsProbabilityMeasure (s.2 : Measure ST3.Sphere) := inferInstance
  have ho : 0 < sideArea (s, η, true) := by cases b <;> simp_all
  have hi : 0 < sideArea (s, η, false) := by cases b <;> simp_all
  have hs : sideArea (s, η, false) + sideArea (s, η, true) = 1 := by cases b <;> simp_all
  have hp : (OnePoint.infty : ST3.Sphere) ∉ η.trace := by
    have h4 : (P170.outer η).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have : sideArea (s, η, true) = 0 := by
        change ((s.2 : Measure ST3.Sphere) (P170.outer η)).toReal = 0
        rw [hn, measure_empty, ENNReal.toReal_zero]
      linarith
    obtain ⟨y, hy⟩ := h4
    exact (P170.infty_mem_of_outer hy).2
  refine ⟨hp, ?_⟩
  have hc : IsClosed η.trace := P170.trace_isClosed η
  have hO : IsOpen (sideDomain η true) := hc.isOpen_compl.connectedComponentIn
  have e : sideDomain η false = (η.trace ∪ sideDomain η true)ᶜ := rfl
  have hd : Disjoint η.trace (sideDomain η true) :=
    disjoint_left.2 fun x hx hy => connectedComponentIn_subset _ _ hy hx
  have h5 : (s.2 : Measure ST3.Sphere) (sideDomain η false) =
      1 - ((s.2 : Measure ST3.Sphere) η.trace + (s.2 : Measure ST3.Sphere) (sideDomain η true)) := by
    rw [e, measure_compl (hc.measurableSet.union hO.measurableSet) (measure_ne_top _ _), measure_univ,
      measure_union hd hO.measurableSet]
  have h6 : (s.2 : Measure ST3.Sphere) η.trace + (s.2 : Measure ST3.Sphere) (sideDomain η true) ≤ 1 := by
    rw [← measure_union hd hO.measurableSet]; exact prob_le_one
  have h7 := congrArg ENNReal.toReal h5
  rw [ENNReal.toReal_sub_of_le h6 ENNReal.one_ne_top,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h7
  change sideArea (s, η, false) = 1 - (_ + sideArea (s, η, true)) at h7
  have h8 : ((s.2 : Measure ST3.Sphere) η.trace).toReal = 0 := by linarith
  exact (ENNReal.toReal_eq_zero_iff _).1 h8 |>.resolve_right (measure_ne_top _ _)

/-- Almost surely all loops of the marked sphere are regular. -/
theorem regular_core [SFinite P] [SFinite ν] {νd : Measure ST3.LoopCollection} [IsProbabilityMeasure νd]
    (h1 : CutIdentity 2 criticalPalmConstant P ν νd) (h2 : ∀ᵐ Γ ∂ν, Γ.IsSimpleDisjoint) :
    ∀ᵐ m ∂P189.markedOf P ν, ∀ i : ST3.Occurrence m.1.1.2, ST3.occurrenceLoop i = m.2.1 →
      RegularLoop m := by
  have hT : ∀ᵐ x ∂decoratedLoopPalm P ν, P170.TwoSided (forgetPalm x) := by
    by_cases h0 : decoratedLoopPalm P ν = 0
    · rw [h0]; simp
    · have := (P170.cut_law (by rw [P189.shape_two]; exact one_pos) h1 h0).2
      rw [P170.loopPalm_eq] at this
      exact ae_of_ae_map P170.measurable_forget.aemeasurable this
  let G : ST2.State × ST3.Loop → Prop := fun q =>
    (OnePoint.infty : ST3.Sphere) ∉ q.2.trace ∧ (q.1.2 : Measure ST3.Sphere) q.2.trace = 0
  have h3 : ∀ᵐ x ∂decoratedLoopPalm P ν, G (P189.forget x) :=
    hT.mono fun x hx => planar_of_twoSided (s := x.1) (η := x.2.2.1) (b := x.2.2.2) hx
  have h4 := marked_of_sampling (P189.all_loops (G := G) h3)
  have h5 := marked_of_sampling (P := P) (sampling_of_loops (P := P) h2)
  refine (h4.and h5).mono fun m hm i hi => ?_
  have h6 : G (m.1.1.1, ST3.occurrenceLoop i) := hm.1 i
  have h7 : (ST3.occurrenceLoop i).IsSimple := hm.2.1 i
  rw [hi] at h6 h7
  exact ⟨h7, h6.1, h6.2⟩

theorem regular_ae (h1 : CriticalFK.S08.P5_9) (h2 : CriticalFK.S02.CLE4SphereLaw) :
    ∀ᵐ m ∂sphereMarkedLaw, ∀ i : ST3.Occurrence m.1.1.2, ST3.occurrenceLoop i = m.2.1 →
      RegularLoop m := regular_core h1.1 h2.2.2.2.1

#print axioms regular_ae
end CriticalFK.P191

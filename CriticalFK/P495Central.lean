import CriticalFK.P495Regular

/-! P495: central-loop regularity on the actual record space. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S08 S09 ST3

theorem palm_is_loop {P : Measure ST2.State} {ν : Measure LoopCollection} :
    ∀ᵐ z ∂decoratedLoopPalm P ν, ∃ i : Occurrence z.2.1,
      occurrenceLoop i = z.2.2.1 := by
  have : PolishSpace Loop := loop_polish
  let κ : Kernel (LoopCollection × Loop) Loop :=
    P170.countingKernel.comap Prod.fst measurable_fst
  have hT : MeasurableSet {q : (LoopCollection × Loop) × Loop | q.2 = q.1.2} :=
    measurableSet_eq_fun measurable_snd measurable_fst.snd
  have hm : Measurable (fun z : LoopCollection × Loop => κ z {η | η = z.2}) :=
    Kernel.measurable_kernel_prodMk_left hT
  let N : Set DecoratedPalmPoint := {z | κ (z.2.1, z.2.2.1) {η | η = z.2.2.1} = 0}
  have hN : MeasurableSet N :=
    (hm.comp (show Measurable (fun z : DecoratedPalmPoint => (z.2.1, z.2.2.1))
      by fun_prop)) (measurableSet_singleton 0)
  have hz (Γ : LoopCollection) (i : Occurrence Γ) :
      loopCounting Γ {η | η = occurrenceLoop i} ≠ 0 := by
    intro h0
    have h1 : ∀ᵐ η ∂loopCounting Γ, η ≠ occurrenceLoop i := by
      rw [ae_iff]; simpa using h0
    exact P189.ae_counting.1 h1 i rfl
  unfold decoratedLoopPalm
  refine P189.ae_bind P170.decorated_measurable.aemeasurable hN
    (fun z hz' => ?_) (ae_of_all _ fun y => ?_)
  · by_contra hc
    push Not at hc
    apply hz'
    have h1 : ∀ᵐ η ∂loopCounting z.2.1, η ≠ z.2.2.1 := P189.ae_counting.2 hc
    rw [ae_iff] at h1
    simp only [ne_eq, not_not] at h1
    exact h1
  · rw [Measure.map_apply (by fun_prop) hN]
    have h1 : ∀ᵐ p ∂(loopCounting y.2).prod fairSide,
        loopCounting y.2 {η | η = p.1} ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae
        ((P189.ae_counting (p := fun ζ => loopCounting y.2 {η | η = ζ} ≠ 0)).2 (hz y.2))
    rw [ae_iff] at h1
    simp only [ne_eq, not_not] at h1
    exact h1

theorem palm_two_sided (hcut : CriticalFK.S08.P5_9) :
    ∀ᵐ z ∂criticalDecoratedPalm, P170.TwoSided (forgetPalm z) := by
  by_cases h0 : criticalDecoratedPalm = 0
  · rw [h0]; simp
  · have h := (P170.cut_law (by rw [P189.shape_two]; exact one_pos) hcut.1 h0).2
    rw [P170.loopPalm_eq] at h
    exact ae_of_ae_map P170.measurable_forget.aemeasurable h

theorem record_central_regular (hcut : CriticalFK.S08.P5_9)
    (hSphere : CriticalFK.S02.CLE4SphereLaw) {J : Measure CutRecord}
    (hJ : J.map Prod.fst = criticalDecoratedPalm) :
    ∀ᵐ r ∂J,
      (∃ i : Occurrence r.1.2.1, occurrenceLoop i = r.1.2.2.1) ∧
      r.1.2.2.1.IsSimple ∧ OnePoint.infty ∉ r.1.2.2.1.trace ∧
      (r.1.1.2 : Measure Sphere) r.1.2.2.1.trace = 0 := by
  have hp₀ : ∀ᵐ z ∂criticalDecoratedPalm, ∃ i : Occurrence z.2.1,
      occurrenceLoop i = z.2.2.1 := palm_is_loop
  have hp : ∀ᵐ r ∂J, ∃ i : Occurrence r.1.2.1, occurrenceLoop i = r.1.2.2.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hJ ▸ hp₀)
  have ht : ∀ᵐ r ∂J, P170.TwoSided (forgetPalm r.1) :=
    ae_of_ae_map measurable_fst.aemeasurable (hJ ▸ palm_two_sided hcut)
  filter_upwards [hp, ht, record_sphere_regular hSphere hJ] with r hp ht hs
  obtain ⟨i, hi⟩ := hp
  exact ⟨⟨i, hi⟩, hi ▸ hs.1 i, P191.planar_of_twoSided ht⟩

#print axioms palm_is_loop
#print axioms record_central_regular
end CriticalFK.P495

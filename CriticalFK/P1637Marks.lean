import CriticalFK.P1637Kernel
import CriticalFK.P1637Frame

/-! P1637: the marks of the new embedding are free. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1637
open I01

variable {Y X S : Type} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace S] [StandardBorelSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace EmbeddedPart] [Nonempty (Y × EmbeddedPart)]

/-- **The marks of the new E are free, given everything which is read from y.** -/
theorem twin_marks (μ : Measure Y) [IsProbabilityMeasure μ] (L : Kernel Y EmbeddedPart) [IsMarkovKernel L] {t : Y → X}
    (ht : Measurable t) (h : ∀ᵐ y ∂μ, FreeMarks (L y)) {n : Y → S} (hn : Measurable n) :
    FreeMarksGiven (twin μ L ht) (fun s => n s.1) fun s => s.2.2 := by
  intro C A B hC hA hB
  have hAm := erase_measurable hA
  have hs : MeasurableSet {E | erase E ∈ A ∧ marksOf E ∈ B} := hAm.inter (marksOf_measurable hB)
  let f : EmbeddedPart → ℝ≥0∞ := {E | erase E ∈ A ∧ marksOf E ∈ B}.indicator 1
  let g : EmbeddedPart → ℝ≥0∞ := (erase ⁻¹' A).indicator fun E => ST2.threeAreaMarks (areaOf E) B
  have hf : Measurable f := measurable_one.indicator hs
  have hg : Measurable g := (marks_measurable hB).indicator hAm
  have h1 := fresh_mean μ L ht hf hg (h.mono fun y hy => by
    simp only [f, g]
    rw [lintegral_indicator_one hs, lintegral_indicator hAm]
    exact hy A B hA hB)
  have hr : Measurable fun s : Y × (Y × EmbeddedPart) => (s.1,s.2.2) := measurable_fst.prodMk measurable_snd.snd
  have key : ∀ {k : EmbeddedPart → ℝ≥0∞}, Measurable k →
      ∫⁻ s, (n ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) s.1 * k s.2.2 ∂twin μ L ht =
        ∫⁻ y, (n ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) y * ∫⁻ e, k e ∂fresh μ L t (t y) ∂μ := fun {k} hk => by
    have h2 : Measurable fun v : Y × EmbeddedPart => (n ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) v.1 * k v.2 :=
      ((measurable_const.indicator (hn hC)).comp measurable_fst).mul (hk.comp measurable_snd)
    have h3 := congrArg (fun ν => ∫⁻ v, (n ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) v.1 * k v.2 ∂ν) (twin_draw μ L ht)
    rw [lintegral_map h2 hr, Measure.lintegral_compProd h2] at h3
    refine h3.trans (lintegral_congr fun y => ?_)
    dsimp only; rw [lintegral_const_mul _ hk, Kernel.comap_apply]
  have hCA : MeasurableSet {s : Y × (Y × EmbeddedPart) | n s.1 ∈ C ∧ erase s.2.2 ∈ A} :=
    (hn.comp measurable_fst hC).inter (hAm.preimage measurable_snd.snd)
  have hCAB : MeasurableSet {s : Y × (Y × EmbeddedPart) | n s.1 ∈ C ∧ erase s.2.2 ∈ A ∧ marksOf s.2.2 ∈ B} :=
    (hn.comp measurable_fst hC).inter (hs.preimage measurable_snd.snd)
  have e1 : (twin μ L ht) {s | n s.1 ∈ C ∧ erase s.2.2 ∈ A ∧ marksOf s.2.2 ∈ B} =
      ∫⁻ s, (n ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) s.1 * f s.2.2 ∂twin μ L ht := by
    rw [← lintegral_indicator_one hCAB]
    refine lintegral_congr fun s => ?_
    by_cases a1 : n s.1 ∈ C <;> by_cases a2 : erase s.2.2 ∈ A <;> by_cases a3 : marksOf s.2.2 ∈ B <;>
      simp [f, indicator, a1, a2, a3]
  have e2 : ∫⁻ s in {s | n s.1 ∈ C ∧ erase s.2.2 ∈ A}, ST2.threeAreaMarks (areaOf s.2.2) B ∂twin μ L ht =
      ∫⁻ s, (n ⁻¹' C).indicator (fun _ => (1 : ℝ≥0∞)) s.1 * g s.2.2 ∂twin μ L ht := by
    rw [← lintegral_indicator hCA]
    refine lintegral_congr fun s => ?_
    by_cases a1 : n s.1 ∈ C <;> by_cases a2 : erase s.2.2 ∈ A <;> simp [g, indicator, a1, a2]
  rw [e1, e2, key hf, key hg]
  exact lintegral_congr_ae (h1.mono fun y hy => by simp only [hy])

end CriticalFK.P1637
#print axioms CriticalFK.P1637.twin_marks

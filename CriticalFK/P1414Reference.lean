import CriticalFK.P1414Laws
import CriticalFK.P372
import CriticalFK.P368Length
import CriticalFK.I01StatementsOrdinary

/-! Reference circuits have a cutoff uniform over all ordinary extractions. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1414
open I01 P372

/-- An existential curve event is universally measurable, not asserted Borel. -/
theorem nullMeasurable_refBound {O : Window} (μ : Measure (P02.Distance O))
    [IsFiniteMeasure μ] (z : ℂ) (q : Radii) (M : ℝ) :
    NullMeasurableSet {d : P02.Distance O | RefBound z q d M} μ := by
  let : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  let : PolishSpace (P02.Distance O) := LQGMetric.polishSpace_continuousMap _ _
  let B : Set (P02.Distance O × (ℕ → C(unitInterval, O))) :=
    {v | (∀ i < 8, S17.StrictlyFollows (piece O z q i) (v.2 i)) ∧
      2 * ∑ i ∈ Finset.range 8, P02.curveLength v.1 (v.2 i) ≤ ENNReal.ofReal M}
  have he (i : ℕ) : Measurable
      (fun v : P02.Distance O × (ℕ → C(unitInterval, O)) => v.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hlength (i : ℕ) : Measurable
      (fun v : P02.Distance O × (ℕ → C(unitInterval, O)) => P02.curveLength v.1 (v.2 i)) := by
    have hpair : Measurable (fun v : P02.Distance O × (ℕ → C(unitInterval, O)) =>
        (v.1, v.2 i)) := measurable_fst.prodMk (he i)
    have h := (P368.length_measurable (O := O)).comp hpair
    dsimp only [Function.comp_def] at h
    exact h
  have hp : MeasurableSet {v : P02.Distance O × (ℕ → C(unitInterval, O)) |
      ∀ i < 8, S17.StrictlyFollows (piece O z q i) (v.2 i)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    exact (he i) (P368.isOpen_strictly (piece O z q i)).measurableSet
  have hl : Measurable fun v : P02.Distance O × (ℕ → C(unitInterval, O)) =>
      2 * ∑ i ∈ Finset.range 8, P02.curveLength v.1 (v.2 i) := by
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    exact hlength i
  have hm : MeasurableSet B := hp.inter (measurableSet_le hl measurable_const)
  have h := P368.null_projection μ hm
  convert h using 1
  ext d
  simp only [RefBound, B, mem_ofPred_eq, mem_image, Prod.exists, exists_and_right,
    exists_eq_right]

/-- A common metric law gives equal probabilities even for the curve-existence event. -/
theorem reference_law_family (hcomp : OrdinarySurfaceCompanion)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
    (x : ∀ n, OrdinaryData (Ω n)) (hx : ∀ n, IsOrdinaryExtraction (x n))
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (q : Radii) (M : ℝ) (n : ℕ) :
    (x n).law {ω | RefBound prototypeShell.center q ((x n).metric ξ D ω) M} =
      (x 0).law {ω | RefBound prototypeShell.center q ((x 0).metric ξ D ω) M} := by
  have hm (e : ℕ) := metric_measurable (hx e) ξ D hD
  have hp (e : ℕ) : IsProbabilityMeasure (x e).law := (hx e).2.1
  letI (e : ℕ) : IsProbabilityMeasure (x e).law := hp e
  have he (e : ℕ) := Measure.map_apply₀ (hm e).aemeasurable
    (nullMeasurable_refBound ((x e).law.map ((x e).metric ξ D))
      prototypeShell.center q M)
  exact (he n).symm.trans ((congrArg
    (fun μ : Measure (P02.Distance prototypeChart.1) =>
      μ {d | RefBound prototypeShell.center q d M})
    (metric_law_family hcomp Ω x hx ξ D hD n)).trans (he 0))

/-- The cutoff is selected before the probability space and the extraction. -/
theorem uniform_reference (hcomp : OrdinarySurfaceCompanion)
    (hin : OrdinaryExtractionInput) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D) (q : Radii)
    (_ha : Real.exp q.a = shellGeometry.inner * prototypeShell.radius)
    (hb : Real.exp q.b = shellGeometry.outer * prototypeShell.radius)
    {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
      1 - x.val.law {ω | RefBound prototypeShell.center q (x.val.metric ξ D ω) M} ≤
        ENNReal.ofReal η := by
  suffices h : ∃ n : ℕ, ∀ (Ω : Type) [MeasurableSpace Ω] (x : OrdinaryExtractions Ω),
      1 - x.val.law {ω | RefBound prototypeShell.center q (x.val.metric ξ D ω)
        ((n : ℝ) + 1)} ≤ ENNReal.ofReal η by
    obtain ⟨n, hn⟩ := h
    exact ⟨n + 1, by positivity, hn⟩
  by_contra h
  push Not at h
  choose Ω ms z hz using h
  letI : ∀ n, MeasurableSpace (Ω n) := ms
  let x : ∀ n, OrdinaryData (Ω n) := fun n => (z n).val
  have hx : ∀ n, IsOrdinaryExtraction (x n) := fun n => (z n).property.1
  letI : IsProbabilityMeasure (x 0).law := (hx 0).2.1
  obtain ⟨α, p, a, b, -, -, -, -, -, hi⟩ := hin ξ D hD
  have hi0 := hi (Ω 0) (z 0)
  have hband := hi0.2.2.1
  have hO : ∀ w, Real.exp q.a < dist w prototypeShell.center →
      dist w prototypeShell.center < Real.exp q.b → w ∈ (prototypeChart.1 : Set ℂ) := by
    intro w _ hw
    apply hband.2.2.2
    apply Metric.mem_closedBall.2
    rw [hb] at hw
    exact hw.le.trans (mul_le_mul_of_nonneg_right hband.1.2.2.2.1.le hband.2.1.le)
  obtain ⟨N, hN⟩ := exists_large (μ := (x 0).law)
    (A := fun n : ℕ => {ω | RefBound prototypeShell.center q
      ((x 0).metric ξ D ω) ((n : ℝ) + 1)})
    (fun m n hmn ω hω => hω.mono (by have hm : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith))
    (by filter_upwards [hi0.2.2.2.2.1] with ω hω
        obtain ⟨n, hn⟩ := exists_refBound hω.1 hO
        exact ⟨n, hn.mono (by linarith)⟩) hη
  have he := reference_law_family hcomp Ω x hx ξ D hD q ((N : ℝ) + 1) N
  have hf := hz N
  change ENNReal.ofReal η < 1 - (x N).law _ at hf
  rw [he] at hf
  exact (not_lt_of_ge hN) hf

end CriticalFK.P1414

import CriticalFK.P1911Picture
import CriticalFK.P1919Law
import CriticalFK.P539Positive

/-! P1911: **the almost sure facts on the sphere, in almost every frame** (`nice_moved`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)
open S08 S09 I01 P539
open P1699 (Marks PalmGood)

/-- What is used of a typical sphere with loops and a marked loop. -/
structure Nice (ℓ : ST2.State × Loop → ℝ) (d : DecoratedPalmPoint) : Prop where
  loops : d.2.1.IsSimpleDisjoint
  plane : ∀ i : Occurrence d.2.1, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace
  null : ∀ i : Occurrence d.2.1, (d.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0
  atoms : ∀ q : ST3.Sphere, (d.1.2 : Measure ST3.Sphere) {q} = 0
  sides : ∀ (i : Occurrence d.2.1) b, 0 < (d.1.2 : Measure ST3.Sphere) (sideDomain (occurrenceLoop i) b)
  length : ∀ i : Occurrence d.2.1, 0 < ℓ (d.1, occurrenceLoop i) ∧ ℓ (d.1, occurrenceLoop i) = intrinsicLength d.1 (occurrenceLoop i)
  marked : ∃ i : Occurrence d.2.1, occurrenceLoop i = d.2.2.1

variable {ℓ : ST2.State × Loop → ℝ}

theorem nice_ae (h9 : S08.P5_9) (hC : S02.CLE4SphereLaw) (hℓ : P1758.IsLength ℓ)
    (hp : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, 0 < ℓ (T.1, occurrenceLoop i)) : ∀ᵐ d ∂criticalDecoratedPalm, Nice ℓ d := by
  have h1 : ∀ᵐ T ∂P701.sphereLoops, T.2.IsSimpleDisjoint ∧ (∀ i : Occurrence T.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧
      (T.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0 ∧ ∀ b, 0 < (T.1.2 : Measure ST3.Sphere) (sideDomain (occurrenceLoop i) b)) ∧
      (∀ q : ST3.Sphere, (T.1.2 : Measure ST3.Sphere) {q} = 0) ∧
      ∀ i : Occurrence T.2, 0 < ℓ (T.1, occurrenceLoop i) ∧ ℓ (T.1, occurrenceLoop i) = intrinsicLength T.1 (occurrenceLoop i) := by
    have a1 : ∀ᵐ T ∂P701.sphereLoops, T.2.IsSimpleDisjoint := Measure.quasiMeasurePreserving_snd.ae hC.2.2.2.1
    have a2 : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧
      (T.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0 ∧ ∀ b, 0 < (T.1.2 : Measure ST3.Sphere) (sideDomain (occurrenceLoop i) b) :=
      P705.base_of_sample (p := fun T => ∀ i : Occurrence T.2, (OnePoint.infty : ST3.Sphere) ∉ (occurrenceLoop i).trace ∧
        (T.1.2 : Measure ST3.Sphere) (occurrenceLoop i).trace = 0 ∧ ∀ b, 0 < (T.1.2 : Measure ST3.Sphere) (sideDomain (occurrenceLoop i) b))
        ((P192.loops_two_sided h9).mono fun y hy i => P192.two_sided_facts (hy i))
    have a3 : ∀ᵐ T ∂P701.sphereLoops, ∀ q : ST3.Sphere, (T.1.2 : Measure ST3.Sphere) {q} = 0 :=
      Measure.quasiMeasurePreserving_fst.ae (P54.no_atoms_of_resampling P513.resampling)
    filter_upwards [a1, a2, a3, hp, hℓ.eq] with T b1 b2 b3 b4 b5
    exact ⟨b1, b2, b3, fun i => ⟨b4 i, (b5 i).symm ▸ rfl⟩⟩
  filter_upwards [P1699.palm_base (P := (ST2.Pcrit : Measure ST2.State)) (ν := (ST3.cle4Law : Measure LoopCollection)) h1,
    P495.palm_is_loop (P := (ST2.Pcrit : Measure ST2.State)) (ν := (ST3.cle4Law : Measure LoopCollection))] with d ⟨b1, b2, b3, b4⟩ b5
  exact ⟨b1, fun i => (b2 i).1, fun i => (b2 i).2.1, b3, fun i => (b2 i).2.2, b4, b5⟩

/-- **A property of the Palm sphere holds in almost every frame.** -/
theorem moved_ae (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) {q : DecoratedPalmPoint → Prop} (h : ∀ᵐ d ∂criticalDecoratedPalm, q d) :
    ∀ᵐ d ∂criticalDecoratedPalm, ∀ᵐ p ∂P782.palmMarks d, q (P623.movedPalm d p) := by
  obtain ⟨J, sJ, j₁, -, -, hJ, -⟩ := P1699.records h9 hL hC
  obtain ⟨N, hN, mN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have mQ : MeasurableSet {d : DecoratedPalmPoint | P782.palmMarks d {p | P623.movedPalm d p ∈ N} = 0} := by
    have m1 : MeasurableSet {v : DecoratedPalmPoint × Marks | P623.movedPalm v.1 v.2 ∈ N} := P782.measurable_movedPalm mN
    exact (Kernel.measurable_kernel_prodMk_left (κ := P782.palmMarks) m1) (measurableSet_singleton 0)
  have h1 : ∀ᵐ x ∂J ⊗ₘ P1699.freeMarks, P623.movedPalm x.1.1 x.2 ∉ N := by
    have m2 : Measurable fun x : CutRecord × Marks => P623.movedPalm x.1.1 x.2 := P782.measurable_movedPalm.comp (measurable_fst.fst.prodMk measurable_snd)
    have h2 := measure_eq_zero_iff_ae_notMem.1 hN0
    rw [← hJ] at h2
    exact ae_of_ae_map m2.aemeasurable h2
  have h3 := Measure.ae_ae_of_ae_compProd h1
  have h4 : ∀ᵐ d ∂criticalDecoratedPalm, P782.palmMarks d {p | P623.movedPalm d p ∈ N} = 0 := by
    rw [← j₁, ae_map_iff measurable_fst.aemeasurable mQ]
    exact h3.mono fun r hr => measure_eq_zero_iff_ae_notMem.2 hr
  refine h4.mono fun d hd => ?_
  refine (measure_eq_zero_iff_ae_notMem.1 hd).mono fun p hp => ?_
  by_contra hc
  exact hp (hN hc)

/-- From the Palm sphere to the marked sphere. -/
theorem palm_ae {q : DecoratedPalmPoint → Prop} (h : ∀ᵐ d ∂criticalDecoratedPalm, q d) : ∀ᵐ S ∂sphereMarkedLaw, q (H23.palmOf S) := by
  obtain ⟨N, hN, mN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ S ∂sphereMarkedLaw, H23.palmOf S ∉ N := by
    rw [← P743.palm_bind false]
    refine P189.ae_bind (P743.markKernel_measurable false).aemeasurable (N := H23.palmOf ⁻¹' N) (P1919.palmOf_measurable mN) (fun S hS => hS) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with d hd
    unfold P743.markKernel
    have mg : Measurable fun p : Fin 3 → ST2.Sphere => (((d.1, d.2.1), p), d.2.2.1, P743.turn false d.2.2.2) := by fun_prop
    rw [Measure.map_apply mg (P1919.palmOf_measurable mN)]
    refine measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun p hp => hd ?_)
    have e : H23.palmOf (((d.1, d.2.1), p), d.2.2.1, P743.turn false d.2.2.2) = d := by
      obtain ⟨a, b, c, f⟩ := d
      cases f <;> rfl
    exact e ▸ hp
  exact h1.mono fun S hS => by by_contra hc; exact hS (hN hc)

/-- **The facts hold for almost every sphere, in its own frame and in almost every other one.** -/
theorem nice_moved (h9 : S08.P5_9) (hL : S48.LengthAgreement) (hC : S02.CLE4SphereLaw) (hℓ : P1758.IsLength ℓ)
    (hp : ∀ᵐ T ∂P701.sphereLoops, ∀ i : Occurrence T.2, 0 < ℓ (T.1, occurrenceLoop i)) :
    ∀ᵐ S ∂sphereMarkedLaw, PalmGood (H23.palmOf S) ∧ Nice ℓ (H23.palmOf S) ∧
      ∀ᵐ p ∂P1699.redMarks (H23.palmOf S), ST2.DistinctMarks p ∧ p 2 ∈ P1699.redSide (H23.palmOf S) ∧ Nice ℓ (P623.movedPalm (H23.palmOf S) p) := by
  have h1 := nice_ae h9 hC hℓ hp
  filter_upwards [palm_ae (P1699.palm_good hC h9), palm_ae h1, palm_ae (moved_ae h9 hL hC h1)] with S a1 a2 a3
  refine ⟨a1, a2, ?_⟩
  filter_upwards [P1919.red_good a1, (P1699.red_ac _).ae_le a3] with p b1 b2
  exact ⟨b1.1, b1.2, b2⟩

end CriticalFK.P1911

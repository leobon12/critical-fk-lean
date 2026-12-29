import CriticalFK.I01StatementsActual10
import CriticalFK.I01StatementsSegments
import CriticalFK.P395Lift

/-! Support and finite-tape facts for the actual completion reader. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal
namespace CriticalFK.P577
open I01

theorem code_prefix (hd : DiskEncoding) {p : ℕ} (D : S03.Disk p)
    (u v : ℕ → Bool) (huv : ∀ i < S03.diskLoops D, u i = v i) :
    diskCode D u = diskCode D v := by
  have he : Encodes D u = Encodes D v := by
    funext c
    refine propext (and_congr_right fun _ => and_congr_right fun hr => ?_)
    have hl := (hd.2.2 c ⟨p,D⟩ hr).2.2
    refine forall_congr' fun i => ?_
    rw [huv i (lt_of_lt_of_eq i.isLt hl)]
  unfold diskCode
  rw [he]

def finiteRead (p : ℕ)
    (z : (S03.Disk p × (ℕ → Bool)) × (Fin (F14.segmentBudget p) → S08.RawMove)) :
    FiniteBalancedSample :=
  ⟨p, (z.1.1, List.ofFn (fun i : Fin (S03.diskLoops z.1.1) => z.1.2 i)), List.ofFn z.2⟩

theorem finiteRead_measurable (p : ℕ) : Measurable (finiteRead p) := by
  refine measurable_from_prod_countable_left fun w => ?_
  refine measurable_from_prod_countable_right fun D => ?_
  exact (measurable_of_countable (fun b : Fin (S03.diskLoops D) → Bool =>
    (⟨p,(D,List.ofFn b),List.ofFn w⟩ : FiniteBalancedSample))).comp
      (Measurable.of_eval fun i => measurable_pi_apply i.val)

theorem finite_size (p : ℕ) : ∀ᵐ z ∂finiteBalancedLaw p, z.1 = p := by
  apply (ae_map_iff (finiteRead_measurable p).aemeasurable .of_discrete).2
  exact Eventually.of_forall fun _ => rfl

theorem finite_realized (hd : DiskEncoding) (hg : SegmentGeometryRealization)
    (red : Bool) (p : ℕ) (hp : 0 < p) : ∀ᵐ z ∂finiteBalancedLaw p, SegmentRealized red z := by
  apply (ae_map_iff (finiteRead_measurable p).aemeasurable .of_discrete).2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hg red p hp)] with z hz
  obtain ⟨J,hJ,hE,hL,hC,-,hI⟩ := hz
  have hc : (finiteRead p z).code = diskCode z.1.1 z.1.2 := by
    apply code_prefix hd
    intro i hi
    change i < S03.diskLoops z.1.1 at hi
    simp [finiteRead, FiniteBalancedSample.disk, hi]
  have hc' : diskCode z.1.1 (finiteRead p z).disk.2 = diskCode z.1.1 z.1.2 := hc
  have hseg : Coloured.segmentAt red J (finiteRead p z).disk.2 = Coloured.segmentAt red J z.1.2 := by
    exact congrArg (fun c => embeddedSegment p (F14.segmentBudget p) c (Coloured.interiorAt red J)) hc'
  have hpoint : Coloured.pointAt red J (finiteRead p z).disk.2 = Coloured.pointAt red J z.1.2 := by
    funext t
    simp only [Coloured.pointAt, hseg]
    change polygonalPoint _ _ (advanceCode J ((F14.DiskCode.retained^[ _ ])
      (finiteRead p z).code) _ _) _ = _
    rw [hc]
  have hcurve : Coloured.curveAt red J (finiteRead p z).disk.2 = Coloured.curveAt red J z.1.2 := by
    simp only [Coloured.curveAt, hpoint]
  refine ⟨J,hJ,hE,hd.1 _ _ _,?_,?_,?_⟩
  · change (Coloured.segmentAt red J (finiteRead p z).disk.2).length = (finiteRead p z).word.length + 1
    simpa only [hseg, FiniteBalancedSample.word, hc] using hL
  · change Continuous (Coloured.pointAt red J (finiteRead p z).disk.2)
    simpa only [hpoint] using hC
  · change range (Coloured.curveAt red J (finiteRead p z).disk.2) ⊆ J.place '' (Coloured.interiorAt red J).cell
    simpa only [hcurve] using hI

theorem failure_perimeter_pos {c : S20.ScaleParameters} {buffers : S19.Buffers}
    {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}
    (hf : PersistentFailure c buffers s interval) (n : ℕ) : 0 < (s n).p := by
  by_contra hp
  have hp0 : (s n).p = 0 := by omega
  have hT : (s n).T = 1 := by
    simp [S20.LargeParameters.T, hp0, F14.segmentBudget, F14.timeUnit]
  have hc : mainCandidates c (s n) (interval n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro t ht
    obtain ⟨u,hu,-⟩ := Finset.mem_image.1 ht
    have hu := (Finset.mem_filter.1 hu).2
    rw [hT] at hu
    have hpos : (0 : ℝ) < u := (by positivity : (0 : ℝ) <
      1 * Real.exp (-c.exponents.a * (s n).N)).trans hu.2.1
    have hone : (u : ℝ) < 1 := by
      have := Real.exp_pos (-c.exponents.a * (s n).N)
      nlinarith [hu.2.2.1]
    have : 1 ≤ u := by exact_mod_cast hpos
    exact (not_lt_of_ge (by exact_mod_cast this)) hone
  have he : S20.liftEvent c (mainExperiment c buffers s interval) n = ∅ := by
    ext z
    have hb : mainBad c buffers (s n) (interval n) z = ∅ :=
      Finset.eq_empty_iff_forall_notMem.2 fun i hi => by
        have := mainBad_candidates c buffers (s n) (interval n) z hi
        simpa [hc] using this
    simp [S20.liftEvent, mainExperiment, hb, (Real.exp_pos _).not_gt]
  have h := hf n
  rw [he, measure_empty] at h
  exact (not_le_of_gt (ENNReal.ofReal_pos.2 (Real.exp_pos _))) h

theorem lifted_support (hd : DiskEncoding) (hg : SegmentGeometryRealization)
    (hh : HelperProbability) {c : S20.ScaleParameters} {buffers : S19.Buffers}
    {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}
    (hf : PersistentFailure c buffers s interval) (n : ℕ) :
    ∀ᵐ x ∂S20.liftedLaw c (helperExperiment c buffers s interval) n,
      SegmentRealized buffers.red x.1.main ∧ x.1.main.1 = (s n).p := by
  have hm := (hh c.moment (s n).p).2
  have : IsProbabilityMeasure (helperLaw c.moment (s n).p) := (hh _ _).1
  have hreal : ∀ᵐ z ∂helperLaw c.moment (s n).p,
      SegmentRealized buffers.red z.main ∧ z.main.1 = (s n).p := by
    apply (ae_map_iff (measurable_of_countable HelperSample.main).aemeasurable
      (show MeasurableSet {z : FiniteBalancedSample | SegmentRealized buffers.red z ∧ z.1 = (s n).p}
        from .of_discrete)).1
    rw [hm]
    exact (finite_realized hd hg buffers.red _ (failure_perimeter_pos hf n)).and (finite_size _)
  have hpos : helperLaw c.moment (s n).p
      (S20.liftEvent c (helperExperiment c buffers s interval) n) ≠ 0 := by
    have h := hf n
    rw [← hm, Measure.map_apply (measurable_of_countable _) .of_discrete] at h
    exact ne_of_gt ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le h)
  change ∀ᵐ x ∂S20.badAddressLift (helperLaw c.moment (s n).p)
    (S20.liftEvent c (helperExperiment c buffers s interval) n) _ _, _
  rw [P395.lift_eq_withDensity (.of_discrete) (fun _ => .of_discrete) hpos]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (Measure.quasiMeasurePreserving_fst.ae hreal)

end CriticalFK.P577

import CriticalFK.P212Literature
import CriticalFK.P227RawBranch
import CriticalFK.S10StatementsCapture
import CriticalFK.P212Tame
import CriticalFK.P213Chord
import IGBlueprint.Lib.N27_1TotalField
import IGBlueprint.Lib.N29_8PropLaw

/-! P212: the level lines with random marks: raw facts, L6.5 and the trunk identity for the marks of P6.7. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

theorem meas_ordinary : MeasurableSet {e : Sph × (ℕ → Sph) | OrdinaryTargets dWin e.1 e.2} := by
  have h : {e : Sph × (ℕ → Sph) | OrdinaryTargets dWin e.1 e.2} =
      {e | e.1 ∈ frontier (onSphere dWin) ∧ Function.Injective e.2 ∧
        (∀ n, e.2 n ∈ frontier (onSphere dWin) ∧ e.2 n ≠ e.1) ∧
        ∀ U ∈ TopologicalSpace.countableBasis Sph, (U ∩ frontier (onSphere dWin)).Nonempty →
          ∃ n, e.2 n ∈ U} := by
    ext e
    constructor
    · rintro ⟨a1, a2, a3, a4⟩
      refine ⟨a1, a2, a3, fun U hU ⟨z, hzU, hz⟩ => ?_⟩
      rw [← a4] at hz
      obtain ⟨_, hw, n, rfl⟩ := mem_closure_iff.1 hz U
        ((TopologicalSpace.isBasis_countableBasis Sph).isOpen hU) hzU
      exact ⟨n, hw⟩
    · rintro ⟨a1, a2, a3, a4⟩
      refine ⟨a1, a2, a3, Subset.antisymm (closure_minimal (range_subset_iff.2 fun n => (a3 n).1)
        isClosed_frontier) fun z hz => mem_closure_iff.2 fun U hU hzU => ?_⟩
      obtain ⟨W, hW, hzW, hWU⟩ :=
        (TopologicalSpace.isBasis_countableBasis Sph).exists_subset_of_mem_open hzU hU
      obtain ⟨n, hn⟩ := a4 W hW ⟨z, hzW, hz⟩
      exact ⟨_, hWU hn, n, rfl⟩
  rw [h]
  have m1 : Measurable fun e : Sph × (ℕ → Sph) => e.1 := measurable_fst
  have m2 : ∀ n, Measurable fun e : Sph × (ℕ → Sph) => e.2 n := fun n =>
    (measurable_pi_apply n).comp measurable_snd
  have mF : MeasurableSet (frontier (onSphere dWin)) := isClosed_frontier.measurableSet
  simp only [Function.Injective, ofPred_forall, ofPred_and]
  refine (m1 mF).inter (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have hc := (measurableSet_eq_fun (m2 i) (m2 j)).compl
      convert hc using 1
      ext e; simp [hij]
  · exact MeasurableSet.iInter fun n => (m2 n mF).inter (measurableSet_eq_fun (m2 n) m1).compl
  · refine MeasurableSet.biInter (TopologicalSpace.countable_countableBasis Sph)
      fun U hU => MeasurableSet.iInter fun _ => ?_
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n => m2 n
      ((TopologicalSpace.isBasis_countableBasis Sph).isOpen hU).measurableSet

/-- An almost sure statement for the image law of the marks. -/
theorem ae_image {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Measure B} [IsProbabilityMeasure Q] {L : Ω → A} (hL : Measurable L)
    {p : A × B → Prop} (h : ∀ᵐ w ∂(P.map L).prod Q, p w) : ∀ᵐ w ∂P.prod Q, p (L w.1, w.2) := by
  have e : (P.map L).prod Q = (P.prod Q).map (Prod.map L id) := by
    rw [← Measure.map_prod_map _ _ hL measurable_id, Measure.map_id]
  rw [e] at h
  exact ae_of_ae_map (hL.prodMap measurable_id).aemeasurable h

theorem prob_gff (c : ℝ) : IsProbabilityMeasure (gffLaw dWin fun _ => c) :=
  N25_2.isProbabilityMeasure_gffLaw P227.disc_admissible
    (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)

theorem prob_map {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : Ω → A} (hL : Measurable L) : IsProbabilityMeasure (P.map L) :=
  ⟨by rw [Measure.map_apply hL MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The list of marks as an input of L6.5. -/
def marksList (m : MarkSample) : ℕ → Sph × (ℕ → Sph) := fun _ => (pt m.2.1, fun n => pt (m.2.2 n))

theorem measurable_marksList : Measurable marksList := by
  have hpt : Measurable (pt : ℂ → Sph) := OnePoint.continuous_coe.measurable
  exact measurable_pi_iff.2 fun _ => (hpt.comp measurable_snd.fst).prodMk
    (measurable_pi_iff.2 fun i => hpt.comp ((measurable_pi_apply i).comp measurable_snd.snd))

theorem marks_ordinary {P : Measure MarkSample} (hP : OrdinaryMarks P) :
    ∀ᵐ e ∂P.map marksList, ∀ k, OrdinaryTargets dWin (e k).1 (e k).2 := by
  refine (ae_map_iff measurable_marksList.aemeasurable ?_).2 (hP.2.mono fun m hm _ => hm)
  simp only [ofPred_forall]
  exact .iInter fun k => meas_ordinary.preimage (measurable_pi_apply (X := fun _ : ℕ => Sph × (ℕ → Sph)) k)

/-- L6.5 for the marks of P6.7. -/
theorem fan_marks (h : L6_5) {P : Measure MarkSample} (hP : OrdinaryMarks P) (c : ℝ) :
    ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)),
      let x := pt w.1.2.1
      let y : ℕ → Sph := fun n => pt (w.1.2.2 n)
      FanCrosscuts dWin (fan dWin c x y w.2) ∧
      (∀ i j, i ≠ j → TargetSeparation dWin (branch dWin c x (y i) w.2) (branch dWin c x (y j) w.2)) ∧
      DenseBoundaryCrosscuts dWin (fan dWin c x y w.2) ∧
      fanTrace dWin (fan dWin c x y w.2) = pt '' (halfLayer dWin c w.2).trace := by
  have := hP.1
  have := prob_gff (c * heightGap)
  have hp : IsProbabilityMeasure (P.map marksList) := prob_map measurable_marksList
  filter_upwards [ae_image measurable_marksList (h.1 dWin round_isJordanWindow c _ hp (marks_ordinary hP)),
    ae_image measurable_marksList (h.2.1 dWin round_isJordanWindow c _ hp (marks_ordinary hP))] with w h1 h2
  exact ⟨(h1 0).1, (h1 0).2.2.1, (h1 0).2.2.2.2, h2.1 0⟩

/-- The trunk identity for the marks of P6.7. -/
theorem trunk_marks (h : LevelLineTrunk) {P : Measure MarkSample} (hP : OrdinaryMarks P) (c : ℝ) :
    ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)), ∀ j, TrunkIdentity c w.1.2.1 (w.1.2.2 j) w.2 := by
  have := hP.1
  have := prob_gff (c * heightGap)
  refine ae_all_iff.2 fun j => ?_
  have hL : Measurable fun m : MarkSample => (m.2.1, m.2.2 j) :=
    measurable_snd.fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  have hC : MeasurableSet S04.boundaryCircle := by
    have : IsClosed S04.boundaryCircle := isClosed_eq continuous_norm continuous_const
    exact this.measurableSet
  refine ae_image (P := P) hL (h c _ (prob_map hL) ?_)
  refine (ae_map_iff hL.aemeasurable ?_).2 (hP.2.mono fun m hm => ordinary_marks hm j)
  exact (measurable_fst hC).inter ((measurable_snd hC).inter
    (measurableSet_eq_fun measurable_fst measurable_snd).compl)

/-- The centred line. -/
theorem branch_shift {x y : ℂ} (h : P227.Ends (x, y)) (c : ℝ) (k : Fld dWin) :
    branch dWin c (pt x) (pt y) k = branch dWin 0 (pt x) (pt y) (shift k (-(c * heightGap))) := by
  have hc := P227.chartOf_conf (x, y)
  have hf : P227.fixEnds (x, y) = (x, y) := ite_eq_left h
  have h1 : chordChart dWin (pt x) (pt y) = discChord x y := chordChart_disc h.1 h.2.1
  have e : P227.chartOf (x, y) = localCoord (discChord x y) := by
    unfold P227.chartOf; rw [hf]; rfl
  rw [e] at hc
  unfold branch
  simp only [h1, zero_mul, neg_zero]
  congr 2
  rw [N21_2.pullAdd_shift_window hc.1 hc.2.injOn hc.2.mapsTo continuousOn_const]
  exact P213.pullAdd_const hc _ _

/-- Raw facts of the branches to the sampled targets. -/
theorem raw_marks {P : Measure MarkSample} (hP : OrdinaryMarks P) (c : ℝ) :
    ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)), ∀ j,
      let p := branch dWin c (pt w.1.2.1) (pt (w.1.2.2 j)) w.2
      p.Simple ∧ p.start = pt w.1.2.1 ∧ p.finish = pt (w.1.2.2 j) ∧ p.trace ⊆ closure disc := by
  have := hP.1
  have h0 := prob_gff (c * heightGap)
  have h0' := prob_gff 0
  refine ae_all_iff.2 fun j => ?_
  have hL : Measurable fun m : MarkSample => (m.2.1, m.2.2 j) :=
    measurable_snd.fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  -- the bad half-plane curves
  obtain ⟨B, hB1, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.1 P227.ae_simple_chord)
  have h1 : ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => 0)),
      P227.halfPath (w.2, (w.1.2.1, w.1.2.2 j)) ∉ B := by
    have := P227.ae_random P hL (S := {q | q.2 ∈ B}) (measurable_snd hBm) fun ω =>
      measure_eq_zero_iff_ae_notMem.1 hB0
    exact this
  -- the shift of the field
  have hs : Measurable fun k : Fld dWin => shift k (-(c * heightGap)) :=
    N25_2.measurable_shiftMap.comp (measurable_id.prodMk measurable_const)
  have hG : Greenian dWin := P213.dWin_greenian
  have hlaw : (gffLaw dWin fun _ => c * heightGap).map (fun k => shift k (-(c * heightGap))) =
      gffLaw dWin fun _ => 0 := by
    rw [N29_8Prop.gffLaw_shift hG continuousOn_const]; simp
  have e : (P.prod (gffLaw dWin fun _ => c * heightGap)).map (Prod.map id fun k => shift k (-(c * heightGap))) =
      P.prod (gffLaw dWin fun _ => 0) := by
    rw [← Measure.map_prod_map _ _ measurable_id hs, Measure.map_id, hlaw]
  rw [← e] at h1
  have h2 := ae_of_ae_map (measurable_id.prodMap hs).aemeasurable h1
  filter_upwards [h2, Measure.quasiMeasurePreserving_fst.ae hP.2] with w h3 h4
  obtain ⟨g1, g2, g3⟩ := ordinary_marks h4 j
  have hE : P227.Ends (w.1.2.1, w.1.2.2 j) := ⟨by simpa [S04.boundaryCircle] using g1,
    by simpa [S04.boundaryCircle] using g2, g3⟩
  have h5 := not_not.1 fun hn => h3 (hB1 hn)
  show let p := branch dWin c (pt w.1.2.1) (pt (w.1.2.2 j)) w.2; _
  rw [branch_shift hE, P227.branch_eq hE]
  have := P227.image_chord hE h5.1 h5.2
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

end CriticalFK.P212

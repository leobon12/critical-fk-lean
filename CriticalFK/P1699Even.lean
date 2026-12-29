import CriticalFK.P1699Resample
import CriticalFK.P1637Seen

/-! P1699: the frame of the glued sphere: three area marks, the third one conditioned to lie on the red side; this frame is even. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical ProbabilityTheory
namespace CriticalFK.P1699
open ST3 S08

/-- The side of the marked loop with the flag opposite to the given one; it becomes the side of ∞. -/
def redSide (x : DecoratedPalmPoint) : Set Sphere := sideDomain x.2.2.1 (!x.2.2.2)

def redSet : Set (DecoratedPalmPoint × Marks) := {v | v.2 2 ∈ redSide v.1}

theorem redSet_measurable : MeasurableSet redSet := by
  have h : Measurable fun v : DecoratedPalmPoint × Marks => (((v.1.2.2.1, !v.1.2.2.2), v.2 2) : (Loop × Bool) × Sphere) := by
    have hb : Measurable (fun b : Bool => !b) := measurable_of_countable _
    exact (measurable_fst.snd.snd.fst.prodMk (hb.comp measurable_fst.snd.snd.snd)).prodMk ((measurable_pi_apply 2).comp measurable_snd)
  exact h P170.measurableSet_side

def redProb (x : DecoratedPalmPoint) : ℝ≥0∞ := P782.palmMarks x (Prod.mk x ⁻¹' redSet)

theorem redProb_measurable : Measurable redProb := Kernel.measurable_kernel_prodMk_left redSet_measurable

theorem redProb_eq (x : DecoratedPalmPoint) : redProb x = (x.1.2 : Measure Sphere) (redSide x) := by
  have hm : MeasurableSet (redSide x) := by
    have := redSet_measurable
    have h : Measurable fun z : Sphere => (((x.2.2.1, !x.2.2.2), z) : (Loop × Bool) × Sphere) := by fun_prop
    exact h P170.measurableSet_side
  change ST2.threeAreaMarks (x.1.2 : Measure Sphere) _ = _
  rw [P49.threeAreaMarks_eq_pi]
  exact (measurePreserving_eval (fun _ : Fin 3 => (x.1.2 : Measure Sphere)) 2).measure_preimage hm.nullMeasurableSet

def redDensity (x : DecoratedPalmPoint) (p : Marks) : ℝ≥0∞ :=
  if redProb x = 0 then 1 else if (x, p) ∈ redSet then (redProb x)⁻¹ else 0

theorem redDensity_measurable : Measurable (Function.uncurry redDensity) := by
  have h1 : MeasurableSet {v : DecoratedPalmPoint × Marks | redProb v.1 = 0} :=
    (redProb_measurable.comp measurable_fst) (measurableSet_singleton 0)
  exact Measurable.ite h1 measurable_const (Measurable.ite redSet_measurable (redProb_measurable.comp measurable_fst).inv measurable_const)

/-- Three area marks, the third one conditioned to lie on the red side. -/
def redMarks : Kernel DecoratedPalmPoint Marks := P782.palmMarks.withDensity redDensity

theorem redMarks_apply (x : DecoratedPalmPoint) : redMarks x = (P782.palmMarks x).withDensity (redDensity x) :=
  Kernel.withDensity_apply _ redDensity_measurable x

theorem red_lintegral {x : DecoratedPalmPoint} (hx : redProb x ≠ 0) {f : Marks → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂redMarks x = (redProb x)⁻¹ * ∫⁻ p, (Prod.mk x ⁻¹' redSet).indicator f p ∂P782.palmMarks x := by
  have h1 : Measurable (redDensity x) := redDensity_measurable.comp measurable_prodMk_left
  have h2 : MeasurableSet (Prod.mk x ⁻¹' redSet) := measurable_prodMk_left redSet_measurable
  rw [redMarks_apply, lintegral_withDensity_eq_lintegral_mul _ h1 hf, ← lintegral_const_mul _ (hf.indicator h2)]
  refine lintegral_congr fun p => ?_
  by_cases hp : (x, p) ∈ redSet
  · simp [redDensity, hx, hp, indicator]
  · simp [redDensity, hx, hp, indicator]

instance redMarks_markov : IsMarkovKernel redMarks := by
  refine ⟨fun x => ⟨?_⟩⟩
  by_cases hx : redProb x = 0
  · rw [redMarks_apply, show redDensity x = 1 from funext fun p => ite_eq_left hx, withDensity_one, measure_univ]
  · have h := red_lintegral hx (f := fun _ => 1) measurable_const
    rw [lintegral_one] at h
    rw [h]
    have h3 : ∫⁻ p, (Prod.mk x ⁻¹' redSet).indicator (fun _ => 1) p ∂P782.palmMarks x = redProb x :=
      lintegral_indicator_one (measurable_prodMk_left redSet_measurable)
    rw [h3, ENNReal.inv_mul_cancel hx (measure_ne_top _ _)]

theorem red_ac (x : DecoratedPalmPoint) : redMarks x ≪ P782.palmMarks x := by
  rw [redMarks_apply]; exact withDensity_absolutelyContinuous _ _

/-- The null sets of the conditioned marks. -/
theorem red_ae {x : DecoratedPalmPoint} (hx : redProb x ≠ 0) {S : Set Marks} (hS : MeasurableSet S) :
    (∀ᵐ p ∂redMarks x, p ∈ S) ↔ ∀ᵐ p ∂P782.palmMarks x, p 2 ∈ redSide x → p ∈ S := by
  have h2 : MeasurableSet (Prod.mk x ⁻¹' redSet) := measurable_prodMk_left redSet_measurable
  have h3 : MeasurableSet {p : Marks | p 2 ∈ redSide x → p ∈ S} := by
    have : {p : Marks | p 2 ∈ redSide x → p ∈ S} = (Prod.mk x ⁻¹' redSet)ᶜ ∪ S := by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, redSet]; tauto
    rw [this]; exact h2.compl.union hS
  rw [ae_iff, ae_iff]
  change redMarks x Sᶜ = 0 ↔ P782.palmMarks x {p : Marks | p 2 ∈ redSide x → p ∈ S}ᶜ = 0
  have h := red_lintegral hx (f := Sᶜ.indicator 1) (measurable_one.indicator hS.compl)
  rw [lintegral_indicator_one hS.compl, indicator_indicator, lintegral_indicator_one (h2.inter hS.compl)] at h
  rw [h, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.2 (show redProb x ≠ ⊤ from measure_ne_top _ _))]
  have : (Prod.mk x ⁻¹' redSet) ∩ Sᶜ = {p : Marks | p 2 ∈ redSide x → p ∈ S}ᶜ := by
    ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_preimage, redSet]; tauto
  rw [this]

/-! The change of frame. -/

/-- The red side after the change of frame. -/
theorem moved_red {x : DecoratedPalmPoint} (hx : PalmGood x) {p : Marks} (hp : ST2.DistinctMarks p) (hr : p 2 ∈ redSide x) :
    sideDomain (P623.movedPalm x p).2.2.1 true = (ST2.normalizingMap p).symm '' redSide x ∧ (P623.movedPalm x p).2.2.2 = false := by
  have h2 : ST2.normalizingMap p OnePoint.infty = p 2 := (ST2.normalizingMap_spec hp).2 2
  refine ⟨(P783.moved_sides hx.simple hx.planar (ST2.normalizingMap p).symm (b := !x.2.2.2) ?_).1, ?_⟩
  · change ST2.normalizingMap p OnePoint.infty ∈ _
    rw [h2]; exact hr
  · refine decide_eq_false fun h => ?_
    rw [h2] at h
    have hd := (P495.sideDomains_twoSides hx.simple hx.planar).disj
    unfold redSide at hr
    cases hb : x.2.2.2
    · rw [hb] at h hr; exact hd.le_bot ⟨h, hr⟩
    · rw [hb] at h hr; exact hd.le_bot ⟨hr, h⟩

/-- Off the loop, the new flag is blue exactly when the third mark is red. -/
theorem moved_flag {x : DecoratedPalmPoint} (hx : PalmGood x) {p : Marks} (hp : ST2.DistinctMarks p) (ho : p 2 ∉ x.2.2.1.trace) :
    (P623.movedPalm x p).2.2.2 = false ↔ p 2 ∈ redSide x := by
  refine ⟨fun h => ?_, fun h => (moved_red hx hp h).2⟩
  have h2 : ST2.normalizingMap p OnePoint.infty = p 2 := (ST2.normalizingMap_spec hp).2 2
  have h3 : p 2 ∉ sideDomain x.2.2.1 x.2.2.2 := by
    have := of_decide_eq_false h
    rwa [h2] at this
  have hu : p 2 ∈ sideDomain x.2.2.1 false ∪ sideDomain x.2.2.1 true := (P495.sideDomains_twoSides hx.simple hx.planar).union ▸ ho
  unfold redSide
  cases hb : x.2.2.2
  · rw [hb] at h3; exact hu.resolve_left h3
  · rw [hb] at h3; exact hu.resolve_right h3

/-! What a chart shows: `P1637.seen` (sphere, loops, marked loop, colour of the point 0, height, places of the cells). -/

/-- The places of closed cells are Borel in the frame. -/
theorem placesIn_measurable (K : S12.Address → Set ST1.Sphere) : Measurable (P1637.placesIn K) := by
  refine measurable_pi_iff.2 fun A => measurable_pi_iff.2 fun i => measurable_to_bool ?_
  obtain ⟨D, hc, hd⟩ := TopologicalSpace.exists_countable_dense (K A)
  have e : (fun p => P1637.placesIn K p A i) ⁻¹' {true} = ⋃ z ∈ D, {p : Marks | (ST2.normalizingMap p).symm z.1 ∈ I01.ballUnion i} := by
    ext p
    simp only [P1637.placesIn, mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hu⟩
      have hU : IsOpen {z : K A | (ST2.normalizingMap p).symm z.1 ∈ I01.ballUnion i} :=
        (isOpen_biUnion fun _ _ => Metric.isOpen_ball : IsOpen (I01.ballUnion i)).preimage
          ((ST2.normalizingMap p).symm.continuous.comp continuous_subtype_val)
      obtain ⟨w, hw, hw'⟩ := hd.exists_mem_open hU ⟨⟨z, hz⟩, hu⟩
      exact ⟨w, hw, hw'⟩
    · rintro ⟨z, -, hz⟩
      exact ⟨_, ⟨z.1, z.2, rfl⟩, hz⟩
  rw [e]
  refine .biUnion hc fun z _ => ?_
  have hm : Measurable fun p : Marks => (ST2.normalizingMap p).symm z.1 :=
    P49.measurable_normalizingMap_inverse.comp (measurable_id.prodMk measurable_const)
  exact hm (isOpen_biUnion fun _ _ => Metric.isOpen_ball : IsOpen (I01.ballUnion i)).measurableSet

theorem seen_measurable_frame (x : DecoratedPalmPoint) (h : ℝ) (K : S12.Address → Set ST1.Sphere) : Measurable (P1637.seen x h K) := by
  have m : Measurable fun p : Marks => P623.movedPalm x p := P782.measurable_movedPalm.comp measurable_prodMk_left
  have hc : Measurable fun p : Marks => decide (p 0 ∈ sideDomain x.2.2.1 x.2.2.2) := by
    refine measurable_to_bool ?_
    have k : Measurable fun p : Marks => (((x.2.2.1, x.2.2.2), p 0) : (Loop × Bool) × Sphere) := by fun_prop
    convert k P170.measurableSet_side using 1
    ext p; simp
  exact ((m.fst.prodMk m.snd.fst).prodMk ((m.snd.snd.fst.prodMk hc).prodMk measurable_const)).prodMk (placesIn_measurable K)

/-- **Even frame over one sphere.** -/
theorem even_fibre {x : DecoratedPalmPoint} (hx : PalmGood x) (h : ℝ) {K : S12.Address → Set ST1.Sphere} (hK : ∀ A, IsClosed (K A))
    {φ : I01.MarkedTarget × I01.Placements → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ p, ∫⁻ m, P1637.redMass (P1637.faceOf .sphere (P1637.framed x h K p m)).1 * φ (P1637.faceOf .sphere (P1637.framed x h K p m))
        ∂P782.palmMarks (P623.movedPalm x p) ∂redMarks x =
      ∫⁻ p, ∫⁻ m, P1637.thirdRed.indicator (fun E => φ (P1637.faceOf .marks E)) (P1637.framed x h K p m)
        ∂P782.palmMarks (P623.movedPalm x p) ∂redMarks x := by
  have ha : redProb x ≠ 0 := by rw [redProb_eq]; exact (hx.sides _).ne'
  have ha' : redProb x ≠ ⊤ := measure_ne_top _ _
  have mg : Measurable fun p => φ (P1637.seen x h K p) := hφ.comp (seen_measurable_frame x h K)
  let I : ℝ≥0∞ := ∫⁻ n, (Prod.mk x ⁻¹' redSet).indicator (fun n => φ (P1637.seen x h K n)) n ∂P782.palmMarks x
  have hred : ∀ᵐ p ∂redMarks x, p 2 ∈ redSide x := by
    have hS : MeasurableSet {p : Marks | p 2 ∈ redSide x} := measurable_prodMk_left redSet_measurable
    exact (red_ae ha hS).2 (ae_of_all _ fun p hp => hp)
  have hgood : ∀ᵐ p ∂redMarks x, ST2.DistinctMarks p ∧ p 2 ∈ redSide x := by
    have hd : ∀ᵐ p ∂redMarks x, ST2.DistinctMarks p := (red_ac x).ae_le hx.distinct
    exact hd.and hred
  have e1 : ∀ᵐ p ∂redMarks x, ∫⁻ m, P1637.redMass (P1637.faceOf .sphere (P1637.framed x h K p m)).1 *
      φ (P1637.faceOf .sphere (P1637.framed x h K p m)) ∂P782.palmMarks (P623.movedPalm x p) = redProb x * φ (P1637.seen x h K p) := by
    filter_upwards [hgood] with p ⟨hp, hr⟩
    have h1 : P1637.redMass (P1637.seen x h K p).1 = redProb x :=
      (P1637.mass_red hx.simple hx.planar h hp hr).trans (redProb_eq x).symm
    simp only [P1637.seen_sphere hx.simple hx.planar h hK hp hr, h1, lintegral_const, measure_univ, mul_one]
  have e2 : ∀ᵐ p ∂redMarks x, ∫⁻ m, P1637.thirdRed.indicator (fun E => φ (P1637.faceOf .marks E)) (P1637.framed x h K p m)
      ∂P782.palmMarks (P623.movedPalm x p) = I := by
    filter_upwards [hgood] with p ⟨hp, hr⟩
    have hc : Measurable (P1637.readIn p) :=
      measurable_pi_iff.2 fun i => (ST2.normalizingMap p).symm.continuous.measurable.comp (measurable_pi_apply i)
    have ek : P782.palmMarks (P623.movedPalm x p) = (P782.palmMarks x).map (P1637.readIn p) := by
      change ST2.threeAreaMarks ((ST2.resampledState x.1 p).2 : Measure Sphere) = _
      rw [P49.resampledState_area, P49.threeAreaMarks_map]; rfl
    have mf : Measurable fun m : Marks => P1637.framed x h K p m := by unfold P1637.framed; fun_prop
    have mE : Measurable (P1637.thirdRed.indicator fun E => φ (P1637.faceOf .marks E)) :=
      (hφ.comp (P1637.faceOf_measurable _)).indicator P1637.thirdRed_measurable
    rw [ek]
    refine (lintegral_map (mE.comp mf) hc).trans ?_
    refine lintegral_congr_ae (hx.distinct.mono fun n hn => ?_)
    have h1 : P1637.framed x h K p (P1637.readIn p n) ∈ P1637.thirdRed ↔ n ∈ Prod.mk x ⁻¹' redSet :=
      P1637.mark_red hx.simple hx.planar h hp hr n
    simp only [Function.comp, indicator, h1, P1637.seen_marks hx.simple hx.planar h hK hp hr hn]
  rw [lintegral_congr_ae e1, lintegral_congr_ae e2, lintegral_const, measure_univ, mul_one, red_lintegral ha (mg.const_mul _),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 ha)]
  refine lintegral_congr fun p => ?_
  by_cases hr : p ∈ Prod.mk x ⁻¹' redSet
  · simp only [indicator_of_mem hr]
    rw [← mul_assoc, ENNReal.inv_mul_cancel ha ha', one_mul]
  · simp only [indicator_of_notMem hr, mul_zero]

end CriticalFK.P1699
#print axioms CriticalFK.P1699.even_fibre
#print axioms CriticalFK.P1699.moved_flag

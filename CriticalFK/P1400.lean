import CriticalFK.P1400Cost
import CriticalFK.P1400Scales

/-! P1400: the primitive helper word and its two offsets cost only a bounded entropy on average
over the levels (fourth piece of the plan for L10.14). Only the conditional law of a fresh
offspring disk (U10.3 for the helpers) is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical Topology
namespace CriticalFK.P1400
open I01 P577

/-- In the reference record the helper entries are independent of the main contents. -/
theorem reference_ind (e : PassageCase) (r P : ℝ) (k : ℕ) (w : HelperPart) :
    referenceRecord e r P {R | mainCode R = k ∧ helperPart R = w} =
      referenceRecord e r P {R | mainCode R = k} * (referenceRecord e r P).map helperPart {w} := by
  have h := reference_mul (e := e) (r := r) (P := P)
    (fun m => if countableCode m = k then 1 else 0) (fun v => if v = w then 1 else 0)
  have e1 : ∀ (p : PassageRecord → Prop) [DecidablePred p], ∫⁻ R, (if p R then (1:ℝ≥0∞) else 0)
      ∂referenceRecord e r P = referenceRecord e r P {R | p R} := by
    intro p _
    rw [← lintegral_indicator_one (.of_discrete)]
    exact lintegral_congr fun R => by simp [Set.indicator_apply]
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rw [e1 (fun R => countableCode (mainContents R) = k), e1 (fun R => helperPart R = w)] at h
  rw [show {R | mainCode R = k} = {R | countableCode (mainContents R) = k} from rfl,
    show helperPart ⁻¹' {w} = {R | helperPart R = w} from rfl, ← h,
    show {R | mainCode R = k ∧ helperPart R = w} =
      {R | countableCode (mainContents R) = k ∧ helperPart R = w} from rfl,
    ← e1 (fun R => countableCode (mainContents R) = k ∧ helperPart R = w)]
  refine lintegral_congr fun R => ?_
  by_cases a : countableCode (mainContents R) = k <;> by_cases b : helperPart R = w <;> simp [a,b]

/-- The logarithmic cost of a level, read on the lifted sample. -/
theorem level_read (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment)
    (n : ℕ) (i : ℤ) (h : MainContents → HelperPart → ℝ≥0∞) :
    let q := (liftedRecords c buffers s interval e a n i).restrict
      {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R}
    let z := y e (levelTime c (s n) i) (levelPerimeter c (s n) i) (testGrid c (s n)) a h
    let lift := S20.liftedLaw c (helperExperiment c buffers s interval) n
    ((∀ᵐ x ∂lift, z x < ∞) → ∀ᵐ R ∂q, h (mainContents R) (helperPart R) < ∞) ∧
      ∫⁻ R, lg (h (mainContents R) (helperPart R)) ∂q ≤ ∫⁻ x, lg (z x) ∂lift := by
  intro q z lift
  set r := levelTime c (s n) i
  set P := levelPerimeter c (s n) i
  have hq : q = (lift.restrict {x | Kept e r P (testGrid c (s n)) a x}).map
      fun x => passageRecord e r P (actualView e r a x) := by
    change ((lift.restrict _).map _).restrict _ = _
    rw [Measure.restrict_map (measurable_of_countable _) .of_discrete,
      Measure.restrict_restrict .of_discrete]
    congr 2
    ext x
    simp only [Kept, mem_inter_iff, mem_preimage, mem_ofPred_eq, and_comm]
    exact Iff.rfl
  have hzK : ∀ x, Kept e r P (testGrid c (s n)) a x →
      z x = h (mainContents (passageRecord e r P (actualView e r a x)))
        (helperPart (passageRecord e r P (actualView e r a x))) := by
    intro x hK
    change y e r P (testGrid c (s n)) a h x = _
    unfold y
    exact ite_eq_left hK
  constructor
  · intro hz
    rw [hq, ae_map_iff (measurable_of_countable _).aemeasurable .of_discrete,
      ae_restrict_iff' .of_discrete]
    filter_upwards [hz] with x hx hK
    rw [← hzK x hK]; exact hx
  · rw [hq, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
    refine le_trans (le_of_eq ?_) (setLIntegral_le_lintegral
      {x | Kept e r P (testGrid c (s n)) a x} _)
    refine setLIntegral_congr_fun .of_discrete fun x hK => ?_
    exact congrArg lg (hzK x hK).symm

theorem Gap4_of (hU : CriticalFK.I01.U10_3_helpers_actual) : CriticalFK.P577.Gap4 := by
  intro c buffers s interval _ hs hf e a he
  obtain ⟨m,U,V,hm,hU0,hV0,hmom⟩ := lifted_moment hU hs hf he a
  obtain ⟨κ,hκ,hcount⟩ := P1398.level_count hs
  refine ⟨ENNReal.ofReal (Real.log 2) + ENNReal.ofReal (m * (U+1) / κ + V) + 1, by finiteness, ?_⟩
  filter_upwards [hmom, hcount] with n h1 ⟨hN,hL⟩
  have hN' : (1:ℝ) ≤ (s n).N := by exact_mod_cast hN
  set L := S20.logLevels c (s n) with hLd
  set q : ℤ → Measure PassageRecord := fun i =>
    (liftedRecords c buffers s interval e a n i).restrict
      {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R} with hq
  set ref : ℤ → Measure PassageRecord := fun i =>
    referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) with href
  have hrp : ∀ i, IsProbabilityMeasure (ref i) := fun i => referenceRecord_probability e _ _
  have hq1 : ∀ i ∈ L, q i univ ≤ 1 := fun i _ =>
    (Measure.restrict_le_self univ).trans (liftedRecords_le_one hf e a n i)
  have i1 := pad_probability _ (averageLaw_univ_le L q hq1)
  have i2 : IsProbabilityMeasure ((pad (averageLaw L q)).map helperRead) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have i3 : IsProbabilityMeasure (S20.liftedLaw c (helperExperiment c buffers s interval) n) :=
    actual_lift_probability hf n
  set h : ℤ → MainContents → HelperPart → ℝ≥0∞ :=
    hdens ((pad (averageLaw L q)).map helperRead) (fun i => (ref i).map helperPart) with hh
  have hmean : ∀ i m, ∫⁻ R, h i m (helperPart R) ∂ref i ≤ 1 := by
    intro i m
    have h2 := density_mean ((pad (averageLaw L q)).map helperRead) ((ref i).map helperPart)
      (some (i, countableCode m))
    rwa [lintegral_map (measurable_of_countable _) (measurable_of_countable _)] at h2
  have hsum : ∀ S ⊆ L, (∀ i ∈ S, ∀ j ∈ S, i < j → i + m ≤ j) →
      (∀ i ∈ S, ∀ᵐ R ∂q i, h i (mainContents R) (helperPart R) < ∞) ∧
      ∑ i ∈ S, ∫⁻ R, lg (h i (mainContents R) (helperPart R)) ∂q i ≤
        ENNReal.ofReal ((U+1) * (s n).N + V * S.card) := by
    intro S hS hsp
    obtain ⟨g1,g2⟩ := sum_lg _ S _ (fun i => measurable_of_countable _) (by positivity)
      (h1 S hS hsp h hmean)
    refine ⟨fun i hi => (level_read c buffers s interval e a n i (h i)).1 (g1 i hi), ?_⟩
    refine ((Finset.sum_le_sum fun i _ =>
      (level_read c buffers s interval e a n i (h i)).2).trans g2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    linarith
  have hcost := helper_cost L q ref hq1 hrp (fun i _ k w => reference_ind e _ _ k w)
    (fun i hi => (hsum {i} (by simpa using hi) (by
      intro x hx y hy hxy
      rw [Finset.mem_singleton] at hx hy
      omega)).1 i (by simp))
  refine hcost.trans (add_le_add le_rfl (add_le_add (add_le_add le_rfl ?_) le_rfl))
  exact P1398.average_classes L hm _ (by linarith) hV0 hκ hN' hL fun S hSL hS => (hsum S hSL hS).2

#print axioms Gap4_of

end CriticalFK.P1400

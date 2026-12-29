import CriticalFK.P576Half
import CriticalFK.P575PlanDefs

/-! The windows of the accessible helper run have the raw reference as reference measure. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

/-- What an accessible run is. -/
lemma accessible_spec {d : ℕ} {x : BaseReading d} (h : (passageOf x).accessible = true) :
    S20.ExactlyOnePositive x.main ∧ (passageOf x).earlierConsumption = false ∧
    ∃ k, ((P575.selected x).helper k).available = true ∧
      (passageOf x).helper = ((P575.selected x).helper k).record ∧
      (passageOf x).helperStartPerimeter = ((P575.selected x).helper k).perimeter ∧
      (passageOf x).helperExecutedTime = ((P575.selected x).helper k).executed := by
  have h' : (decide (S20.ExactlyOnePositive x.main) &&
      (((nearHelper (P575.selected x)).map (P575.selected x).helper).getD noReading).available &&
      (interferingHelper (P575.selected x)).isNone) = true := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨h1,h2⟩,h3⟩ := h'
  have h4 : (passageOf x).earlierConsumption =
      (interferingHelper (P575.selected x)).isSome := rfl
  refine ⟨h1,?_,?_⟩
  · rw [h4]; simpa using h3
  · cases hn : nearHelper (P575.selected x) with
    | none => rw [hn] at h2; exact absurd h2 (by simp [noReading])
    | some k =>
      rw [hn] at h2
      refine ⟨k,h2,?_,?_,?_⟩
      · show (((nearHelper (P575.selected x)).map (P575.selected x).helper).getD noReading).record = _
        rw [hn]; rfl
      · show (((nearHelper (P575.selected x)).map (P575.selected x).helper).getD
          noReading).perimeter = _
        rw [hn]; rfl
      · show (((nearHelper (P575.selected x)).map (P575.selected x).helper).getD
          noReading).executed = _
        rw [hn]; rfl

/-- Position and window as they are stored in the observation. -/
def stored (j : ℕ) (z : Plane × VectorPath) : S20.HelperWindowObservation :=
  (z.1, fun t a => z.2 (min t (S20.windowDuration j)) a)

lemma measurable_stored (j : ℕ) : Measurable (stored j) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun t => measurable_pi_iff.mpr fun a =>
    (EuclideanSpace.proj a).continuous.measurable.comp
      ((GMCTilings.CadlagPath.measurable_eval _).comp measurable_snd))

lemma stored_cut (j : ℕ) (p : Plane) (z : VectorPath) :
    stored j (p, cut (j+1) z) = stored j (p,z) := by
  unfold stored
  refine Prod.ext rfl (funext fun t => funext fun a => ?_)
  dsimp only
  rw [cut_eq]
  have h1 : ((min t (S20.windowDuration j) : ℝ≥0) : ℝ) ≤ S20.windowDuration j :=
    NNReal.coe_le_coe.mpr (min_le_right _ _)
  refine h1.trans ?_
  unfold S20.windowDuration
  rw [Real.coe_toNNReal']
  exact max_le (winLen_le j) (Nat.cast_nonneg _)

lemma stored_null (j : ℕ) {A : Set S20.HelperWindowObservation} (hA : MeasurableSet A)
    (h : S20.rawHelperWindowReference j A = 0) : pairRef (j+1) (stored j ⁻¹' A) = 0 := by
  have h1 : S20.rawHelperWindowReference j =
      ((volume : Measure Plane).prod rawVectorLaw).map (stored j) := rfl
  rw [h1, Measure.map_apply (measurable_stored j) hA] at h
  have h2 : pairRef (j+1) = ((volume : Measure Plane).prod rawVectorLaw).map
      (Prod.map id (cut (j+1))) := by
    unfold pairRef limLaw
    rw [← Measure.map_prod_map _ _ measurable_id (continuous_cut (j+1)).measurable, Measure.map_id]
  rw [h2, Measure.map_apply (measurable_id.prodMap (continuous_cut (j+1)).measurable)
    (measurable_stored j hA)]
  convert h using 2
  ext ⟨p,z⟩
  show stored j (p, cut (j+1) z) ∈ A ↔ stored j (p,z) ∈ A
  rw [stored_cut]

lemma local_eq (w : S20.TangentRecord) (j : ℕ) : S20.localHelperWindow w j =
    stored j ((fun i => (w.offsets j true i).toReal), w.windows j true) := rfl

lemma measurable_local (j : ℕ) : Measurable fun w : S20.TangentRecord => S20.localHelperWindow w j :=
  (measurable_stored j).comp ((measurable_pi_iff.mpr fun i =>
    measurable_ereal_toReal.comp (measurable_offsets j true i)).prodMk (measurable_windows j true))

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}

theorem window_absolutelyContinuous (hs : S20.AdmissibleSequence c s)
    (hl : LiftFacts c buffers s interval)
    {C : ℝ≥0∞} (hC : C < ∞) {p₀ : ℕ} (hF : Fresh C p₀)
    (hν : IsPassageExtraction c buffers s interval φ ν) (a : Fin c.moment) (j : ℕ) (M : ℝ) :
    S20.helperWindowLaw (passageSystem c buffers s interval φ ν a) j M ≪
      S20.rawHelperWindowReference j := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
  have hob := P575.measurable_observationTuple
  have hhm : Measurable S20.PassageObservation.helper := hob.snd.fst
  have hloc : Measurable fun x : S20.PassageObservation => S20.localHelperWindow x.helper j :=
    (measurable_local j).comp hhm
  have hm : Measurable fun w : PassageArray c.moment => passageOf (w 0 a) :=
    measurable_passageOf.comp (P575.measurable_base 0 a)
  set N : Set S20.PassageObservation := {x | x.accessible = true ∧
    (∀ i, x.helper.offsets j true i ∈ ({⊥,⊤}ᶜ : Set EReal)) ∧
    S20.localHelperWindow x.helper j ∈ A} with hN
  have hNm : MeasurableSet N := by
    refine (hob.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (measurableSet_singleton true)).inter
      (MeasurableSet.inter (s₁ := {x : S20.PassageObservation |
        ∀ i, x.helper.offsets j true i ∈ ({⊥,⊤}ᶜ : Set EReal)}) ?_ (hloc hA))
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurable_offsets j true i).comp hhm)
      (Set.toFinite ({⊥,⊤} : Set EReal)).measurableSet.compl
  unfold S20.helperWindowLaw
  rw [Measure.map_apply hloc hA, Measure.restrict_apply (hloc hA)]
  refine measure_mono_null (t := N) ?_ ?_
  · rintro x ⟨hx,hacc,-,hbd⟩
    refine ⟨hacc,fun i => ?_,hx⟩
    obtain ⟨h1,h2⟩ := hbd true i
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · intro h3; rw [h3] at h1
      exact absurd (le_bot_iff.mp h1) (by rw [← EReal.coe_neg]; exact EReal.coe_ne_bot _)
    · intro h3; rw [h3] at h2
      exact EReal.coe_ne_top _ (top_le_iff.mp h2)
  · show (ν.map fun w => passageOf (w 0 a)) N = 0
    rw [Measure.map_apply hm hNm]
    have hall : ν (⋃ (i : Fin 2) (b : Bool) (k : Fin (2*c.moment)),
        {w | helperAt a i b k 0 w ∈ FiniteAt j ∧
          pairOf j (j+1) (helperAt a i b k 0 w) ∈ stored j ⁻¹' A}) = 0 := by
      simp only [measure_iUnion_null_iff]
      exact fun i b k => pair_null hs hl hC hF hν 0 a i b k j (j+1) (measurable_stored j hA)
        (stored_null j hA hA0)
    refine measure_mono_null ?_ hall
    rintro w ⟨hacc,hoff,hwin⟩
    obtain ⟨-,-,k,hav,hrec,-⟩ := accessible_spec hacc
    simp only [mem_iUnion]
    refine ⟨_,_,k,⟨hav,fun i => ?_⟩,?_⟩
    · have := hoff i
      rw [hrec] at this; exact this
    · show stored j (_, cut (j+1) _) ∈ A
      rw [stored_cut, ← local_eq]
      rw [hrec] at hwin; exact hwin

end CriticalFK.P576

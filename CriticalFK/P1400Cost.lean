import CriticalFK.P1400Entropy
import CriticalFK.P1400Read
import CriticalFK.P1398Entropy

/-! P1400: chain rule for the helper entries of a padded record. The cost is an average over
the levels of logarithms of densities; no kernel is conditioned. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal Classical
namespace CriticalFK.P1400
open I01 P577

abbrev noHelper : HelperPart := ⟨none,0⟩
instance : Nonempty HelperPart := ⟨noHelper⟩

/-- Stage 2 and the helper entries of a padded record. -/
def helperRead (x : PaddedRecord) : CodedRecord × HelperPart :=
  (stageRead 2 x, (x.map fun z => helperPart z.2).getD noHelper)

def joinHelper (x : CodedRecord × HelperPart) : CodedRecord :=
  x.1.map fun z => (z.1, countableCode (((countableDecode z.2).getD
    (mainContents (S20.emptyRecord S20.DiskPayload)), x.2.block, x.2.offsets) : HelperWords))

lemma join_helper (x : PaddedRecord) : joinHelper (helperRead x) = stageRead 3 x := by
  cases x with
  | none => rfl
  | some z =>
    simp only [joinHelper, helperRead, stageRead, Option.map_some, stageCode, countableDecode_code,
      Option.getD_some]
    rfl

abbrev mainCode (R : PassageRecord) : ℕ := stageCode 2 R

lemma read_some (ν : Measure LocatedRecord) (i : ℤ) (k : ℕ) (w : HelperPart) :
    (pad ν).map helperRead {(some (i,k),w)} =
      ν {z | z.1 = i ∧ (mainCode z.2 = k ∧ helperPart z.2 = w)} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), ← P1398.pad_pred]
  congr 1; ext x
  rcases x with _ | ⟨j,R⟩ <;> simp [helperRead, stageRead, and_assoc]

lemma code_some (ν : Measure LocatedRecord) (i : ℤ) (k : ℕ) :
    (pad ν).map (stageRead 2) {some (i,k)} = ν {z | z.1 = i ∧ mainCode z.2 = k} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), ← P1398.pad_pred]
  congr 1; ext x
  rcases x with _ | ⟨j,R⟩ <;> simp [stageRead]

lemma read_none (ν : Measure LocatedRecord) (w : HelperPart) :
    (pad ν).map helperRead {(none,w)} =
      (pad ν).map (stageRead 2) {none} * Measure.dirac noHelper {w} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases ho : w = noHelper
  · subst ho
    simp only [indicator_of_mem (mem_singleton noHelper), Pi.one_apply, mul_one]
    congr 1; ext x; cases x <;> simp [helperRead, stageRead]
  · rw [indicator_of_notMem (by simpa using Ne.symm ho), mul_zero]
    convert measure_empty (μ := pad ν)
    ext x; cases x <;> simp [helperRead, stageRead, Ne.symm ho]

lemma read_lintegral (ν : Measure LocatedRecord) (F : CodedRecord × HelperPart → ℝ≥0∞) :
    ∫⁻ x, F x ∂(pad ν).map helperRead =
      (1 - ν univ) * F (none,noHelper) + ∫⁻ z, F (helperRead (some z)) ∂ν := by
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _), pad,
    lintegral_add_measure, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_smul_measure, lintegral_dirac, add_comm]
  rfl

/-- Density of the helper entries, given the level and the main contents. -/
def hdens (Q : Measure (CodedRecord × HelperPart)) (β : ℤ → Measure HelperPart) (i : ℤ)
    (m : MainContents) (w : HelperPart) : ℝ≥0∞ :=
  Q {(some (i, countableCode m), w)} / (Q.fst {some (i, countableCode m)} * β i {w})

theorem helper_cost (L : Finset ℤ) (q ref : ℤ → Measure PassageRecord)
    (hq : ∀ i ∈ L, q i univ ≤ 1) (href : ∀ i, IsProbabilityMeasure (ref i))
    (hind : ∀ i ∈ L, ∀ k w, ref i {R | mainCode R = k ∧ helperPart R = w} =
      ref i {R | mainCode R = k} * (ref i).map helperPart {w})
    (hfin : ∀ i ∈ L, ∀ᵐ R ∂q i, hdens ((pad (averageLaw L q)).map helperRead)
      (fun i => (ref i).map helperPart) i (mainContents R) (helperPart R) < ∞) :
    S20.entropy ((pad (averageLaw L q)).map (stageRead 3))
        ((pad ((1/2 : ℝ≥0∞) • averageLaw L ref)).map (stageRead 3)) ≤
      S20.entropy ((pad (averageLaw L q)).map (stageRead 2))
        ((pad ((1/2 : ℝ≥0∞) • averageLaw L ref)).map (stageRead 2)) +
      (ENNReal.ofReal (Real.log 2) + (∑ i ∈ L, ∫⁻ R,
        lg (hdens ((pad (averageLaw L q)).map helperRead) (fun i => (ref i).map helperPart) i
          (mainContents R) (helperPart R)) ∂q i) / (L.card : ℝ≥0∞) + 1) := by
  set ν := averageLaw L q with hν
  set π := (1/2 : ℝ≥0∞) • averageLaw L ref with hπ
  set β : ℤ → Measure HelperPart := fun i => (ref i).map helperPart with hβ
  have hν1 : ν univ ≤ 1 := averageLaw_univ_le L q hq
  have hπ1 : π univ ≤ 1 := by
    rw [hπ, Measure.smul_apply, smul_eq_mul]
    exact mul_le_one' (by norm_num) (averageLaw_univ_le L ref fun i _ => prob_le_one)
  have i1 := pad_probability ν hν1
  have i2 := pad_probability π hπ1
  have pm : ∀ {X Y : Type} [MeasurableSpace X] [Countable X] [DiscreteMeasurableSpace X]
      [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
      (g : X → Y), IsProbabilityMeasure (μ.map g) := fun μ _ g =>
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have j1 := pm (pad ν) helperRead
  have j2 := pm (pad π) helperRead
  have j3 := pm (pad π) (stageRead 2)
  let κ : Kernel CodedRecord HelperPart := Kernel.ofFunOfCountable fun y =>
    match y with
    | none => Measure.dirac noHelper
    | some z => β z.1
  have hκ : IsMarkovKernel κ := ⟨fun y => by
    cases y with
    | none => exact (inferInstance : IsProbabilityMeasure (Measure.dirac noHelper))
    | some z => exact pm (ref z.1) helperPart⟩
  set Qh := (pad ν).map helperRead with hQh
  have hfst : Qh.fst = (pad ν).map (stageRead 2) := by
    rw [hQh, Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _)]; rfl
  have hP : (pad π).map helperRead = (pad π).map (stageRead 2) ⊗ₘ κ := by
    refine Measure.ext_of_singleton ?_
    rintro ⟨y,w⟩
    rw [P1398.compProd_singleton]
    cases y with
    | none => exact read_none π w
    | some z =>
      obtain ⟨i,k⟩ := z
      rw [read_some, code_some]
      change _ = _ * β i {w}
      simp only [hπ, Measure.smul_apply, smul_eq_mul]
      rw [P1398.average_level L ref i fun R => mainCode R = k ∧ helperPart R = w,
        P1398.average_level L ref i fun R => mainCode R = k]
      split_ifs with hi
      · rw [hind i hi]; simp only [div_eq_mul_inv]; ring
      · simp
  -- the ratio of the two laws
  have hnone : ∀ w, Qh {(none,w)} / (Qh.fst ⊗ₘ κ) {(none,w)} ≤ 1 := by
    intro w
    rw [P1398.compProd_singleton, hfst]
    change _ / (_ * Measure.dirac noHelper {w}) ≤ 1
    rw [hQh, read_none]
    exact ENNReal.div_self_le_one
  have hsome : ∀ i (m : MainContents) w, Qh {(some (i,countableCode m),w)} /
      (Qh.fst ⊗ₘ κ) {(some (i,countableCode m),w)} = hdens Qh β i m w := by
    intro i m w
    rw [P1398.compProd_singleton]; rfl
  have hae : ∀ᵐ x ∂Qh, Qh {x} / (Qh.fst ⊗ₘ κ) {x} < ∞ := by
    rw [ae_iff_of_countable]
    rintro ⟨y,w⟩ hx
    cases y with
    | none => exact (hnone w).trans_lt ENNReal.one_lt_top
    | some z =>
      obtain ⟨i,k⟩ := z
      rw [hQh, read_some, hν, P1398.average_level L q i
        fun R => mainCode R = k ∧ helperPart R = w] at hx
      split_ifs at hx with hi
      · have h0 : q i {R | mainCode R = k ∧ helperPart R = w} ≠ 0 := fun h => hx (by simp [h])
        by_contra hn
        refine h0 (measure_mono_null ?_ (ae_iff.1 (hfin i hi)))
        rintro R ⟨rfl,rfl⟩
        intro hlt
        exact hn ((hsome i (mainContents R) (helperPart R)).trans_lt hlt)
      · exact absurd rfl hx
  have h1 := klDiv_split Qh ((pad π).map (stageRead 2)) κ
  have h3 := klDiv_le_lg Qh (Qh.fst ⊗ₘ κ) hae
  rw [← hP, hfst] at h1
  have h2 := klDiv_map_le Qh ((pad π).map helperRead) (measurable_of_countable joinHelper)
  rw [hQh, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    show joinHelper ∘ helperRead = stageRead 3 from funext join_helper, ← hQh] at h2
  refine h2.trans (h1.le.trans (add_le_add le_rfl ?_))
  rw [← hfst]
  refine h3.trans (add_le_add ?_ le_rfl)
  refine (read_lintegral ν _).le.trans ?_
  refine add_le_add ?_ (le_of_eq ?_)
  · refine (mul_le_of_le_one_left' tsub_le_self).trans ?_
    unfold lg
    refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) ?_)
    have h5 := ENNReal.toReal_mono ENNReal.one_ne_top (hnone noHelper)
    rw [ENNReal.toReal_one] at h5
    linarith
  · rw [hν, P1398.average_lintegral]
    congr 1
    refine Finset.sum_congr rfl fun i hi => lintegral_congr fun R => ?_
    exact congrArg lg (hsome i (mainContents R) (helperPart R))

end CriticalFK.P1400

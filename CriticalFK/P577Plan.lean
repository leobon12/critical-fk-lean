import CriticalFK.P577Reading
import CriticalFK.P577RecordLaws
import CriticalFK.P395Binary

/-! Finite level mixtures and probability padding. The regular part is never
renormalized: its missing mass goes to a separate dummy atom. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal BigOperators Topology
namespace CriticalFK.P577
open I01

abbrev LocatedRecord := ℤ × PassageRecord
abbrev PaddedRecord := Option LocatedRecord
instance : MeasurableSpace PaddedRecord := ⊤
instance : DiscreteMeasurableSpace PaddedRecord := ⟨fun _ => trivial⟩

def averageLaw (L : Finset ℤ) (μ : ℤ → Measure PassageRecord) : Measure LocatedRecord :=
  (L.card : ℝ≥0∞)⁻¹ • ∑ i ∈ L, (μ i).map (Prod.mk i)

def pad (μ : Measure LocatedRecord) : Measure PaddedRecord :=
  μ.map some + (1 - μ univ) • Measure.dirac none

theorem averageLaw_apply (L : Finset ℤ) (μ : ℤ → Measure PassageRecord)
    (A : Set LocatedRecord) :
    averageLaw L μ A = (∑ i ∈ L, μ i (Prod.mk i ⁻¹' A)) / (L.card : ℝ≥0∞) := by
  simp only [averageLaw, Measure.smul_apply, Measure.finsetSum_apply,
    Measure.map_apply (measurable_of_countable _) (show MeasurableSet A from .of_discrete),
    smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem averageLaw_le (L : Finset ℤ) (μ : ℤ → Measure PassageRecord)
    (A : Set LocatedRecord) (b : ℝ≥0∞) (hb : ∀ i ∈ L, μ i (Prod.mk i ⁻¹' A) ≤ b) :
    averageLaw L μ A ≤ b := by
  rw [averageLaw_apply]
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp
  · calc
      (∑ i ∈ L, μ i (Prod.mk i ⁻¹' A)) / (L.card : ℝ≥0∞)
          ≤ (∑ _i ∈ L, b) / (L.card : ℝ≥0∞) := by
            simp only [div_eq_mul_inv]
            gcongr
            exact hb _ ‹_ ∈ L›
      _ = b := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [div_eq_mul_inv]
        calc (L.card : ℝ≥0∞) * b * (L.card : ℝ≥0∞)⁻¹ =
            b * ((L.card : ℝ≥0∞)⁻¹ * L.card) := by ac_rfl
          _ = b := by rw [ENNReal.inv_mul_cancel (by simpa using hL.ne_empty) (by simp), mul_one]

theorem averageLaw_univ_le (L : Finset ℤ) (μ : ℤ → Measure PassageRecord)
    (hμ : ∀ i ∈ L, μ i univ ≤ 1) : averageLaw L μ univ ≤ 1 :=
  averageLaw_le L μ univ 1 (by simpa using hμ)

theorem pad_probability (μ : Measure LocatedRecord) (hμ : μ univ ≤ 1) :
    IsProbabilityMeasure (pad μ) := by
  constructor
  simp only [pad, Measure.add_apply, Measure.map_apply (measurable_of_countable _) .univ,
    preimage_univ, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact add_tsub_cancel_of_le hμ

theorem pad_some (μ : Measure LocatedRecord) (A : Set LocatedRecord) :
    pad μ (some '' A) = μ A := by
  have hA : MeasurableSet (some '' A : Set PaddedRecord) := .of_discrete
  rw [pad, Measure.add_apply, Measure.map_apply (measurable_of_countable _) hA,
    Measure.smul_apply, Measure.dirac_apply' _ hA]
  simp only [Set.preimage_image_eq _ (Option.some_injective _)]
  simp

def Q (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (e : PassageCase)
    (a : Fin c.moment) (n : ℕ) : Measure PaddedRecord :=
  pad (averageLaw (S20.logLevels c (s n)) fun i =>
    (liftedRecords c buffers s interval e a n i).restrict
      {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R})

def P (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (e : PassageCase)
    (n : ℕ) : Measure PaddedRecord :=
  pad ((1 / 2 : ℝ≥0∞) • averageLaw (S20.logLevels c (s n)) fun i =>
    referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i))

theorem Q_probability {c : S20.ScaleParameters} {buffers : S19.Buffers}
    {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}
    (hf : PersistentFailure c buffers s interval) (e : PassageCase) (a : Fin c.moment) (n : ℕ) :
    IsProbabilityMeasure (Q c buffers s interval e a n) := by
  apply pad_probability
  apply averageLaw_univ_le
  intro i _
  exact (Measure.restrict_le_self univ).trans (liftedRecords_le_one hf e a n i)

theorem P_probability (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters)
    (e : PassageCase) (n : ℕ) : IsProbabilityMeasure (P c s e n) := by
  apply pad_probability
  rw [Measure.smul_apply, smul_eq_mul]
  apply mul_le_one₀ (by norm_num) (by positivity)
  apply averageLaw_univ_le
  intro i _
  have := referenceRecord_probability e (levelTime c (s n) i) (levelPerimeter c (s n) i)
  exact prob_le_one

theorem nullTransfer_eventually {X : Type} [MeasurableSpace X] (Q P : ℕ → Measure X)
    (hQ : ∀ n, IsProbabilityMeasure (Q n)) (hP : ∀ n, IsProbabilityMeasure (P n))
    (hH : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n in atTop, S20.entropy (Q n) (P n) ≤ C) :
    S20.NullTransfer Q P := by
  obtain ⟨C,hC,hH⟩ := hH
  let Q' := fun n => if S20.entropy (Q n) (P n) ≤ C then Q n else P n
  have hQ' : ∀ n, IsProbabilityMeasure (Q' n) := by
    intro n; dsimp [Q']; split_ifs <;> infer_instance
  have hH' : ∀ n, S20.entropy (Q' n) (P n) ≤ C := by
    intro n; dsimp [Q']; split_ifs with h
    · exact h
    · simp [InformationTheory.klDiv_self]
  have ht := P395.U10_4_binary_of.2 Q' P hQ' hP ⟨C,hC,hH'⟩
  intro A hA hlim
  apply (ht A hA hlim).congr'
  filter_upwards [hH] with n hn
  simp [Q',hn]

theorem transfer_of_entropy
    {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
    {interval : ℕ → ℕ} {e : PassageCase} {a : Fin c.moment}
    (hf : PersistentFailure c buffers s interval)
    (hH : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n in atTop,
      S20.entropy (Q c buffers s interval e a n) (P c s e n) ≤ C)
    (B : ℕ → ℤ → Set PassageRecord)
    (hB : ∀ n i, B n i ⊆ {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R})
    (hlim : Tendsto (fun n => ⨆ i ∈ S20.logLevels c (s n),
      referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) (B n i)) atTop (𝓝 0)) :
    Tendsto (fun n => levelAverage c (s n) fun i =>
      liftedRecords c buffers s interval e a n i (B n i)) atTop (𝓝 0) := by
  let A : ℕ → Set LocatedRecord := fun n => {z | z.2 ∈ B n z.1}
  have hp : Tendsto (fun n => P c s e n (some '' A n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
    intro n
    change pad ((1 / 2 : ℝ≥0∞) • averageLaw (S20.logLevels c (s n))
      (fun i => referenceRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i)))
      (some '' A n) ≤ _
    rw [pad_some, Measure.smul_apply, smul_eq_mul]
    apply le_trans (mul_le_of_le_one_left' (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1))
    apply averageLaw_le
    intro i hi
    exact le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  have hq := nullTransfer_eventually _ _ (Q_probability hf e a) (P_probability c s e) hH
    (fun n => some '' A n) (fun _ => .of_discrete) hp
  convert hq using 1
  ext n
  rw [Q, pad_some, averageLaw_apply]
  unfold levelAverage
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.restrict_apply (show MeasurableSet (Prod.mk i ⁻¹' A n) from .of_discrete)]
  exact congrArg (liftedRecords c buffers s interval e a n i) (Set.inter_eq_left.2 (hB n i)).symm

end CriticalFK.P577

/-! Five concrete revelations of a single retained record. All encodings are
injective encodings of countable tuples; they carry no probabilistic assumptions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
namespace CriticalFK.P577
open I01

abbrev CodedRecord := Option (ℤ × ℕ)
instance : MeasurableSpace CodedRecord := ⊤
instance : DiscreteMeasurableSpace CodedRecord := ⟨fun _ => trivial⟩

def countableCode {X : Type} [Countable X] : X → ℕ :=
  @Encodable.encode X (Encodable.ofCountable X)

def countableDecode {X : Type} [Countable X] : ℕ → Option X :=
  @Encodable.decode X (Encodable.ofCountable X)

theorem countableDecode_code {X : Type} [Countable X] (x : X) :
    countableDecode (countableCode x) = some x :=
  @Encodable.encodek X (Encodable.ofCountable X) x

abbrev PrimitiveBlock := ℤ × List S08.RawMove

def primitiveBlock (b : S20.RawBlock S20.DiskPayload) : PrimitiveBlock :=
  (b.first, b.moves.map fun m => S08.forgetStep m.step)

abbrev MainWords := PrimitiveBlock × PrimitiveBlock × S20.RecordTags
abbrev MainOffsets := MainWords × (Fin 2 → Fin 2 → ℤ)
abbrev MainContents := S20.RawBlock S20.DiskPayload × S20.RawBlock S20.DiskPayload ×
  (Fin 2 → Fin 2 → ℤ) × Option (S20.SeamChunk × S20.SeamChunk) × List (List ℕ) × S20.RecordTags
abbrev HelperWords := MainContents × Option PrimitiveBlock × (Fin 2 → ℤ)

def mainWords (R : PassageRecord) : MainWords :=
  (primitiveBlock R.before, primitiveBlock R.after, R.tags)
def mainOffsets (R : PassageRecord) : MainOffsets := (mainWords R, R.mainOffsets)
def mainContents (R : PassageRecord) : MainContents :=
  (R.before, R.after, R.mainOffsets, R.seam, R.directIntervals, R.tags)
def helperWords (R : PassageRecord) : HelperWords :=
  (mainContents R, R.helper.map primitiveBlock, R.helperOffsets)

/-- Stages 0,1,2,3,4: primitive main words; their four offsets; full main
contents and seams; primitive helper word and its two offsets; the full record. -/
def stageCode (k : ℕ) (R : PassageRecord) : ℕ :=
  match k with
  | 0 => countableCode (mainWords R)
  | 1 => countableCode (mainOffsets R)
  | 2 => countableCode (mainContents R)
  | 3 => countableCode (helperWords R)
  | _ => countableCode R

def stageRead (k : ℕ) : PaddedRecord → CodedRecord :=
  Option.map fun z => (z.1, stageCode k z.2)

def stageEntropy (k : ℕ) (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (e : PassageCase)
    (a : Fin c.moment) (n : ℕ) : ℝ≥0∞ :=
  S20.entropy ((Q c buffers s interval e a n).map (stageRead k))
    ((P c s e n).map (stageRead k))

def recover : CodedRecord → PaddedRecord :=
  Option.map fun z => (z.1, (countableDecode z.2).getD (S20.emptyRecord S20.DiskPayload))

theorem recover_stageRead (x : PaddedRecord) : recover (stageRead 4 x) = x := by
  cases x with
  | none => rfl
  | some z => simp [recover, stageRead, stageCode, countableDecode_code]

theorem entropy_le_stage4 {c : S20.ScaleParameters} {buffers : S19.Buffers}
    {s : ℕ → S20.LargeParameters} {interval : ℕ → ℕ}
    (hf : PersistentFailure c buffers s interval) (e : PassageCase) (a : Fin c.moment) (n : ℕ) :
    S20.entropy (Q c buffers s interval e a n) (P c s e n) ≤
      stageEntropy 4 c buffers s interval e a n := by
  have := Q_probability hf e a n
  have := P_probability c s e n
  have hQ : IsProbabilityMeasure ((Q c buffers s interval e a n).map (stageRead 4)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have hP : IsProbabilityMeasure ((P c s e n).map (stageRead 4)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have h := InformationTheory.klDiv_map_le ((Q c buffers s interval e a n).map (stageRead 4))
    ((P c s e n).map (stageRead 4)) (measurable_of_countable recover)
  unfold stageEntropy S20.entropy
  simpa only [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    show recover ∘ stageRead 4 = id from funext recover_stageRead, Measure.map_id] using h

end CriticalFK.P577

/-! Remaining actual-exploration estimates for L10.14. Each gap concerns one
revelation only. No gap assumes another gap, and the last stage keeps the entire
record, not just its perimeter, area, or primitive walk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology
namespace CriticalFK.P577
open I01

/-- Primitive main words on separated annular blocks. Use HelperRawAdmissible,
P395.U10_3_liftEntropy_of, disjoint block products and entropy superadditivity;
P398 supplies the number of levels and the bounded residue-class splitting.
Only the two primitive words and fixed tags are revealed (stage 0).
Keep the regular/buffer mask as a dummy, without conditioning on it.
Estimated 350--500 lines, in addition to the proved averaging lemmas above. -/
def Gap1 : Prop := ForFailure fun c buffers s interval =>
  ∀ (e : PassageCase) (a : Fin c.moment), e.Valid c.moment →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n in atTop,
      stageEntropy 0 c buffers s interval e a n ≤ C

/-- Add the four main offsets to the primitive words, before revealing the
full main walk. Apply RawJointUpperMass (P393) jointly to the disjoint inner
gaps on each spaced list; the box factors cost only a constant per level.
Use P395.U10_4_entropy_of on the whole list and divide by the level count.
This is an extension bound, so it does not assume Gap1 or subtract infinities. -/
def Gap2 : Prop := ForFailure fun c buffers s interval =>
  ∀ (e : PassageCase) (a : Fin c.moment), e.Valid c.moment →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n in atTop,
      stageEntropy 1 c buffers s interval e a n ≤
        stageEntropy 0 c buffers s interval e a n + C

/-- Add complete main-block contents and the two designated seam chunks.
Use the full primitive word only as a richer prior; P395.U10_4_conflicts_of
separates aperture queries from retained blocks. Repeated seam chunks must
be disjoint. U10_3_ring bounds the joint positive log tilt, including tails;
then P395.U10_4_entropy_of gives the stage-1 to stage-2 extension cost. -/
def Gap3 : Prop := ForFailure fun c buffers s interval =>
  ∀ (e : PassageCase) (a : Fin c.moment), e.Valid c.moment →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n in atTop,
      stageEntropy 2 c buffers s interval e a n ≤
        stageEntropy 1 c buffers s interval e a n + C

/-- Add the current helper's primitive word and two noisy anchor offsets.
For the fixed prescription use U10_3_helpers_actual: earlier word histories
may enter the prior, earlier complete helper payloads may not. P574.fresh
handles tails; RawJointUpperMass smooths both translations jointly, uniformly
in the prior anchors. Compare the entire spaced list once with P395Kernel.
Estimated 500--600 lines, using P574OneChild/P574Levels for the reveal order. -/
def Gap4 : Prop := ForFailure fun c buffers s interval =>
  ∀ (e : PassageCase) (a : Fin c.moment), e.Valid c.moment →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n in atTop,
      stageEntropy 3 c buffers s interval e a n ≤
        stageEntropy 2 c buffers s interval e a n + C

/-- Add the current helper's full marked moves and detached fillings.
The unused-interior clause of U10_3_helpers_actual supplies the conditional
raw filling kernel; verify that the prior used here has not revealed those
interiors. Query each retained filling once within a spaced list and use
P395.U10_4_entropy_of. No joint law for different helper payloads is asserted. -/
def Gap5 : Prop := ForFailure fun c buffers s interval =>
  ∀ (e : PassageCase) (a : Fin c.moment), e.Valid c.moment →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ n in atTop,
      stageEntropy 4 c buffers s interval e a n ≤
        stageEntropy 3 c buffers s interval e a n + C

theorem L10_14_actual_plan (h1 : CriticalFK.P577.Gap1) (h2 : CriticalFK.P577.Gap2)
    (h3 : CriticalFK.P577.Gap3) (h4 : CriticalFK.P577.Gap4) (h5 : CriticalFK.P577.Gap5) :
    CriticalFK.I01.L10_14_actual := by
  intro c buffers s interval hb hs hf e a he B hB hlim
  obtain ⟨C1,hC1,hE1⟩ := h1 c buffers s interval hb hs hf e a he
  obtain ⟨C2,hC2,hE2⟩ := h2 c buffers s interval hb hs hf e a he
  obtain ⟨C3,hC3,hE3⟩ := h3 c buffers s interval hb hs hf e a he
  obtain ⟨C4,hC4,hE4⟩ := h4 c buffers s interval hb hs hf e a he
  obtain ⟨C5,hC5,hE5⟩ := h5 c buffers s interval hb hs hf e a he
  apply transfer_of_entropy hf _ B hB hlim
  refine ⟨C1 + C2 + C3 + C4 + C5, ?_, ?_⟩
  · exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨ENNReal.add_lt_top.2 ⟨hC1,hC2⟩,hC3⟩,hC4⟩,hC5⟩
  · filter_upwards [hE1,hE2,hE3,hE4,hE5] with n hn1 hn2 hn3 hn4 hn5
    have h12 := hn2.trans (add_le_add hn1 le_rfl)
    have h123 := hn3.trans (add_le_add h12 le_rfl)
    have h1234 := hn4.trans (add_le_add h123 le_rfl)
    exact (entropy_le_stage4 hf e a n).trans (hn5.trans (add_le_add h1234 le_rfl))

#print axioms L10_14_actual_plan

end CriticalFK.P577

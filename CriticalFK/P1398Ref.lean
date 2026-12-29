import CriticalFK.P577RecordLaws
import CriticalFK.P577Plan
import CriticalFK.P1398Scales

/-! In the elementary reference the main offsets are uniform in a box and independent of the
primitive words; regular records have their offsets in this box. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
namespace CriticalFK.P1398
open I01 P577

lemma factors_probability (e : PassageCase) (r P : ℝ) :
    (∀ j, IsProbabilityMeasure ((referenceFactors e r P).block j)) ∧
    (∀ j, IsProbabilityMeasure ((referenceFactors e r P).offset j)) ∧
    IsProbabilityMeasure (referenceFactors e r P).seam ∧
    (referenceFactors e r P).tags = Measure.dirac e.tags := by
  refine ⟨fun j => ?_, fun j => ?_, ?_, rfl⟩
  · have : IsProbabilityMeasure (S20.retainedMoveLaw plainMove) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        P397.markedContent_probability
    have h : ∀ a n, IsProbabilityMeasure (S20.blockLaw (S20.retainedMoveLaw plainMove) a n) :=
      fun a n => (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable _).aemeasurable).2 (by infer_instance)
    fin_cases j <;> exact h _ _
  · change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · exact P395.uniformOn_prob ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    · infer_instance
  · change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · have := chunkLaw_probability (seamFar e P - seamNear e P + 1) (-(seamFar e P : ℤ))
      have := chunkLaw_probability (seamFar e P - seamNear e P + 1) (seamNear e P)
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        (by infer_instance)
    · infer_instance

def readOff (x : Fin 6 → ℤ) : Fin 2 → Fin 2 → ℤ := fun i j => x ⟨2 * i.val + j.val, by omega⟩

/-- Law of the four main offsets in the reference. -/
def boxLaw (e : PassageCase) (r P : ℝ) : Measure (Fin 2 → Fin 2 → ℤ) :=
  (Measure.pi (referenceFactors e r P).offset).map readOff

instance boxLaw_probability (e : PassageCase) (r P : ℝ) : IsProbabilityMeasure (boxLaw e r P) := by
  have := (factors_probability e r P).2.1
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
    inferInstance

lemma ref_rectangle (e : PassageCase) (r P : ℝ) (k : ℕ) (p : (Fin 2 → Fin 2 → ℤ) → Prop) :
    referenceRecord e r P {R | stageCode 0 R = k ∧ p R.mainOffsets} =
      Measure.pi (referenceFactors e r P).block
        {w | countableCode ((primitiveBlock (w 0), primitiveBlock (w 1), e.tags) : MainWords) = k} *
      boxLaw e r P {o | p o} := by
  obtain ⟨h1,h2,h3,h4⟩ := factors_probability e r P
  have h5 : IsProbabilityMeasure (referenceFactors e r P).tags := by rw [h4]; infer_instance
  unfold referenceRecord boxLaw
  simp only
  rw [Measure.map_apply (measurable_of_countable _) .of_discrete,
    Measure.map_apply (measurable_of_countable _) .of_discrete, ← Measure.prod_prod]
  have hu : ∀ s : Set ((Fin 3 → S20.RawBlock S20.DiskPayload) × (Fin 6 → ℤ)),
      ((Measure.pi (referenceFactors e r P).block).prod (Measure.pi (referenceFactors e r P).offset)) s =
      (((Measure.pi (referenceFactors e r P).block).prod (Measure.pi (referenceFactors e r P).offset)).prod
        ((referenceFactors e r P).seam.prod (referenceFactors e r P).tags)) (s ×ˢ univ) := fun s => by
    rw [Measure.prod_prod, measure_univ, mul_one]
  rw [hu]
  have ht : ∀ᵐ t ∂(referenceFactors e r P).tags, t = e.tags := by
    rw [h4]
    exact (ae_dirac_iff (p := fun t => t = e.tags) (measurableSet_singleton e.tags)).2 rfl
  refine measure_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_snd.ae ht)] with z hz
  refine propext ?_
  change (countableCode ((primitiveBlock (z.1.1 0), primitiveBlock (z.1.1 1), z.2.2) : MainWords) = k ∧
    p (readOff z.1.2)) ↔ _
  rw [hz]
  exact ⟨fun h => ⟨⟨h.1,h.2⟩,trivial⟩, fun h => ⟨h.1.1,h.1.2⟩⟩

theorem ref_split (e : PassageCase) (r P : ℝ) (k : ℕ) (o : Fin 2 → Fin 2 → ℤ) :
    referenceRecord e r P {R | stageCode 0 R = k ∧ R.mainOffsets = o} =
      referenceRecord e r P {R | stageCode 0 R = k} * boxLaw e r P {o} := by
  have h1 := ref_rectangle e r P k (fun x => x = o)
  have h2 := ref_rectangle e r P k (fun _ => True)
  have h3 : {o : Fin 2 → Fin 2 → ℤ | True} = univ := by ext; simp
  rw [h3, measure_univ, mul_one] at h2
  simp only [and_true] at h2
  rw [h1, h2]
  rfl

lemma uniform_singleton {s : Finset ℤ} {a : ℤ} (h : a ∈ s) :
    S20.uniformOn s {a} = (s.card : ℝ≥0∞)⁻¹ := by
  simp only [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (fun h' => absurd h h')]
  simp

theorem box_singleton (e : PassageCase) (r P : ℝ) {o : Fin 2 → Fin 2 → ℤ}
    (h : ∀ i j, o i j ∈ Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P)) :
    boxLaw e r P {o} = ((boxCard e P : ℝ≥0∞)^4)⁻¹ := by
  have hp := (factors_probability e r P).2.1
  rw [boxLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton o)]
  have hs : readOff ⁻¹' {o} =
      Set.pi univ (![{o 0 0},{o 0 1},{o 1 0},{o 1 1},univ,univ] : Fin 6 → Set ℤ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, true_imp_iff,
      Fin.forall_fin_succ, funext_iff, readOff]
    simp
    tauto
  have hu : ∀ k : Fin 6, k.val < 4 → (referenceFactors e r P).offset k =
      S20.uniformOn (Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P)) := fun k hk => by
    change (if k.val < 4 ∨ e.hasHelper = true then _ else _) = _
    rw [ite_eq_left (Or.inl hk)]
  rw [hs, Measure.pi_pi, Fin.prod_univ_six, hu 0 (by decide), hu 1 (by decide), hu 2 (by decide),
    hu 3 (by decide)]
  change S20.uniformOn _ {o 0 0} * S20.uniformOn _ {o 0 1} * S20.uniformOn _ {o 1 0} *
    S20.uniformOn _ {o 1 1} * (referenceFactors e r P).offset 4 univ *
    (referenceFactors e r P).offset 5 univ = _
  rw [uniform_singleton (h _ _), uniform_singleton (h _ _), uniform_singleton (h _ _),
    uniform_singleton (h _ _), measure_univ, measure_univ, mul_one, mul_one,
    ENNReal.inv_pow]
  change _ = (((Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P)).card : ℝ≥0∞)⁻¹)^4
  ring

theorem regular_box {e : PassageCase} {r P : ℝ} {R : PassageRecord} (h : RegularRecord e r P R)
    (i j : Fin 2) : R.mainOffsets i j ∈
      Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P) := by
  have h8 := h.2.2.2.2.2.2.2.1
  have hv : |(R.mainOffsets i j : ℝ)| < (e.bound : ℝ) * P := by
    fin_cases i
    · simpa [cutValue, movesSum] using h8 ⟨j,false⟩ 0 (Nat.zero_le _)
    · simpa [cutValue, movesSum] using h8 ⟨j,true⟩ 0 (Nat.zero_le _)
  have h1 : (e.bound : ℝ) * P ≤ recordBound e P := Nat.le_ceil _
  obtain ⟨h2,h3⟩ := abs_lt.1 hv
  rw [Finset.mem_Icc]
  constructor
  · have : (-(recordBound e P : ℤ) : ℝ) ≤ R.mainOffsets i j := by push_cast; linarith
    exact_mod_cast this
  · have : (R.mainOffsets i j : ℝ) ≤ ((recordBound e P : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

end CriticalFK.P1398

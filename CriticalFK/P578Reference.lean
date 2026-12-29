import CriticalFK.P578Sums

/-! The mass of one record under the elementary reference. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

def helperPart (R : PassageRecord) : ℝ≥0∞ :=
  match R.helper with | none => 1 | some B => wordMass (blockWord B)
def seamPart (R : PassageRecord) : ℝ≥0∞ :=
  match R.seam with | none => 1 | some (X,Y) => chunkMass X.runs * chunkMass Y.runs

instance move_probability : IsProbabilityMeasure (S20.retainedMoveLaw plainMove) :=
  (P397.RawRecordLaws_of.2.1 plainMove).2

instance block_probability (first : ℤ) (n : ℕ) :
    IsProbabilityMeasure (S20.blockLaw (S20.retainedMoveLaw plainMove) first n) := by
  unfold S20.blockLaw
  constructor
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ, measure_univ]

theorem retained_atom (m : S20.RetainedMove S20.DiskPayload) :
    S20.retainedMoveLaw plainMove {m} ≤
      if m = plainMove (m.step,m.filling) then moveMass (m.step,m.filling) else 0 := by
  unfold S20.retainedMoveLaw
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  split_ifs with h
  · refine measure_mono ?_
    rintro x hx
    rw [mem_preimage, mem_singleton_iff] at hx
    rw [mem_singleton_iff, ← hx]; rfl
  · refine le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)
    rintro x hx
    rw [mem_preimage, mem_singleton_iff] at hx
    exact h (by rw [← hx]; rfl)

theorem retained_list (l : List (S20.RetainedMove S20.DiskPayload)) :
    (l.map fun m => S20.retainedMoveLaw plainMove {m}).prod ≤
      if l = (l.map fun m => (m.step,m.filling)).map plainMove
        then wordMass (l.map fun m => (m.step,m.filling)) else 0 := by
  induction l with
  | nil => simp [wordMass]
  | cons m l ih =>
    simp only [List.map_cons, List.prod_cons, List.cons.injEq, wordMass_cons]
    refine (mul_le_mul' (retained_atom m) ih).trans ?_
    rw [ite_zero_mul_ite_zero]

theorem block_atom (first : ℤ) (n : ℕ) (B : S20.RawBlock S20.DiskPayload) :
    S20.blockLaw (S20.retainedMoveLaw plainMove) first n {B} ≤
      if PlainBlock B then wordMass (blockWord B) else 0 := by
  refine le_trans ?_ ((retained_list B.moves).trans (le_of_eq (by unfold PlainBlock blockWord; congr)))
  unfold S20.blockLaw
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  by_cases hn : ∃ w : Fin n → S20.RetainedMove S20.DiskPayload, List.ofFn w = B.moves
  · obtain ⟨w,hw⟩ := hn
    refine (measure_mono (t := {w}) ?_).trans ?_
    · intro v hv
      rw [mem_preimage, mem_singleton_iff] at hv
      exact List.ofFn_injective ((congrArg S20.RawBlock.moves hv).trans hw.symm)
    · rw [Measure.pi_singleton, ← hw, List.map_ofFn, List.prod_ofFn]; rfl
  · refine le_trans (le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)) zero_le
    intro v hv
    exact hn ⟨v, congrArg S20.RawBlock.moves hv⟩

theorem run_atom (k : ℕ) : geometricRun {k} = ENNReal.ofReal ((1/2 : ℝ)^(k+1)) :=
  Measure.sum_smul_dirac_singleton

instance run_probability : IsProbabilityMeasure geometricRun := by
  constructor
  rw [geometricRun, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    ((summable_nat_add_iff 1).2 summable_geometric_two)]
  have := tsum_geometric_two
  rw [← Summable.sum_add_tsum_nat_add 1 summable_geometric_two] at this
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero] at this
  rw [show ∑' i : ℕ, (1/2 : ℝ)^(i+1) = 1 by linarith, ENNReal.ofReal_one]

instance chunk_probability (n : ℕ) (a : ℤ) : IsProbabilityMeasure (chunkLaw n a) := by
  unfold chunkLaw
  constructor
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ, preimage_univ, measure_univ]

theorem run_list (l : List ℕ) : (l.map fun k => geometricRun {k}).prod = chunkMass l := by
  induction l with
  | nil => simp [chunkMass]
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, ih, run_atom, chunkMass, chunkMass,
      ← ENNReal.ofReal_mul (by positivity), ← pow_add]
    congr 2
    simp only [List.length_cons, List.sum_cons]; ring

theorem chunk_atom (n : ℕ) (a : ℤ) (X : S20.SeamChunk) :
    chunkLaw n a {X} ≤ chunkMass X.runs := by
  rw [← run_list]
  unfold chunkLaw
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  by_cases hn : ∃ w : Fin n → ℕ, List.ofFn w = X.runs
  · obtain ⟨w,hw⟩ := hn
    refine (measure_mono (t := {w}) ?_).trans ?_
    · intro v hv
      rw [mem_preimage, mem_singleton_iff] at hv
      exact List.ofFn_injective ((congrArg S20.SeamChunk.runs hv).trans hw.symm)
    · rw [Measure.pi_singleton, ← hw, List.map_ofFn, List.prod_ofFn]; rfl
  · refine le_trans (le_of_eq (measure_mono_null (t := ∅) ?_ measure_empty)) zero_le
    intro v hv
    exact hn ⟨v, congrArg S20.SeamChunk.runs hv⟩

theorem uniform_atom {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (s : Finset A) (x : A) : S20.uniformOn s {x} ≤ (s.card : ℝ≥0∞)⁻¹ := by
  rw [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  refine mul_le_of_le_one_right' ?_
  simp only [Measure.dirac_apply, Set.indicator_apply, mem_singleton_iff, Pi.one_apply]
  rw [Finset.sum_ite_eq' s x fun _ => (1 : ℝ≥0∞)]
  split_ifs <;> simp

theorem uniform_probability {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    {s : Finset A} (h : s.Nonempty) : IsProbabilityMeasure (S20.uniformOn s) := by
  constructor
  rw [S20.uniformOn, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  simp only [measure_univ, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Finset.card_pos.2 h).ne')
    (ENNReal.natCast_ne_top _)

theorem offset_atom {e : PassageCase} {P : ℝ} (hb : 0 < e.bound) (hP : 0 < P) (x : ℤ) :
    S20.uniformOn (Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P)) {x} ≤
      ENNReal.ofReal (1 / (e.bound * P)) := by
  refine (uniform_atom _ x).trans ?_
  have hb' : (0 : ℝ) < e.bound := by exact_mod_cast hb
  have h : (e.bound : ℝ) * P ≤ recordBound e P := Nat.le_ceil _
  rw [Int.card_Icc, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_le_inv,
    ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  have : recordBound e P ≤ ((recordBound e P : ℤ) + 1 - -(recordBound e P : ℤ)).toNat := by omega
  exact h.trans (by exact_mod_cast this)

end CriticalFK.P578

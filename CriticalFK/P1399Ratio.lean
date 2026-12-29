import CriticalFK.P1399Kl
import CriticalFK.P1399Ref
import CriticalFK.P1399Trace

/-! P1399: the extension cost from stage 1 to stage 2 is an average over levels of the
logarithm of one ratio for each level, and that ratio has fibre means at most one. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01

abbrev Coded := P577.CodedRecord

def down : Coded → Coded := Option.map fun z =>
  (z.1, ((P577.countableDecode z.2 : Option P577.MainContents).map
    fun s => P577.countableCode (coarse s)).getD 0)

theorem down_read (y : P577.PaddedRecord) : down (P577.stageRead 2 y) = P577.stageRead 1 y := by
  cases y with
  | none => rfl
  | some z =>
    simp only [down, P577.stageRead, Option.map_some, P577.stageCode, P577.countableDecode_code,
      Option.getD_some, coarse_contents]

theorem code_inj {X : Type} [Countable X] : Function.Injective (P577.countableCode : X → ℕ) :=
  fun x y h => by
    have := congrArg (P577.countableDecode (X := X)) h
    simpa [P577.countableDecode_code] using this

def at₂ (i : ℤ) (s : P577.MainContents) : Coded := some (i, P577.countableCode s)

theorem at_inj (i : ℤ) : Function.Injective (at₂ i) := fun s s' h => by
  simp only [at₂, Option.some.injEq, Prod.mk.injEq, true_and] at h
  exact code_inj h

theorem lg_le (a : ℝ≥0∞) : lg a ≤ a := by
  unfold lg
  split_ifs with h
  · rw [h]
  · have h0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    calc ENNReal.ofReal (Real.log (1 + a.toReal)) ≤ ENNReal.ofReal a.toReal := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + a.toReal)
          linarith
      _ = a := ENNReal.ofReal_toReal h

theorem read_mass (ν : Measure P577.LocatedRecord) (B : Set Coded) (hB : none ∉ B) :
    ((P577.pad ν).map (P577.stageRead 2)) B =
      ν {z | (some (z.1, P577.countableCode (P577.mainContents z.2)) : Coded) ∈ B} := by
  rw [Measure.map_apply (measurable_of_countable _) .of_discrete, ← P577.pad_some]
  congr 1
  ext y
  cases y with
  | none => simp [P577.stageRead, hB]
  | some z => simp [P577.stageRead, P577.stageCode]

theorem average_level {L : Finset ℤ} {i : ℤ} (hi : i ∈ L) (μ : ℤ → Measure PassageRecord)
    (B : Set PassageRecord) :
    P577.averageLaw L μ {z | z.1 = i ∧ z.2 ∈ B} = (L.card : ℝ≥0∞)⁻¹ * μ i B := by
  rw [P577.averageLaw_apply, Finset.sum_eq_single i, div_eq_mul_inv, mul_comm]
  · congr 2; ext R; simp
  · intro j _ hj
    convert measure_empty (μ := μ j)
    ext R; simp [hj]
  · exact fun h => absurd hi h

/-- Point and fibre masses of the reference, up to one constant. -/
theorem ref_mass {L : Finset ℤ} {i : ℤ} (hi : i ∈ L) (e : PassageCase) (r P : ℤ → ℝ)
    (s : P577.MainContents) :
    let R := (P577.pad ((1 / 2 : ℝ≥0∞) • P577.averageLaw L fun i => referenceRecord e (r i) (P i))).map
      (P577.stageRead 2)
    R {at₂ i s} = (1 / 2 * (L.card : ℝ≥0∞)⁻¹) * ref e (r i) (P i) {s} ∧
    R (down ⁻¹' {down (at₂ i s)}) =
      (1 / 2 * (L.card : ℝ≥0∞)⁻¹) * ref e (r i) (P i) (coarse ⁻¹' {coarse s}) := by
  intro R
  have hd : down (at₂ i s) = some (i, P577.countableCode (coarse s)) := by
    simp [down, at₂, P577.countableDecode_code]
  constructor
  · have e1 : {z : P577.LocatedRecord | (some (z.1, P577.countableCode (P577.mainContents z.2)) : Coded)
        ∈ ({at₂ i s} : Set Coded)} = {z | z.1 = i ∧ z.2 ∈ P577.mainContents ⁻¹' {s}} := by
      ext z
      simp only [at₂, mem_ofPred_eq, mem_singleton_iff, Option.some.injEq, Prod.mk.injEq,
        code_inj.eq_iff, mem_preimage]
    rw [read_mass _ _ (by simp [at₂]), e1, Measure.smul_apply, average_level hi, smul_eq_mul,
      ref, Measure.map_apply (measurable_of_countable _) .of_discrete, mul_assoc]
  · have e1 : {z : P577.LocatedRecord | (some (z.1, P577.countableCode (P577.mainContents z.2)) : Coded)
        ∈ down ⁻¹' {down (at₂ i s)}} = {z | z.1 = i ∧ z.2 ∈ P577.mainContents ⁻¹' (coarse ⁻¹' {coarse s})} := by
      ext z
      rw [hd]
      simp only [down, mem_ofPred_eq, mem_singleton_iff, Option.map_some, Option.some.injEq,
        Prod.mk.injEq, mem_preimage, P577.countableDecode_code, Option.getD_some, code_inj.eq_iff]
    rw [read_mass _ _ (by simp [down, at₂]), e1, Measure.smul_apply, average_level hi, smul_eq_mul,
      ref, Measure.map_apply (measurable_of_countable _) .of_discrete, mul_assoc]

/-- Fibre means of the ratio. -/
theorem ratio_fiber (Q R : Measure Coded) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (i : ℤ) (μ : Measure P577.MainContents) {κ : ℝ≥0∞} (hκ : κ ≠ 0) (hκ' : κ ≠ ∞)
    (h1 : ∀ s, R {at₂ i s} = κ * μ {s})
    (h2 : ∀ s, R (down ⁻¹' {down (at₂ i s)}) = κ * μ (coarse ⁻¹' {coarse s})) :
    (∀ c, ∫⁻ s in coarse ⁻¹' {c}, ratio Q R down (at₂ i s) ∂μ ≤ μ (coarse ⁻¹' {c})) ∧
    (∀ s, μ (coarse ⁻¹' {coarse s}) = 0 → ratio Q R down (at₂ i s) = 0) := by
  constructor
  · intro c
    by_cases hc : ∃ s₀, coarse s₀ = c
    · obtain ⟨s₀, rfl⟩ := hc
      set A := down ⁻¹' {down (at₂ i s₀)}
      have hd : ∀ s, coarse s = coarse s₀ → down (at₂ i s) = down (at₂ i s₀) := fun s hs => by
        simp [down, at₂, P577.countableDecode_code, hs]
      refine (ENNReal.mul_le_mul_iff_right hκ hκ').1 ?_
      rw [← h2 s₀, ← lintegral_indicator (.of_discrete), lintegral_countable', ← ENNReal.tsum_mul_left]
      calc ∑' s, κ * ((coarse ⁻¹' {coarse s₀}).indicator (fun s => ratio Q R down (at₂ i s)) s * μ {s})
          ≤ ∑' s, (coarse ⁻¹' {coarse s₀}).indicator (fun s => Q {at₂ i s}) s * (R A / Q A) := by
            refine ENNReal.tsum_le_tsum fun s => ?_
            by_cases hs : s ∈ coarse ⁻¹' {coarse s₀}
            · rw [indicator_of_mem hs, indicator_of_mem hs, ← mul_assoc, mul_comm κ, mul_assoc, ← h1]
              unfold ratio
              rw [hd s hs]
              by_cases hz : R {at₂ i s} = 0
              · rw [hz, mul_zero]; exact zero_le
              · have hn : R {at₂ i s} ≠ ∞ := measure_ne_top _ _
                rw [div_eq_mul_inv, ENNReal.mul_inv (.inr hn) (.inr hz), mul_assoc, mul_assoc,
                  mul_assoc, ENNReal.inv_mul_cancel hz hn, mul_one, div_eq_mul_inv]
            · rw [indicator_of_notMem hs, indicator_of_notMem hs]; simp
        _ = (∑' s, (coarse ⁻¹' {coarse s₀}).indicator (fun s => Q {at₂ i s}) s) * (R A / Q A) :=
            ENNReal.tsum_mul_right
        _ ≤ Q A * (R A / Q A) := by
            refine mul_le_mul_left ?_ _
            have h3 : ∑' s : (coarse ⁻¹' {coarse s₀} : Set _), Q {at₂ i s.1} =
                Q (⋃ s : (coarse ⁻¹' {coarse s₀} : Set _), {at₂ i s.1}) :=
              (measure_iUnion (fun a b hab => disjoint_singleton.2 fun h =>
                hab (Subtype.ext (at_inj i h))) fun _ => .of_discrete).symm
            rw [← tsum_subtype (coarse ⁻¹' {coarse s₀}) fun s => Q {at₂ i s}, h3]
            refine measure_mono (iUnion_subset fun s => singleton_subset_iff.2 (hd s.1 s.2))
        _ ≤ R A := ENNReal.mul_div_le
    · have : coarse ⁻¹' {c} = (∅ : Set P577.MainContents) := by
        ext s; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        exact fun h => hc ⟨s, h⟩
      rw [this]; simp
  · intro s hs
    unfold ratio
    rw [h2 s, hs, mul_zero, mul_zero, ENNReal.zero_div]

/-- The ratio of one level. -/
def rat (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment) (n : ℕ) (i : ℤ) (x : P577.MainContents) :
    ℝ≥0∞ :=
  ratio ((P577.Q c buffers s interval e a n).map (P577.stageRead 2))
    ((P577.P c s e n).map (P577.stageRead 2)) down (at₂ i x)

theorem rat_facts {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
    {interval : ℕ → ℕ} (hf : PersistentFailure c buffers s interval) (e : PassageCase)
    (a : Fin c.moment) (n : ℕ) {i : ℤ} (hi : i ∈ S20.logLevels c (s n)) :
    (∀ k, ∫⁻ x in coarse ⁻¹' {k}, rat c buffers s interval e a n i x
        ∂ref e (levelTime c (s n) i) (levelPerimeter c (s n) i) ≤
      ref e (levelTime c (s n) i) (levelPerimeter c (s n) i) (coarse ⁻¹' {k})) ∧
    (∀ x, ref e (levelTime c (s n) i) (levelPerimeter c (s n) i) (coarse ⁻¹' {coarse x}) = 0 →
      rat c buffers s interval e a n i x = 0) := by
  have := P577.Q_probability hf e a n
  have := P577.P_probability c s e n
  have hQ : IsProbabilityMeasure ((P577.Q c buffers s interval e a n).map (P577.stageRead 2)) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have hP : IsProbabilityMeasure ((P577.P c s e n).map (P577.stageRead 2)) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have hL : (S20.logLevels c (s n)).card ≠ 0 := (Finset.card_pos.2 ⟨i, hi⟩).ne'
  refine ratio_fiber _ _ i _ (κ := 1 / 2 * ((S20.logLevels c (s n)).card : ℝ≥0∞)⁻¹)
    (mul_ne_zero (by norm_num) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)))
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 (by exact_mod_cast hL)))
    (fun x => (ref_mass hi e (levelTime c (s n)) (levelPerimeter c (s n)) x).1)
    (fun x => (ref_mass hi e (levelTime c (s n)) (levelPerimeter c (s n)) x).2)

/-- The extension cost is bounded by the average of the logarithms of the ratios. -/
theorem stage_ext {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
    {interval : ℕ → ℕ} (hf : PersistentFailure c buffers s interval) (e : PassageCase)
    (a : Fin c.moment) (n : ℕ) {C : ℝ≥0∞} (hC : C < ∞)
    (h : ((S20.logLevels c (s n)).card : ℝ≥0∞)⁻¹ * ∑ i ∈ S20.logLevels c (s n),
      ∫⁻ R in {R | RegularRecord e (levelTime c (s n) i) (levelPerimeter c (s n) i) R},
        lg (rat c buffers s interval e a n i (P577.mainContents R))
          ∂liftedRecords c buffers s interval e a n i ≤ C) :
    P577.stageEntropy 2 c buffers s interval e a n ≤
      P577.stageEntropy 1 c buffers s interval e a n + (C + 1) := by
  have := P577.Q_probability hf e a n
  have := P577.P_probability c s e n
  have hQ : IsProbabilityMeasure ((P577.Q c buffers s interval e a n).map (P577.stageRead 2)) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have hP : IsProbabilityMeasure ((P577.P c s e n).map (P577.stageRead 2)) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have h1 : ∀ μ : Measure P577.PaddedRecord,
      (μ.map (P577.stageRead 2)).map down = μ.map (P577.stageRead 1) := fun μ => by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1; funext y; exact down_read y
  unfold P577.stageEntropy
  rw [← h1, ← h1]
  refine kl_ext _ _ down (ENNReal.add_lt_top.2 ⟨hC, ENNReal.one_lt_top⟩) ?_
  set Q' := (P577.Q c buffers s interval e a n).map (P577.stageRead 2) with hQ'
  set R' := (P577.P c s e n).map (P577.stageRead 2)
  have hnone : lg (ratio Q' R' down none) ≤ 1 := by
    refine (lg_le _).trans ?_
    have : down ⁻¹' {down none} = ({none} : Set Coded) := by
      ext y; cases y <;> simp [down]
    unfold ratio
    rw [this]
    exact ENNReal.div_self_le_one
  rw [show ∫⁻ x, lg (ratio Q' R' down x) ∂Q' = _ from
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rw [P577.Q, P577.pad, lintegral_add_measure, lintegral_smul_measure,
    lintegral_map (measurable_of_countable _) (measurable_of_countable _), lintegral_dirac]
  refine add_le_add ?_ ((mul_le_mul' tsub_le_self hnone).trans (by rw [mul_one]))
  rw [P577.averageLaw, lintegral_smul_measure, lintegral_finsetSum_measure]
  refine le_trans (le_of_eq ?_) h
  rw [smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end CriticalFK.P1399

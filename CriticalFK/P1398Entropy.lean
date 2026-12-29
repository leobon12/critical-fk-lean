import CriticalFK.P577Plan
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-! The offsets are added to the primitive words: chain rule for the padded records.
The extra cost is an average of logarithms of normalized densities. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal Classical
namespace CriticalFK.P1398
open I01 P577

/-- `log (1+x)`, never negative. -/
def lg (x : ℝ≥0∞) : ℝ≥0∞ := ENNReal.ofReal (Real.log (1 + x.toReal))

lemma lg_le {x : ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K) (h : x ≤ ENNReal.ofReal K) :
    Real.log (1 + x.toReal) ≤ K := by
  have h1 : x.toReal ≤ K := ENNReal.toReal_le_of_le_ofReal hK h
  have h0 : 0 ≤ x.toReal := ENNReal.toReal_nonneg
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x.toReal by linarith)]

/-- Divergence of a bounded density on a countable space. -/
theorem kl_density {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (f : X → ℝ≥0∞)
    {K : ℝ} (hK : 0 ≤ K) (hf : ∀ x, f x ≤ ENNReal.ofReal K) (h : ∀ x, μ {x} = ν {x} * f x) :
    klDiv μ ν ≤ ∫⁻ x, lg (f x) ∂μ := by
  have hμ : μ = ν.withDensity f := Measure.ext_of_singleton fun x => by
    rw [withDensity_apply _ (measurableSet_singleton x), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, h, smul_eq_mul]
  have hac : μ ≪ ν := hμ ▸ withDensity_absolutelyContinuous _ _
  have hrn : μ.rnDeriv ν =ᵐ[ν] f := by
    conv_lhs => rw [hμ]
    exact Measure.rnDeriv_withDensity ν (measurable_of_countable f)
  have hint : Integrable (llr μ ν) μ := by
    rw [← integrable_klFun_rnDeriv_iff hac]
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := K)).exists_bound_of_continuousOn
      continuous_klFun.continuousOn
    refine Integrable.of_bound (measurable_klFun.comp
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable B ?_
    filter_upwards [hrn] with x hx
    rw [hx]
    exact hB _ ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hK (hf x)⟩
  have hlog0 : ∀ x, 0 ≤ Real.log (1 + (f x).toReal) := fun x =>
    Real.log_nonneg (by linarith [(ENNReal.toReal_nonneg : 0 ≤ (f x).toReal)])
  have hint2 : Integrable (fun x => Real.log (1 + (f x).toReal)) μ :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable K
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hlog0 x)]; exact lg_le hK (hf x))
  rw [← ENNReal.ofReal_toReal (klDiv_ne_top hac hint),
    toReal_klDiv_of_measure_eq hac (by simp only [measure_univ])]
  unfold lg
  rw [← ofReal_integral_eq_lintegral_ofReal hint2 (Eventually.of_forall hlog0)]
  refine ENNReal.ofReal_le_ofReal (integral_mono_ae hint hint2 ?_)
  have hpos : ∀ᵐ x ∂μ, 0 < μ.rnDeriv ν x := Measure.rnDeriv_pos hac
  filter_upwards [hac.ae_le hrn, hpos] with x hx hx0
  rw [hx] at hx0
  have h1 : 0 < (f x).toReal := ENNReal.toReal_pos hx0.ne' ((hf x).trans_lt ENNReal.ofReal_lt_top).ne
  simp only [llr, hx]
  exact Real.log_le_log h1 (by linarith)

lemma compProd_singleton {Y U : Type*} [MeasurableSpace Y] [MeasurableSpace U]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass U] (μ : Measure Y) [SFinite μ]
    (κ : Kernel Y U) [IsSFiniteKernel κ] (y : Y) (u : U) : (μ ⊗ₘ κ) {(y,u)} = μ {y} * κ y {u} := by
  rw [← singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton y)
    (measurableSet_singleton u), Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul]

theorem chain {Y U : Type} [MeasurableSpace Y] [Countable Y] [DiscreteMeasurableSpace Y]
    [MeasurableSpace U] [Countable U] [DiscreteMeasurableSpace U] [Nonempty U]
    (Q : Measure (Y × U)) [IsProbabilityMeasure Q] (P₀ : Measure Y) [IsProbabilityMeasure P₀]
    (κ : Kernel Y U) [IsMarkovKernel κ] (f : Y × U → ℝ≥0∞) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x, f x ≤ ENNReal.ofReal K)
    (h : ∀ y u, Q {(y,u)} = Q.fst {y} * κ y {u} * f (y,u)) :
    klDiv Q (P₀ ⊗ₘ κ) ≤ klDiv Q.fst P₀ + ∫⁻ x, lg (f x) ∂Q := by
  have hQ : Q.fst ⊗ₘ Q.condKernel = Q := Q.disintegrate Q.condKernel
  have h1 := klDiv_compProd_eq_add Q.fst P₀ Q.condKernel κ
  rw [hQ] at h1
  rw [h1]
  refine add_le_add le_rfl (kl_density Q _ f hK hf ?_)
  rintro ⟨y,u⟩
  rw [compProd_singleton, h]

abbrev Off := Fin 2 → Fin 2 → ℤ

/-- Words and offsets of a padded record. -/
def pairRead (x : PaddedRecord) : CodedRecord × Off :=
  (stageRead 0 x, (x.map fun z => z.2.mainOffsets).getD 0)

/-- The coded words and the offsets give the next stage. -/
def joinStage (x : CodedRecord × Off) : CodedRecord :=
  x.1.map fun z => (z.1, countableCode (((countableDecode z.2).getD
    (mainWords (S20.emptyRecord S20.DiskPayload)) , x.2) : MainOffsets))

lemma join_pair (x : PaddedRecord) : joinStage (pairRead x) = stageRead 1 x := by
  cases x with
  | none => rfl
  | some z =>
    simp only [joinStage, pairRead, stageRead, Option.map_some, stageCode, countableDecode_code,
      Option.getD_some]
    rfl

abbrev wordCode (R : PassageRecord) : ℕ := stageCode 0 R

/-- Normalized density of the offsets for given words. -/
def dens (q : Measure PassageRecord) (M : ℕ) (k : ℕ) (o : Off) : ℝ≥0∞ :=
  (M : ℝ≥0∞)^4 * (q {R | wordCode R = k ∧ R.mainOffsets = o} / q {R | wordCode R = k})

lemma dens_sum (q : Measure PassageRecord) (M k : ℕ) :
    ∑' o, dens q M k o ≤ (M : ℝ≥0∞)^4 := by
  simp only [dens, ENNReal.tsum_mul_left, div_eq_mul_inv, ENNReal.tsum_mul_right]
  have h : ∑' o : Off, q {R | wordCode R = k ∧ R.mainOffsets = o} = q {R | wordCode R = k} := by
    rw [← measure_iUnion (fun o o' ho => Set.disjoint_left.2 fun R h1 h2 => ho (h1.2.symm.trans h2.2))
      fun _ => .of_discrete]
    congr 1; ext R; simp
  rw [h]
  exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)

lemma dens_le (q : Measure PassageRecord) (M k : ℕ) (o : Off) : dens q M k o ≤ (M : ℝ≥0∞)^4 :=
  (ENNReal.le_tsum o).trans (dens_sum q M k)

lemma average_level (L : Finset ℤ) (μ : ℤ → Measure PassageRecord) (i : ℤ)
    (p : PassageRecord → Prop) : averageLaw L μ {z | z.1 = i ∧ p z.2} =
      if i ∈ L then μ i {R | p R} / (L.card : ℝ≥0∞) else 0 := by
  rw [averageLaw_apply]
  have h : ∀ j, μ j (Prod.mk j ⁻¹' {z | z.1 = i ∧ p z.2}) = if i = j then μ i {R | p R} else 0 := by
    intro j
    by_cases hj : i = j
    · subst hj; simp
    · simp [hj, eq_comm]
  simp_rw [h, Finset.sum_ite_eq]
  split_ifs <;> simp

lemma average_lintegral (L : Finset ℤ) (μ : ℤ → Measure PassageRecord) (F : LocatedRecord → ℝ≥0∞) :
    ∫⁻ z, F z ∂averageLaw L μ = (∑ i ∈ L, ∫⁻ R, F (i,R) ∂μ i) / (L.card : ℝ≥0∞) := by
  rw [averageLaw, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul, mul_comm,
    div_eq_mul_inv]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    lintegral_map (measurable_of_countable _) (measurable_of_countable _)

lemma pad_pred (ν : Measure LocatedRecord) (p : LocatedRecord → Prop) :
    pad ν {x | ∃ z, x = some z ∧ p z} = ν {z | p z} := by
  rw [← pad_some]; congr 1; ext x; simp [eq_comm, and_comm]

lemma pair_some (ν : Measure LocatedRecord) (i : ℤ) (k : ℕ) (o : Off) :
    (pad ν).map pairRead {(some (i,k),o)} =
      ν {z | z.1 = i ∧ (wordCode z.2 = k ∧ z.2.mainOffsets = o)} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), ← pad_pred]
  congr 1; ext x
  rcases x with _ | ⟨j,R⟩ <;> simp [pairRead, stageRead, and_assoc]

lemma stage_some (ν : Measure LocatedRecord) (i : ℤ) (k : ℕ) :
    (pad ν).map (stageRead 0) {some (i,k)} = ν {z | z.1 = i ∧ wordCode z.2 = k} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), ← pad_pred]
  congr 1; ext x
  rcases x with _ | ⟨j,R⟩ <;> simp [stageRead]

lemma pair_none (ν : Measure LocatedRecord) (o : Off) :
    (pad ν).map pairRead {(none,o)} = (pad ν).map (stageRead 0) {none} * Measure.dirac 0 {o} := by
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases ho : o = 0
  · subst ho
    simp only [indicator_of_mem (mem_singleton (0 : Off)), Pi.one_apply, mul_one]
    congr 1; ext x; cases x <;> simp [pairRead, stageRead]
  · rw [indicator_of_notMem (by simpa using Ne.symm ho), mul_zero]
    convert measure_empty (μ := pad ν)
    ext x; cases x <;> simp [pairRead, stageRead, Ne.symm ho]

/-- Extension cost of the offsets, for general level laws. -/
theorem offsets_cost (L : Finset ℤ) (q ref : ℤ → Measure PassageRecord) (box : ℤ → Measure Off)
    (M : ℤ → ℕ) (hq : ∀ i ∈ L, q i univ ≤ 1) (href : ∀ i ∈ L, ref i univ ≤ 1)
    (hbox : ∀ i, IsProbabilityMeasure (box i)) (hM : ∀ i, M i ≠ 0)
    (hind : ∀ i ∈ L, ∀ k o, ref i {R | wordCode R = k ∧ R.mainOffsets = o} =
      ref i {R | wordCode R = k} * box i {o})
    (hin : ∀ i ∈ L, ∀ o, q i {R | R.mainOffsets = o} ≠ 0 → box i {o} = ((M i : ℝ≥0∞)^4)⁻¹) :
    S20.entropy ((pad (averageLaw L q)).map (stageRead 1))
        ((pad ((1/2 : ℝ≥0∞) • averageLaw L ref)).map (stageRead 1)) ≤
      S20.entropy ((pad (averageLaw L q)).map (stageRead 0))
        ((pad ((1/2 : ℝ≥0∞) • averageLaw L ref)).map (stageRead 0)) +
      (ENNReal.ofReal (Real.log 2) + (∑ i ∈ L, ∫⁻ R,
        lg (dens (q i) (M i) (wordCode R) R.mainOffsets) ∂q i) / (L.card : ℝ≥0∞)) := by
  set ν := averageLaw L q with hν
  set π := (1/2 : ℝ≥0∞) • averageLaw L ref with hπ
  have hν1 : ν univ ≤ 1 := averageLaw_univ_le L q hq
  have hπ1 : π univ ≤ 1 := by
    rw [hπ, Measure.smul_apply, smul_eq_mul]
    exact mul_le_one₀ (by norm_num) (by positivity) (averageLaw_univ_le L ref href)
  have i1 := pad_probability ν hν1
  have i2 := pad_probability π hπ1
  have pm : ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure PaddedRecord) [IsProbabilityMeasure μ]
      (g : PaddedRecord → Y), IsProbabilityMeasure (μ.map g) := fun μ _ g =>
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have j1 := pm (pad ν) pairRead
  have j2 := pm (pad π) pairRead
  have j3 := pm (pad π) (stageRead 0)
  let κ : Kernel CodedRecord Off := Kernel.ofFunOfCountable fun y =>
    match y with
    | none => Measure.dirac 0
    | some z => box z.1
  have hκ : IsMarkovKernel κ := ⟨fun y => by
    cases y with
    | none => exact (inferInstance : IsProbabilityMeasure (Measure.dirac (0 : Off)))
    | some z => exact hbox z.1⟩
  have hfst : ((pad ν).map pairRead).fst = (pad ν).map (stageRead 0) := by
    rw [Measure.fst, Measure.map_map measurable_fst (measurable_of_countable _)]; rfl
  have hP : (pad π).map pairRead = (pad π).map (stageRead 0) ⊗ₘ κ := by
    refine Measure.ext_of_singleton ?_
    rintro ⟨y,o⟩
    rw [compProd_singleton]
    cases y with
    | none => exact pair_none π o
    | some z =>
      obtain ⟨i,k⟩ := z
      rw [pair_some, stage_some]
      change _ = _ * box i {o}
      simp only [hπ, Measure.smul_apply, smul_eq_mul]
      rw [average_level L ref i fun R => wordCode R = k ∧ R.mainOffsets = o,
        average_level L ref i fun R => wordCode R = k]
      split_ifs with hi
      · rw [hind i hi]; simp only [div_eq_mul_inv]; ring
      · simp
  let f : CodedRecord × Off → ℝ≥0∞ := fun x => match x.1 with
    | none => 1
    | some z => if z.1 ∈ L then dens (q z.1) (M z.1) z.2 x.2 else 0
  let K : ℝ := 1 + ∑ i ∈ L, (M i : ℝ)^4
  have hK : 0 ≤ K := by positivity
  have hf : ∀ x, f x ≤ ENNReal.ofReal K := by
    rintro ⟨y,o⟩
    cases y with
    | none =>
      change (1 : ℝ≥0∞) ≤ _
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
    | some z =>
      change (if z.1 ∈ L then dens (q z.1) (M z.1) z.2 o else 0) ≤ _
      split_ifs with hz
      · refine (dens_le _ _ _ _).trans ?_
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := Finset.single_le_sum (f := fun i => (M i : ℝ)^4) (fun i _ => by positivity) hz
        linarith
      · exact zero_le
  have hd : ∀ y o, (pad ν).map pairRead {(y,o)} =
      ((pad ν).map pairRead).fst {y} * κ y {o} * f (y,o) := by
    intro y o
    rw [hfst]
    cases y with
    | none => exact (pair_none ν o).trans (mul_one _).symm
    | some z =>
      obtain ⟨i,k⟩ := z
      rw [pair_some, stage_some]
      change _ = _ * box i {o} * (if i ∈ L then dens (q i) (M i) k o else 0)
      rw [hν, average_level L q i fun R => wordCode R = k ∧ R.mainOffsets = o,
        average_level L q i fun R => wordCode R = k]
      split_ifs with hi
      · by_cases h0 : q i {R | R.mainOffsets = o} = 0
        · have : q i {R | wordCode R = k ∧ R.mainOffsets = o} = 0 :=
            measure_mono_null (fun R h => h.2) h0
          simp [dens, this]
        · have hM4 : ((M i : ℝ≥0∞)^4) ≠ 0 := by simpa using hM i
          have hM5 : ((M i : ℝ≥0∞)^4) ≠ ∞ := by finiteness
          rw [hin i hi o h0, dens]
          set A := q i {R | wordCode R = k ∧ R.mainOffsets = o}
          set W := q i {R | wordCode R = k}
          have hAW : A ≤ W := measure_mono fun R h => h.1
          have hW : W ≠ ∞ := ((measure_mono (subset_univ _)).trans (hq i hi)).trans_lt ENNReal.one_lt_top |>.ne
          have hA : W * (A / W) = A := by
            by_cases hW0 : W = 0
            · rw [hW0, zero_mul]; exact (le_zero_iff.1 (hW0 ▸ hAW)).symm
            · exact ENNReal.mul_div_cancel hW0 hW
          calc A / (L.card : ℝ≥0∞) = (((M i : ℝ≥0∞)^4)⁻¹ * (M i : ℝ≥0∞)^4) *
                (W * (A / W)) / (L.card : ℝ≥0∞) := by
                rw [ENNReal.inv_mul_cancel hM4 hM5, one_mul, hA]
            _ = _ := by simp only [div_eq_mul_inv]; ring
      · simp
  have h1 := chain ((pad ν).map pairRead) ((pad π).map (stageRead 0)) κ f hK hf hd
  rw [← hP, hfst] at h1
  have h2 := klDiv_map_le ((pad ν).map pairRead) ((pad π).map pairRead)
    (measurable_of_countable joinStage)
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    show joinStage ∘ pairRead = stageRead 1 from funext join_pair] at h2
  refine h2.trans (h1.trans (add_le_add le_rfl ?_))
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _), pad,
    lintegral_add_measure, lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_smul_measure, lintegral_dirac, add_comm]
  refine add_le_add ?_ (le_of_eq ?_)
  · change _ • lg 1 ≤ _
    refine (mul_le_of_le_one_left' tsub_le_self).trans (le_of_eq ?_)
    simp only [lg, ENNReal.toReal_one]; norm_num
  · rw [hν, average_lintegral]
    congr 1
    refine Finset.sum_congr rfl fun i hi => lintegral_congr fun R => ?_
    change lg (if i ∈ L then _ else _) = _
    rw [ite_eq_left hi]
    rfl

end CriticalFK.P1398

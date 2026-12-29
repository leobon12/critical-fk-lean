import CriticalFK.P494Finite

/-! P494: in the exact law a bad set of the first disk is weighed by the volume of the second one. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03

variable {Ω : Type}

/-- The first disk and the second one are independent before the constraint. -/
theorem finBase_pair {O : Outside Ω} [IsProbabilityMeasure O.law] (hp : Measurable O.p) (k l : ℕ) :
    (finBase O k l ⊗ₘ holeK O hp k l).map (fun z => ((z.1.2.1, z.2), z.1.2.2.1)) = (filled O.law O.p).prod (fillLaw l) := by
  have : IsProbabilityMeasure (finBase O k l) := by unfold finBase; infer_instance
  have mψ : Measurable fun z : FinBase O k l × S08.Filling => ((z.1.2.1, z.2), z.1.2.2.1) :=
    (measurable_fst.snd.fst.prodMk measurable_snd).prodMk measurable_fst.snd.snd.fst
  have : SFinite (filled O.law O.p) := by rw [filled_eq O.law hp]; infer_instance
  refine Measure.ext_of_lintegral _ fun H hH => ?_
  have mH : Measurable fun z : FinBase O k l × S08.Filling => H ((z.1.2.1, z.2), z.1.2.2.1) := hH.comp mψ
  have mI : Measurable fun x : FinBase O k l => ∫⁻ C, H ((x.2.1, C), x.2.2.1) ∂holeK O hp k l x := Measurable.lintegral_kernel_prod_right' mH
  have mR : Measurable fun q : O.Out × S08.Filling => ∫⁻ E, H (q, E) ∂fillLaw l := Measurable.lintegral_prod_right' hH
  rw [lintegral_map hH mψ, Measure.lintegral_compProd mH, finBase, lintegral_prod _ mI.aemeasurable, lintegral_prod _ hH.aemeasurable,
    filled_eq O.law hp, Measure.lintegral_compProd mR]
  have e1 : ∀ w : RingWord k l, ∫⁻ y, ∫⁻ C, H (((w, y).2.1, C), (w, y).2.2.1) ∂holeK O hp k l (w, y) ∂O.law.prod (finiteLaw l) =
      ∫⁻ o, ∫⁻ C, ∫⁻ E, H ((o, C), E) ∂fillLaw l ∂(fillK.comap O.p hp) o ∂O.law := fun w => by
    have mIw : Measurable fun y : O.Out × FDisk => ∫⁻ C, H (((w, y).2.1, C), (w, y).2.2.1) ∂holeK O hp k l (w, y) := mI.comp measurable_prodMk_left
    rw [lintegral_prod _ mIw.aemeasurable]
    refine lintegral_congr fun o => ?_
    have mo : Measurable fun q : S08.Filling × S08.Filling => H ((o, q.1), q.2) :=
      hH.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have ms : Measurable fun E : S08.Filling => ∫⁻ C, H ((o, C), E) ∂fillLaw (O.p o) := Measurable.lintegral_prod_left' mo
    calc _ = ∫⁻ E : FDisk, ∫⁻ C, H ((o, C), E.1) ∂fillLaw (O.p o) ∂finiteLaw l := rfl
      _ = ∫⁻ E, ∫⁻ C, H ((o, C), E) ∂fillLaw (O.p o) ∂fillLaw l := by rw [← finite_fst l, lintegral_map ms measurable_fst]
      _ = ∫⁻ C, ∫⁻ E, H ((o, C), E) ∂fillLaw l ∂fillLaw (O.p o) :=
        (lintegral_lintegral_swap (f := fun C E => H ((o, C), E)) mo.aemeasurable).symm
      _ = _ := rfl
  rw [lintegral_congr e1, lintegral_const, measure_univ, mul_one]

/-- **The one-sided bound of the exact law.** -/
theorem finHalf_bad {O : Outside Ω} [IsProbabilityMeasure O.law] (hp : Measurable O.p) (hN : Measurable O.N) (n k l : ℕ) {K : ℝ}
    (hK : ∀ out : ℕ, (n : ℝ) * volumeMass l (2 * (n : ℤ) - out) ≤ K) {W : Set (O.Out × S08.Filling)} (hW : MeasurableSet W) :
    finHalf O hp n k l {z | (z.1.2.1, z.2) ∈ W} ≤ ENNReal.ofReal K * filled O.law O.p W := by
  have : SFinite (filled O.law O.p) := by rw [filled_eq O.law hp]; infer_instance
  have mψ : Measurable fun z : FinBase O k l × S08.Filling => ((z.1.2.1, z.2), z.1.2.2.1) :=
    (measurable_fst.snd.fst.prodMk measurable_snd).prodMk measurable_fst.snd.snd.fst
  have mW : MeasurableSet {z : FinBase O k l × S08.Filling | (z.1.2.1, z.2) ∈ W} := (measurable_fst.snd.fst.prodMk measurable_snd) hW
  let S : Set ((O.Out × S08.Filling) × S08.Filling) := {q | q.1 ∈ W ∧ k + l + (O.N q.1.1 + vol q.1.2) + vol q.2 = 2 * n}
  have mS : MeasurableSet S := (measurable_fst hW).inter
    (measurableSet_eq_fun ((((hN.comp measurable_fst.fst).add (measurable_vol.comp measurable_fst.snd)).const_add (k + l)).add
      (measurable_vol.comp measurable_snd)) measurable_const)
  have e1 : finHalf O hp n k l {z | (z.1.2.1, z.2) ∈ W} = n * ((filled O.law O.p).prod (fillLaw l)) S := by
    rw [finHalf, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply mW, ← finBase_pair hp k l, Measure.map_apply mψ mS]
    rfl
  rw [e1, Measure.prod_apply mS, ← lintegral_const_mul _ (measurable_measure_prodMk_left mS), ← lintegral_indicator_one hW,
    ← lintegral_const_mul _ (measurable_one.indicator hW)]
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ W
  · rw [indicator_of_mem hq, Pi.one_apply, mul_one]
    have e2 : Prod.mk q ⁻¹' S = {E : S08.Filling | (vol E : ℤ) = 2 * (n : ℤ) - (k + l + (O.N q.1 + vol q.2) : ℕ)} := by
      ext E
      change (q ∈ W ∧ k + l + (O.N q.1 + vol q.2) + vol E = 2 * n) ↔ (vol E : ℤ) = 2 * (n : ℤ) - (k + l + (O.N q.1 + vol q.2) : ℕ)
      simp only [hq, true_and]; omega
    rw [e2, fill_volume, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    exact ENNReal.ofReal_le_ofReal (hK _)
  · have e2 : Prod.mk q ⁻¹' S = ∅ := by ext E; simp [S, hq]
    rw [e2, measure_empty, mul_zero]; exact zero_le

/-- The total mass of the exact law of a cell. -/
theorem cell_mass_le (n k l : ℕ) {K : ℝ} (hK : ∀ out : ℕ, (n : ℝ) * volumeMass l (2 * (n : ℤ) - out) ≤ K) : cellCode n k l univ ≤ ENNReal.ofReal K := by
  have m1 := measurable_codeOf k l
  let S : Set (RingWord k l × (S08.Filling × S08.Filling)) := {q | k + l + vol q.2.1 + vol q.2.2 = 2 * n}
  have mS : MeasurableSet S :=
    measurableSet_eq_fun (((measurable_vol.comp measurable_snd.fst).const_add (k + l)).add (measurable_vol.comp measurable_snd.snd)) measurable_const
  rw [cellCode_eq, Measure.map_smul _ m1.aemeasurable, Measure.smul_apply, Measure.map_apply m1 .univ, preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
  change (n : ℝ≥0∞) * ((ringWordLaw k l).prod ((fillLaw k).prod (fillLaw l))) S ≤ _
  rw [Measure.prod_apply mS, ← lintegral_const_mul _ (measurable_measure_prodMk_left mS)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal K) fun w => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have mSw : MeasurableSet (Prod.mk w ⁻¹' S) := measurable_prodMk_left mS
  change (n : ℝ≥0∞) * ((fillLaw k).prod (fillLaw l)) (Prod.mk w ⁻¹' S) ≤ _
  rw [Measure.prod_apply mSw, ← lintegral_const_mul _ (measurable_measure_prodMk_left mSw)]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal K) fun D => ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  have e2 : Prod.mk D ⁻¹' (Prod.mk w ⁻¹' S) = {E : S08.Filling | (vol E : ℤ) = 2 * (n : ℤ) - (k + l + vol D : ℕ)} := by
    ext E
    change k + l + vol D + vol E = 2 * n ↔ (vol E : ℤ) = 2 * (n : ℤ) - (k + l + vol D : ℕ)
    omega
  change (n : ℝ≥0∞) * fillLaw l (Prod.mk D ⁻¹' (Prod.mk w ⁻¹' S)) ≤ _
  rw [e2, fill_volume, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  exact ENNReal.ofReal_le_ofReal (hK _)

/-- What holds for almost every point of the finite half. -/
theorem finHalf_ae {O : Outside Ω} [IsProbabilityMeasure O.law] (hp : Measurable O.p) (hN : Measurable O.N) (hf : Measurable (Function.uncurry O.fill))
    {k : ℕ} (hg : FillGood O k) (n l : ℕ) : ∀ᵐ z ∂finHalf O hp n k l, z.2.1 = O.p z.1.2.1 ∧ (O.fill z.1.2.1 z.2).1 = k ∧
      k + l + vol (O.fill z.1.2.1 z.2) + vol z.1.2.2.1 = 2 * n := by
  rw [finHalf]
  refine Measure.ae_smul_measure ?_ _
  filter_upwards [ae_restrict_of_ae (finHalf_facts hp hN hf hg l), ae_restrict_mem (measurable_exactly hN n k l)] with z h1 h2
  exact ⟨h1.1, h1.2.1, by rw [h1.2.2]; exact h2⟩

end CriticalFK.P494

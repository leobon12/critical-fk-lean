import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.WithDensity

/-! P1640: a point w of law μ is kept with probability min(1, D w), else replaced by a fresh point drawn from the remaining
mass of the density D. The result has the law with density D. Extra randomness keeps a neutral kernel. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P1640

section pick
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The remaining mass of the density, normalized; μ itself if there is none. -/
def fresh (μ : Measure Ω) (D : Ω → ℝ≥0∞) : Measure Ω :=
  open Classical in if ∫⁻ w, (D w - 1) ∂μ = 0 then μ else (∫⁻ w, (D w - 1) ∂μ)⁻¹ • μ.withDensity fun w => D w - 1

/-- Keep the first point or take the fresh one. -/
def pick (D : Ω → ℝ≥0∞) (t : Ω × Ω × I) : Ω := open Classical in if ENNReal.ofReal t.2.2 < D t.1 then t.1 else t.2.1

variable {μ : Measure Ω} {D : Ω → ℝ≥0∞}

theorem fresh_ac : fresh μ D ≪ μ := by
  unfold fresh
  split_ifs
  · exact .rfl
  · exact (withDensity_absolutelyContinuous _ _).smul_left _

theorem fresh_prob [IsProbabilityMeasure μ] (h : ∫⁻ w, D w ∂μ = 1) : IsProbabilityMeasure (fresh μ D) := by
  unfold fresh
  split_ifs with h0
  · infer_instance
  · refine ⟨?_⟩
    rw [Measure.smul_apply, withDensity_apply _ .univ, Measure.restrict_univ, smul_eq_mul]
    refine ENNReal.inv_mul_cancel h0 (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    rw [← h]; exact lintegral_mono fun w => tsub_le_self

theorem pick_measurable (hD : Measurable D) : Measurable (pick D) := by
  classical
  unfold pick
  refine Measurable.ite ?_ measurable_fst measurable_snd.fst
  exact measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_snd.snd)) (hD.comp measurable_fst)

/-- The probability of a uniform number to be below a. -/
theorem below (a : ℝ≥0∞) : (volume : Measure I) {u | ENNReal.ofReal u < a} = min 1 a := by
  rcases le_or_gt 1 a with h | h
  · rw [min_eq_left h]
    refine le_antisymm prob_le_one ?_
    have h1 : (volume : Measure I) ({1}ᶜ) = 1 := by
      rw [prob_compl_eq_one_iff (measurableSet_singleton _)]; exact measure_singleton _
    rw [← h1]
    refine measure_mono fun u hu => lt_of_lt_of_le ?_ h
    have h2 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h => hu (Subtype.ext h)
    simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).2 h2
  · rw [min_eq_right h.le]
    lift a to ℝ≥0 using (h.trans ENNReal.one_lt_top).ne
    have ha : (a : ℝ) ≤ 1 := by exact_mod_cast h.le
    have e : {u : I | ENNReal.ofReal u < a} = Iio ⟨(a : ℝ), a.2, ha⟩ := by
      ext u
      simp only [mem_ofPred_eq, mem_Iio, ← Subtype.coe_lt_coe]
      rw [ENNReal.ofReal_lt_coe_iff u.2.1]
    rw [e, unitInterval.volume_Iio]
    simp

theorem excess_mass [IsProbabilityMeasure μ] (hD : Measurable D) (h : ∫⁻ w, D w ∂μ = 1) :
    ∫⁻ w, (1 - min 1 (D w)) ∂μ = ∫⁻ w, (D w - 1) ∂μ := by
  have h1 : ∫⁻ w, min 1 (D w) ∂μ + ∫⁻ w, (1 - min 1 (D w)) ∂μ = 1 := by
    rw [← lintegral_add_left (measurable_const.min hD)]
    simp [add_tsub_cancel_of_le]
  have h2 : ∫⁻ w, min 1 (D w) ∂μ + ∫⁻ w, (D w - 1) ∂μ = 1 := by
    rw [← lintegral_add_left (measurable_const.min hD)]
    refine Eq.trans (lintegral_congr fun w => ?_) h
    rcases le_total 1 (D w) with h | h
    · rw [min_eq_left h, add_tsub_cancel_of_le h]
    · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]
  have h3 : ∫⁻ w, min 1 (D w) ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans h1.le)
  exact (ENNReal.add_right_inj h3).1 (h1.trans h2.symm)

theorem excess_fresh {A : Set Ω} (hA : MeasurableSet A) :
    (∫⁻ w, (D w - 1) ∂μ) * fresh μ D A = ∫⁻ w in A, (D w - 1) ∂μ ∨ ∫⁻ w, (D w - 1) ∂μ = ⊤ := by
  by_cases ht : ∫⁻ w, (D w - 1) ∂μ = ⊤
  · exact .inr ht
  left
  unfold fresh
  split_ifs with h0
  · rw [h0, zero_mul]
    exact (le_antisymm ((setLIntegral_le_lintegral _ _).trans h0.le) zero_le).symm
  · rw [Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-- **The law of the point which is kept or redrawn.** -/
theorem pick_law [IsProbabilityMeasure μ] (hD : Measurable D) (h : ∫⁻ w, D w ∂μ = 1) :
    (μ.prod ((fresh μ D).prod (volume : Measure I))).map (pick D) = μ.withDensity D := by
  have := fresh_prob h
  ext A hA
  have hm := pick_measurable hD
  rw [Measure.map_apply hm hA, withDensity_apply _ hA, Measure.prod_apply (hm hA)]
  have key : ∀ w, ((fresh μ D).prod (volume : Measure I)) (Prod.mk w ⁻¹' (pick D ⁻¹' A)) =
      A.indicator (fun w => min 1 (D w)) w + (1 - min 1 (D w)) * fresh μ D A := by
    intro w
    have mS : MeasurableSet {u : I | ENNReal.ofReal u < D w} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_subtype_coe) measurable_const
    have e : Prod.mk w ⁻¹' (pick D ⁻¹' A) = ({w' | w ∈ A} ×ˢ {u : I | ENNReal.ofReal u < D w}) ∪ (A ×ˢ {u : I | ENNReal.ofReal u < D w}ᶜ) := by
      ext ⟨w', u⟩
      simp only [mem_preimage, pick, mem_union, mem_prod, mem_ofPred_eq, mem_compl_iff]
      split_ifs with h <;> simp [h]
    rw [e, measure_union ?_ (hA.prod mS.compl), Measure.prod_prod, Measure.prod_prod, prob_compl_eq_one_sub mS, below, mul_comm (fresh μ D A)]
    · congr 1
      by_cases hw : w ∈ A <;> simp [hw]
    · rw [Set.disjoint_left]
      rintro ⟨a, b⟩ ⟨-, h1⟩ ⟨-, h2⟩
      exact h2 h1
  simp only [key]
  have mm : Measurable fun w => min 1 (D w) := measurable_const.min hD
  rw [lintegral_add_left (mm.indicator hA), lintegral_indicator hA, lintegral_mul_const _ (show Measurable fun w => 1 - min 1 (D w) from measurable_const.sub mm), excess_mass hD h]
  have ht : ∫⁻ w, (D w - 1) ∂μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h ▸ lintegral_mono fun w => tsub_le_self)
  rw [(excess_fresh hA).resolve_right ht, ← lintegral_add_left mm]
  refine lintegral_congr fun w => ?_
  rcases le_total 1 (D w) with h | h
  · rw [min_eq_left h, add_tsub_cancel_of_le h]
  · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]

/-- The probability to redraw. -/
theorem redraw [IsProbabilityMeasure μ] (hD : Measurable D) (h : ∫⁻ w, D w ∂μ = 1) :
    (μ.prod ((fresh μ D).prod (volume : Measure I))) {t | ¬ ENNReal.ofReal t.2.2 < D t.1} = 1 - ∫⁻ w, min 1 (D w) ∂μ := by
  have := fresh_prob h
  have mS : MeasurableSet {t : Ω × Ω × I | ENNReal.ofReal t.2.2 < D t.1} :=
    measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.comp measurable_snd.snd)) (hD.comp measurable_fst)
  have e : {t : Ω × Ω × I | ¬ ENNReal.ofReal t.2.2 < D t.1} = {t | ENNReal.ofReal t.2.2 < D t.1}ᶜ := rfl
  rw [e, prob_compl_eq_one_sub mS, Measure.prod_apply mS]
  congr 1
  refine lintegral_congr fun w => ?_
  have e2 : Prod.mk w ⁻¹' {t : Ω × Ω × I | ENNReal.ofReal t.2.2 < D t.1} = univ ×ˢ {u : I | ENNReal.ofReal u < D w} := by
    ext ⟨a, b⟩; simp
  rw [e2, Measure.prod_prod, measure_univ, one_mul, below]

end pick

/-- **Independent randomness keeps the kernel.** -/
theorem neutral_extra {Ω W T B E X : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace T] [MeasurableSpace B]
    [MeasurableSpace E] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Measure W} [IsProbabilityMeasure ρ]
    {N : Ω → T × B} (hN : Measurable N) {e : Ω → E} (he : AEMeasurable e μ) {q : Kernel T E} [IsMarkovKernel q]
    (h : μ.map (fun w => (N w, e w)) = μ.map N ⊗ₘ q.comap Prod.fst measurable_fst) {F : (T × B) × W → T × X} (hF : Measurable F)
    (hF1 : ∀ v, (F v).1 = v.1.1) :
    (μ.prod ρ).map (fun t => (F (N t.1, t.2), e t.1)) = ((μ.prod ρ).map fun t => F (N t.1, t.2)) ⊗ₘ q.comap Prod.fst measurable_fst := by
  have hF' : Measurable fun t : Ω × W => F (N t.1, t.2) := hF.comp ((hN.comp measurable_fst).prodMk measurable_snd)
  have hNe : AEMeasurable (fun w => (N w, e w)) μ := hN.aemeasurable.prodMk he
  have pN : IsProbabilityMeasure (μ.map N) := (Measure.isProbabilityMeasure_map_iff hN.aemeasurable).2 inferInstance
  have pF : IsProbabilityMeasure ((μ.prod ρ).map fun t => F (N t.1, t.2)) := (Measure.isProbabilityMeasure_map_iff hF'.aemeasurable).2 inferInstance
  have pNe : IsProbabilityMeasure (μ.map fun w => (N w, e w)) := (Measure.isProbabilityMeasure_map_iff hNe).2 inferInstance
  have he1 : AEMeasurable (fun t : Ω × W => e t.1) (μ.prod ρ) := he.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  ext A hA
  have hG : Measurable fun s : ((T × B) × E) × W => (F (s.1.1, s.2), s.1.2) :=
    (hF.comp ((measurable_fst.fst).prodMk measurable_snd)).prodMk measurable_fst.snd
  rw [Measure.map_apply_of_aemeasurable (hF'.aemeasurable.prodMk he1) hA, Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hF']
  -- replace e by a measurable version
  have e1 : (μ.prod ρ) ((fun t : Ω × W => (F (N t.1, t.2), e t.1)) ⁻¹' A) =
      (μ.prod ρ) ((fun t : Ω × W => (F (N t.1, t.2), he.mk e t.1)) ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he.ae_eq_mk] with t ht
    exact propext (by change (F (N t.1, t.2), e t.1) ∈ A ↔ (F (N t.1, t.2), he.mk e t.1) ∈ A; rw [ht])
  have e2 : μ.map (fun w => (N w, he.mk e w)) = μ.map N ⊗ₘ q.comap Prod.fst measurable_fst := by
    rw [← h]; exact Measure.map_congr (he.ae_eq_mk.mono fun w hw => by simp only [hw])
  have hm := he.measurable_mk
  have mP : MeasurableSet ((fun t : Ω × W => (F (N t.1, t.2), he.mk e t.1)) ⁻¹' A) := (hF'.prodMk (hm.comp measurable_fst)) hA
  rw [e1, Measure.prod_apply_symm mP, lintegral_prod_symm]
  · refine lintegral_congr fun r => ?_
    have mA : MeasurableSet ((fun s : (T × B) × E => (F (s.1, r), s.2)) ⁻¹' A) :=
      (hG.comp (measurable_id.prodMk measurable_const)) hA
    have e3 : (fun w => (w, r)) ⁻¹' ((fun t : Ω × W => (F (N t.1, t.2), he.mk e t.1)) ⁻¹' A) =
        (fun w => (N w, he.mk e w)) ⁻¹' ((fun s : (T × B) × E => (F (s.1, r), s.2)) ⁻¹' A) := rfl
    rw [e3, ← Measure.map_apply (hN.prodMk hm) mA, e2, Measure.compProd_apply mA, lintegral_map (Kernel.measurable_kernel_prodMk_left mA) hN]
    refine lintegral_congr fun w => ?_
    simp only [Kernel.comap_apply, hF1]
    rfl
  · exact ((Kernel.measurable_kernel_prodMk_left hA).comp hF').aemeasurable

end CriticalFK.P1640

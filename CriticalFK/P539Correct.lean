import CriticalFK.P191Couple

/-! P539: exact laws. Two laws of the same variable with densities f and g differ by a change of the variable which
uses one uniform number and changes it with probability at most the mass of f - g. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P539

theorem withDensity_map_eq {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {f : A → B}
    (hf : Measurable f) {g : B → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (fun a => g (f a))).map f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs, withDensity_apply _ (hf hs), setLIntegral_map hs hg hf]

theorem correction {Ω : Type*} {E : Type} [MeasurableSpace Ω] [MeasurableSpace E] [StandardBorelSpace E]
    {P : Measure Ω} {Z : Ω → E} (hZ : Measurable Z) {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h1 : ∫⁻ ω, f ω ∂P = 1) (h2 : ∫⁻ ω, g ω ∂P = 1) :
    ∃ T : E → I → E, Measurable (Function.uncurry T) ∧
      (((P.withDensity f).map Z).prod (volume : Measure I)).map (Function.uncurry T) = (P.withDensity g).map Z ∧
      (((P.withDensity f).map Z).prod (volume : Measure I)) {z | T z.1 z.2 ≠ z.1} ≤ ∫⁻ ω, (f ω - g ω) ∂P := by
  set e := ∫⁻ ω, (f ω - g ω) ∂P with he
  have he1 : e ≤ 1 := h1 ▸ lintegral_mono fun ω => tsub_le_self
  have het : e ≠ ∞ := (he1.trans_lt ENNReal.one_lt_top).ne
  have he' : ∫⁻ ω, (g ω - f ω) ∂P = e := by
    have h3 : ∫⁻ ω, (f ω + (g ω - f ω)) ∂P = ∫⁻ ω, (g ω + (f ω - g ω)) ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [add_tsub_eq_max, add_tsub_eq_max, max_comm]
    rw [lintegral_add_left hf, lintegral_add_left hg, h1, h2] at h3
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 h3
  let m := fun ω => min (f ω) (g ω)
  have hm : Measurable m := hf.min hg
  have split1 : P.withDensity m + P.withDensity (fun ω => f ω - g ω) = P.withDensity f := by
    rw [← withDensity_add_left hm]
    congr 1
    funext ω
    change min (f ω) (g ω) + (f ω - g ω) = f ω
    rcases le_total (f ω) (g ω) with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have split2 : P.withDensity m + P.withDensity (fun ω => g ω - f ω) = P.withDensity g := by
    rw [← withDensity_add_left hm]
    congr 1
    funext ω
    change min (f ω) (g ω) + (g ω - f ω) = g ω
    rcases le_total (f ω) (g ω) with h | h
    · rw [min_eq_left h, add_tsub_cancel_of_le h]
    · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]
  let α := (P.withDensity (fun ω => f ω - g ω)).map Z
  let β := (P.withDensity (fun ω => g ω - f ω)).map Z
  have hα : α univ = e := by
    rw [Measure.map_apply hZ MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
  have hβ : β univ = e := by
    rw [Measure.map_apply hZ MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, he']
  have : IsFiniteMeasure α := ⟨by rw [hα]; exact het.lt_top⟩
  have : IsFiniteMeasure β := ⟨by rw [hβ]; exact het.lt_top⟩
  have scale {γ : Measure E} (h : γ univ = e) : e⁻¹ • e • γ = γ := by
    rw [smul_smul]
    by_cases h0 : e = 0
    · rw [h0] at h ⊢
      rw [Measure.measure_univ_eq_zero.1 h, smul_zero]
    · rw [ENNReal.inv_mul_cancel h0 het, one_smul]
  let Q : Measure (E × E) := (P.withDensity m).map (fun ω => (Z ω,Z ω)) + e⁻¹ • β.prod α
  have hZZ : Measurable fun ω => (Z ω,Z ω) := hZ.prodMk hZ
  have hQ1 : Q.map Prod.fst = (P.withDensity g).map Z := by
    rw [Measure.map_add _ _ measurable_fst, Measure.map_map measurable_fst hZZ, Measure.map_smul,
      Measure.map_fst_prod, hα, scale hβ, ← split2, Measure.map_add _ _ hZ]
    · rfl
    · exact measurable_fst.aemeasurable
  have hQ2 : Q.map Prod.snd = (P.withDensity f).map Z := by
    rw [Measure.map_add _ _ measurable_snd, Measure.map_map measurable_snd hZZ, Measure.map_smul,
      Measure.map_snd_prod, hβ, scale hα, ← split1, Measure.map_add _ _ hZ]
    · rfl
    · exact measurable_snd.aemeasurable
  have hQp : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    have h3 := congrArg (fun k => k univ) hQ2
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Measure.map_apply hZ MeasurableSet.univ,
      preimage_univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, h1] at h3
    exact h3
  obtain ⟨T, hT, hTQ⟩ := P191.noise (Q := Q)
  rw [hQ2] at hTQ
  have hT' : Measurable (fun z : E × I => (T z.1 z.2,z.1)) := hT.prodMk measurable_fst
  have hd : MeasurableSet {z : E × E | z.1 ≠ z.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  refine ⟨T, hT, ?_, ?_⟩
  · rw [← hQ1, ← hTQ, Measure.map_map measurable_fst hT']
    rfl
  · have h3 : (((P.withDensity f).map Z).prod (volume : Measure I)) {z | T z.1 z.2 ≠ z.1} = Q {z | z.1 ≠ z.2} := by
      conv_rhs => rw [← hTQ]
      rw [Measure.map_apply hT' hd]
      rfl
    rw [h3, Measure.add_apply, Measure.map_apply hZZ hd]
    have h4 : (fun ω => (Z ω,Z ω)) ⁻¹' {z : E × E | z.1 ≠ z.2} = ∅ := by ext; simp
    rw [h4, measure_empty, zero_add, Measure.smul_apply, smul_eq_mul]
    calc e⁻¹ * (β.prod α) {z | z.1 ≠ z.2} ≤ e⁻¹ * (β.prod α) univ := by gcongr; exact subset_univ _
      _ = e⁻¹ * (e * e) := by rw [← univ_prod_univ, Measure.prod_prod, hα, hβ]
      _ ≤ e := by
        rw [← mul_assoc]
        exact (mul_le_mul' (ENNReal.inv_mul_le_one e) le_rfl).trans (one_mul _).le

end CriticalFK.P539

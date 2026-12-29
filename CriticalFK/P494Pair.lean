import CriticalFK.P494Kernel

/-! P494: the pair law of the critical sphere in homogeneous coordinates: two independent critical disks of perimeter 1, weighted by
`(C/2) S²` for the total area `S`, scaled by `1/S` (page 69). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S04 S08

attribute [local instance] standard_state

/-- Two free areas against a scale and a volume. -/
theorem two_areas {J : Set ℝ} (hJ : MeasurableSet J) (hJ0 : J ⊆ Ioi 0) (hf : IsFiniteMeasure (scaleLaw J)) {G : ℝ × (ℝ × ℝ) → ℝ≥0∞}
    (hG : Measurable G) :
    ∫⁻ t, (∫⁻ v, ENNReal.ofReal (S03.d t v) * (ENNReal.ofReal (S03.d t (1 - v)) * G (t, (v / t ^ 2, (1 - v) / t ^ 2)))) ∂scaleLaw J =
      ∫⁻ x, ∫⁻ y, weight J (x + y) * G (1 / Real.sqrt (x + y), (x, y)) ∂unitArea ∂unitArea := by
  have hpos : ∀ᵐ x ∂unitArea, 0 < x := by
    unfold unitArea
    refine (ae_withDensity_iff (measurable_d1 1).ennreal_ofReal).2 (ae_of_all _ fun x hx => ?_)
    by_contra h
    exact hx (by rw [S03.d, ite_eq_right h, ENNReal.ofReal_zero])
  have md : Measurable fun p : ℝ × ℝ => S03.d p.1 p.2 := P189.measurable_d
  have h1 : ∀ᵐ x ∂unitArea, ∫⁻ y, weight J (x + y) * G (1 / Real.sqrt (x + y), (x, y)) ∂unitArea =
      ∫⁻ t, ENNReal.ofReal (S03.d t (1 - t ^ 2 * x)) * G (t, (x, (1 - t ^ 2 * x) / t ^ 2)) ∂scaleLaw J := by
    filter_upwards [hpos] with x hx
    have mF : Measurable fun t : ℝ => G (t, (x, (1 - t ^ 2 * x) / t ^ 2)) := hG.comp (by fun_prop)
    have e := free_area hJ hJ0 hx.le one_pos mF
    simp only [mul_one, one_pow, one_mul] at e
    rw [← e]
    refine lintegral_congr_ae (hpos.mono fun y hy => ?_)
    have hS : 0 < x + y := by positivity
    have e2 : (1 - (1 / Real.sqrt (x + y)) ^ 2 * x) / (1 / Real.sqrt (x + y)) ^ 2 = y := by
      rw [div_pow, Real.sq_sqrt hS.le]; field_simp; ring
    simp only
    rw [e2]
  have mD : Measurable fun p : ℝ × ℝ => S03.d p.2 (1 - p.2 ^ 2 * p.1) :=
    md.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2, 1 - p.2 ^ 2 * p.1))
  have mG : Measurable fun p : ℝ × ℝ => G (p.2, (p.1, (1 - p.2 ^ 2 * p.1) / p.2 ^ 2)) :=
    hG.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2, (p.1, (1 - p.2 ^ 2 * p.1) / p.2 ^ 2)))
  have sw := lintegral_lintegral_swap (μ := unitArea) (ν := scaleLaw J)
    (f := fun x t => ENNReal.ofReal (S03.d t (1 - t ^ 2 * x)) * G (t, (x, (1 - t ^ 2 * x) / t ^ 2))) (mD.ennreal_ofReal.mul mG).aemeasurable
  rw [lintegral_congr_ae h1, sw]
  have hJa : ∀ᵐ t ∂scaleLaw J, t ∈ J := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hJ)
  refine lintegral_congr_ae (hJa.mono fun t ht => ?_)
  have ht0 : 0 < t := hJ0 ht
  have mF : Measurable fun v : ℝ => ENNReal.ofReal (S03.d t (1 - v)) * G (t, (v / t ^ 2, (1 - v) / t ^ 2)) :=
    ((measurable_d1 t).comp (measurable_const_sub 1)).ennreal_ofReal.mul (hG.comp (by fun_prop))
  have e := unitArea_scale ht0 mF
  simp only at e ⊢
  rw [← e]
  refine lintegral_congr fun x => ?_
  rw [mul_div_cancel_left₀ _ (by positivity : t ^ 2 ≠ 0)]

/-- The scaled kernel in both parameters. -/
def scaledK : Kernel (ℝ × ℝ) DiskState := ⟨fun p => scaled p.1 p.2, measurable_scaled⟩

instance : IsMarkovKernel scaledK := ⟨fun p => scaled_prob p.1 p.2⟩

/-- Two disks and a phase, given perimeter and volume. -/
def pairK : Kernel (ℝ × ℝ) ((DiskState × DiskState) × ℝ) :=
  (scaledK ×ₖ (scaledK.comap (fun p : ℝ × ℝ => (p.1, 1 - p.2)) (by fun_prop))) ×ₖ (Kernel.const _ phaseLaw)

instance : IsMarkovKernel pairK := by unfold pairK; infer_instance

theorem pairK_apply (p : ℝ × ℝ) : pairK p = ((scaled p.1 p.2).prod (scaled p.1 (1 - p.2))).prod phaseLaw := by
  simp only [pairK, Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]; rfl

theorem measurableSet_kernel_eq : MeasurableSet {p : ℝ × ℝ | diskAreaKernel 2 p.1 p.2 = scaled p.1 p.2} := by
  have h1 : Measurable fun p : ℝ × ℝ => diskAreaKernel 2 p.1 p.2 := chosen_kernel.1
  have h2 : Measurable fun p : ℝ × ℝ => scaled p.1 p.2 := measurable_scaled
  let f := embeddingReal DiskState
  have hf : MeasurableEmbedding f := measurableEmbedding_embeddingReal DiskState
  have e : {p : ℝ × ℝ | diskAreaKernel 2 p.1 p.2 = scaled p.1 p.2} =
      {p | diskAreaKernel 2 p.1 p.2 univ = 1} ∩ ⋂ q : ℚ, {p | diskAreaKernel 2 p.1 p.2 (f ⁻¹' Iic (q : ℝ)) = scaled p.1 p.2 (f ⁻¹' Iic (q : ℝ))} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine ⟨fun h => ⟨by rw [h]; exact measure_univ, fun q => by rw [h]⟩, fun ⟨h3, h4⟩ => ?_⟩
    have i1 : IsProbabilityMeasure (diskAreaKernel 2 p.1 p.2) := ⟨h3⟩
    have key : (diskAreaKernel 2 p.1 p.2).map f = (scaled p.1 p.2).map f := by
      have j1 := (Measure.isProbabilityMeasure_map_iff (μ := diskAreaKernel 2 p.1 p.2) hf.measurable.aemeasurable).2 i1
      have j2 := (Measure.isProbabilityMeasure_map_iff (μ := scaled p.1 p.2) hf.measurable.aemeasurable).2 inferInstance
      refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ (by rw [measure_univ, measure_univ])
      intro s hs
      simp only [iUnion_singleton_eq_range, mem_range] at hs
      obtain ⟨q, rfl⟩ := hs
      rw [hf.map_apply, hf.map_apply]; exact h4 q
    ext A hA
    have := congrArg (fun μ : Measure ℝ => μ (f '' A)) key
    simpa only [hf.map_apply, hf.injective.preimage_image] using this
  rw [e]
  refine (((Measure.measurable_coe .univ).comp h1) (measurableSet_singleton _)).inter (MeasurableSet.iInter fun q => ?_)
  have hm := hf.measurable (measurableSet_Iic (a := (q : ℝ)))
  exact measurableSet_eq_fun ((Measure.measurable_coe hm).comp h1) ((Measure.measurable_coe hm).comp h2)

theorem palm_density_eq {s v : ℝ} (hs : 0 < s) : palmDensity 1 criticalPalmConstant (s, v) =
    ENNReal.ofReal (cp * s ^ (-5 : ℤ)) * (ENNReal.ofReal (S03.d s v) * ENNReal.ofReal (S03.d s (1 - v))) := by
  unfold palmDensity
  rw [areaDensity_d, areaDensity_d]
  by_cases h : 0 < v ∧ v < 1
  · rw [ite_eq_left ⟨hs, h.1, h.2⟩, mul_assoc]
    congr 2
    rw [show (-2 * (1 : ℝ) - 3) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; rfl
  · rw [ite_eq_right fun h' => h ⟨h'.2.1, h'.2.2⟩]
    rcases not_and_or.1 h with h | h
    · rw [S03.d, ite_eq_right h]; simp
    · rw [show S03.d s (1 - v) = 0 from ite_eq_right (by linarith)]; simp

theorem measurable_palm : Measurable (palmDensity 1 criticalPalmConstant) := by
  unfold palmDensity
  refine Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_const))) ?_ measurable_const
  exact ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (criticalPalmConstant * p.1 ^ (-2 * (1 : ℝ) - 3))).mul
    P189.measurable_areaDensity).mul (P189.measurable_areaDensity.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, 1 - p.2)))

theorem palm_kernel : ∀ᵐ p ∂palmParameterLaw 1 criticalPalmConstant,
    diskAreaKernel 2 p.1 p.2 = scaled p.1 p.2 ∧ diskAreaKernel 2 p.1 (1 - p.2) = scaled p.1 (1 - p.2) := by
  have h2 : ∀ᵐ p : ℝ × ℝ, p ∈ {p : ℝ × ℝ | 0 < p.1}ᶜ ∪ ({p | 0 < p.2}ᶜ ∪ {p : ℝ × ℝ | diskAreaKernel 2 p.1 p.2 = scaled p.1 p.2}) := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
    · refine ae_of_all _ fun s => ?_
      by_cases hs : 0 < s
      · filter_upwards [kernel_eq hs] with v hv
        by_cases h0 : 0 < v
        · exact Or.inr (Or.inr (hv h0))
        · exact Or.inr (Or.inl h0)
      · exact ae_of_all _ fun v => Or.inl hs
    · exact (measurableSet_lt measurable_const measurable_fst).compl.union
        ((measurableSet_lt measurable_const measurable_snd).compl.union measurableSet_kernel_eq)
  have hq : MeasurePreserving (fun p : ℝ × ℝ => (p.1, 1 - p.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_sub_left volume 1)
  rw [palmParameterLaw, ae_withDensity_iff measurable_palm]
  filter_upwards [h2, hq.quasiMeasurePreserving.ae h2] with p a b hd
  have hp : 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 := by
    by_contra hn
    exact hd (by rw [palmDensity]; exact ite_eq_right hn)
  refine ⟨((a.resolve_left fun h => h hp.1).resolve_left fun h => h hp.2.1), ?_⟩
  exact ((b.resolve_left fun h => h hp.1).resolve_left fun h => h (by simpa using hp.2.2))

theorem pair_eq : quantumPairLaw 2 criticalPalmConstant = palmParameterLaw 1 criticalPalmConstant ⊗ₘ pairK := by
  have := P189.palm_sigma criticalPalmConstant
  rw [Measure.compProd_eq_comp_prod]
  unfold quantumPairLaw matchedPairLaw
  rw [P189.shape_two]
  refine Measure.bind_congr_right ?_
  filter_upwards [palm_kernel] with p hp
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, pairK_apply, hp.1, hp.2]

end CriticalFK.P494

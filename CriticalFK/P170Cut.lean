import CriticalFK.P170Count
import CriticalFK.P170Moments

/-! P170: the law of the two side areas under the counting measure, read from the
cut identity alone. The joint kernel is either the zero kernel (excluded by
nonvanishing of the counting measure) or jointly measurable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P170
open S08 ST3

theorem measurable_diskArea : Measurable diskArea := by
  have h : Measurable (fun d : S04.DiskState => (d.2.1 : Measure ℂ) univ) :=
    (Measure.measurable_coe MeasurableSet.univ).comp
      (measurable_subtype_coe.comp measurable_snd.fst)
  exact h.ennreal_toReal

/-- The good parameters: both area kernels are probabilities with the right area. -/
def GoodKernel (γ : ℝ) (sv : ℝ × ℝ) : Prop :=
  IsProbabilityMeasure (diskAreaKernel γ sv.1 sv.2) ∧
    ∀ᵐ d ∂diskAreaKernel γ sv.1 sv.2, diskArea d = sv.2

theorem kernel_cases (γ : ℝ) : IsDiskAreaKernel γ (diskAreaKernel γ) ∨ diskAreaKernel γ = fun _ _ => 0 := by
  by_cases h : ∃ K, IsDiskAreaKernel γ K
  · left
    rw [diskAreaKernel, dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  · right
    rw [diskAreaKernel, dite_eq_right_of_eq_false (eq_false h)]

theorem goodKernel_iff (γ : ℝ) (sv : ℝ × ℝ) : GoodKernel γ sv ↔
    diskAreaKernel γ sv.1 sv.2 univ = 1 ∧
      diskAreaKernel γ sv.1 sv.2 {d | diskArea d ≠ sv.2} = 0 :=
  and_congr ⟨fun h => h.measure_univ, fun h => ⟨h⟩⟩ Iff.rfl

theorem measurableSet_good {γ : ℝ} (hK : IsDiskAreaKernel γ (diskAreaKernel γ)) :
    MeasurableSet {sv : ℝ × ℝ | GoodKernel γ sv} := by
  have hm : Measurable (fun sv : ℝ × ℝ => diskAreaKernel γ sv.1 sv.2) := hK.1
  have h1 : MeasurableSet {sv : ℝ × ℝ | diskAreaKernel γ sv.1 sv.2 univ = 1} :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton 1)
  let κ : ℝ × ℝ → Measure S04.DiskState := fun sv =>
    if diskAreaKernel γ sv.1 sv.2 univ = 1 then diskAreaKernel γ sv.1 sv.2 else 0
  have hκ : Measurable κ := Measurable.ite h1 hm measurable_const
  let k : Kernel (ℝ × ℝ) S04.DiskState := ⟨κ, hκ⟩
  have : IsFiniteKernel k := ⟨⟨1, ENNReal.one_lt_top, fun sv => by
    change κ sv univ ≤ 1
    by_cases h : diskAreaKernel γ sv.1 sv.2 univ = 1 <;> simp [κ, h]⟩⟩
  have hs : MeasurableSet {x : (ℝ × ℝ) × S04.DiskState | diskArea x.2 ≠ x.1.2} :=
    (measurableSet_eq_fun (measurable_diskArea.comp measurable_snd) measurable_fst.snd).compl
  have h2 : MeasurableSet {sv : ℝ × ℝ | κ sv {d | diskArea d ≠ sv.2} = 0} :=
    (Kernel.measurable_kernel_prodMk_left (κ := k) hs) (measurableSet_singleton 0)
  have e : {sv : ℝ × ℝ | GoodKernel γ sv} =
      {sv | diskAreaKernel γ sv.1 sv.2 univ = 1} ∩ {sv | κ sv {d | diskArea d ≠ sv.2} = 0} := by
    ext sv
    rw [mem_ofPred_eq, goodKernel_iff]
    refine and_congr_right fun h => ?_
    simp [κ, h]
  rw [e]
  exact h1.inter h2

theorem good_ae {γ r C : ℝ} (hr : r = S04.shape γ) (hr0 : 0 < r)
    (hK : IsDiskAreaKernel γ (diskAreaKernel γ)) :
    ∀ᵐ sv ∂palmParameterLaw r C, (0 < sv.1 ∧ 0 < sv.2 ∧ sv.2 < 1) ∧
      GoodKernel γ sv ∧ GoodKernel γ (sv.1, 1 - sv.2) := by
  have hg := measurableSet_good hK
  have h1 : ∀ s : ℝ, 0 < s → ∀ᵐ v : ℝ, 0 < v → GoodKernel γ (s, v) := by
    intro s hs
    have h := (hK.2 s hs).2.2.2
    have hd : Measurable (S04.areaDensity r s) :=
      (measurable_areaDensity r).comp (measurable_const.prodMk measurable_id)
    rw [← hr, S04.diskAreaLaw, ae_withDensity_iff hd] at h
    filter_upwards [h] with v hv hv0
    refine hv ?_
    rw [S04.areaDensity, ite_eq_left_of_eq_true _ _ (eq_true hv0)]
    have := Real.Gamma_pos_of_pos hr0
    have h3 := Real.rpow_pos_of_pos hs (2 * r)
    have h4 := Real.rpow_pos_of_pos hv0 (-1 - r)
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h2 : ∀ᵐ sv : ℝ × ℝ, 0 < sv.1 → 0 < sv.2 → GoodKernel γ sv := by
    rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae]
    · refine ae_of_all _ fun s => ?_
      by_cases hs : 0 < s
      · filter_upwards [h1 s hs] with v hv _ hv0 using hv hv0
      · exact ae_of_all _ fun v h => absurd h hs
    · have e : {sv : ℝ × ℝ | 0 < sv.1 → 0 < sv.2 → GoodKernel γ sv} =
          {sv | 0 < sv.1}ᶜ ∪ ({sv | 0 < sv.2}ᶜ ∪ {sv | GoodKernel γ sv}) := by
        ext sv
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
        tauto
      rw [e]
      exact (measurableSet_lt measurable_const measurable_fst).compl.union
        ((measurableSet_lt measurable_const measurable_snd).compl.union hg)
  have hq : MeasurePreserving (fun sv : ℝ × ℝ => (sv.1, 1 - sv.2)) volume volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_sub_left volume 1)
  have h3 := hq.quasiMeasurePreserving.ae h2
  rw [palmParameterLaw, ae_withDensity_iff (measurable_palmDensity r C)]
  filter_upwards [h2, h3] with sv a b hd
  have hp : 0 < sv.1 ∧ 0 < sv.2 ∧ sv.2 < 1 := by
    by_contra hn
    exact hd (by rw [palmDensity, ite_eq_right_of_eq_false _ _ (eq_false hn)])
  exact ⟨hp, a hp.1 hp.2.1, b hp.1 (by simpa using hp.2.2)⟩

instance phase_prob : IsProbabilityMeasure phaseLaw := ⟨by simp [phaseLaw]⟩

/-- Integration against the law of the glued pair of a function which is constant on fibres. -/
theorem quantumPair_ae {γ C : ℝ} (hr0 : 0 < S04.shape γ)
    (hK : IsDiskAreaKernel γ (diskAreaKernel γ)) :
    (quantumPairLaw γ C).map Prod.fst = palmParameterLaw (S04.shape γ) C ∧
    ∀ᵐ p ∂quantumPairLaw γ C, (0 < p.1.1 ∧ 0 < p.1.2 ∧ p.1.2 < 1) ∧
      diskArea p.2.1.1 = p.1.2 ∧ diskArea p.2.1.2 = 1 - p.1.2 := by
  have hg := measurableSet_good hK
  have hm : Measurable (fun sv : ℝ × ℝ => diskAreaKernel γ sv.1 sv.2) := hK.1
  let κ : ℝ × ℝ → Measure S04.DiskState := fun sv =>
    if GoodKernel γ sv then diskAreaKernel γ sv.1 sv.2 else Measure.dirac (0, 0, 0)
  have hκ : Measurable κ := Measurable.ite hg hm measurable_const
  let k : Kernel (ℝ × ℝ) S04.DiskState := ⟨κ, hκ⟩
  have hkp : IsMarkovKernel k := ⟨fun sv => by
    change IsProbabilityMeasure (κ sv)
    by_cases h : GoodKernel γ sv
    · simpa [κ, h] using h.1
    · simp only [κ, h, ite_false]; infer_instance⟩
  let k' : Kernel (ℝ × ℝ) S04.DiskState := k.comap (fun sv => (sv.1, 1 - sv.2)) (by fun_prop)
  let q : Kernel (ℝ × ℝ) QuantumPair :=
    Kernel.deterministic id measurable_id ×ₖ ((k ×ₖ k') ×ₖ Kernel.const _ phaseLaw)
  have hq (sv : ℝ × ℝ) : q sv =
      (((κ sv).prod (κ (sv.1, 1 - sv.2))).prod phaseLaw).map (fun d => (sv, d.1, d.2)) := by
    rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.prod_apply, Kernel.deterministic_apply,
      Kernel.const_apply, Measure.dirac_prod]
    rfl
  have hae := good_ae (C := C) rfl hr0 hK
  have e : quantumPairLaw γ C = (palmParameterLaw (S04.shape γ) C).bind q := by
    refine Measure.bind_congr_right ?_
    filter_upwards [hae] with sv h
    rw [hq]
    simp only [κ, h.2.1, h.2.2, ite_true]
  have hfst (sv : ℝ × ℝ) : (q sv).map Prod.fst = Measure.dirac sv := by
    rw [hq, Measure.map_map measurable_fst (by fun_prop)]
    change (((κ sv).prod (κ (sv.1, 1 - sv.2))).prod phaseLaw).map (fun _ => sv) = _
    have := hkp.isProbabilityMeasure sv
    have := hkp.isProbabilityMeasure (sv.1, 1 - sv.2)
    have a1 : IsProbabilityMeasure (κ sv) := hkp.isProbabilityMeasure sv
    have a2 : IsProbabilityMeasure (κ (sv.1, 1 - sv.2)) := hkp.isProbabilityMeasure _
    rw [Measure.map_const, measure_univ, one_smul]
  constructor
  · ext A hA
    rw [e, Measure.map_apply measurable_fst hA,
      Measure.bind_apply (measurable_fst hA) q.measurable.aemeasurable]
    calc _ = ∫⁻ sv, A.indicator 1 sv ∂palmParameterLaw (S04.shape γ) C :=
          lintegral_congr fun sv => by
            rw [← Measure.map_apply measurable_fst hA, hfst, Measure.dirac_apply' _ hA]
      _ = _ := lintegral_indicator_one hA
  · have hs : MeasurableSet {p : QuantumPair | (0 < p.1.1 ∧ 0 < p.1.2 ∧ p.1.2 < 1) ∧
        diskArea p.2.1.1 = p.1.2 ∧ diskArea p.2.1.2 = 1 - p.1.2} := by
      refine ((measurableSet_lt measurable_const measurable_fst.fst).inter
        ((measurableSet_lt measurable_const measurable_fst.snd).inter
          (measurableSet_lt measurable_fst.snd measurable_const))).inter
        ((measurableSet_eq_fun (measurable_diskArea.comp measurable_snd.fst.fst)
          measurable_fst.snd).inter
        (measurableSet_eq_fun (measurable_diskArea.comp measurable_snd.fst.snd)
          (measurable_const.sub measurable_fst.snd)))
    rw [ae_iff, e, ← compl_ofPred, Measure.bind_apply hs.compl q.measurable.aemeasurable]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae] with sv h
    have a1 : IsProbabilityMeasure (κ sv) := hkp.isProbabilityMeasure sv
    have a2 : IsProbabilityMeasure (κ (sv.1, 1 - sv.2)) := hkp.isProbabilityMeasure _
    change q sv _ = 0
    rw [hq, ← mem_ae_iff, mem_ae_map_iff (by fun_prop) hs]
    have b1 : ∀ᵐ d ∂κ sv, diskArea d = sv.2 := by
      simpa only [κ, h.2.1, ite_true] using h.2.1.2
    have b2 : ∀ᵐ d ∂κ (sv.1, 1 - sv.2), diskArea d = 1 - sv.2 := by
      simpa only [κ, h.2.2, ite_true] using h.2.2.2
    have c1 := (Measure.quasiMeasurePreserving_fst (μ := κ sv) (ν := κ (sv.1, 1 - sv.2))).ae b1
    have c2 := (Measure.quasiMeasurePreserving_snd (μ := κ sv) (ν := κ (sv.1, 1 - sv.2))).ae b2
    have c := (Measure.quasiMeasurePreserving_fst
      (μ := (κ sv).prod (κ (sv.1, 1 - sv.2))) (ν := phaseLaw)).ae (c1.and c2)
    filter_upwards [c] with d hd
    exact ⟨h.1, hd⟩

end CriticalFK.P170

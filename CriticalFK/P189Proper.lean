import CriticalFK.P189Cut
import CriticalFK.P88Canon
import CriticalFK.P101DiskLaw
import MoT.SrfBase

/-! P189: almost every pair of the critical cut law is read correctly, and this law is sigma-finite. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P189
open S04 S08 S09

/-! ### The correct readings form a Borel set -/

theorem measurable_chart : Measurable (diskChartBoundary 2) := by
  have h1 : Measurable (halfLength 2) := P88.measurable_smul_measure (P88.measurable_boundaryInitial 2
    ⟨isOpen_compl_singleton, fun x _ => ⟨1, one_pos, by rw [inter_comm]; rfl⟩⟩) _
  exact (Measure.measurable_map _ (by unfold S04.cayley; fun_prop)).comp (h1.comp (MoT.measurable_chg 2 conf_cayley))

theorem measurable_unitChart : Measurable unitChart := MoT.measurable_chg 2 conf_logUncayley

theorem measurable_goodReading (h4 : CriticalFK.S04.U4_3_intrinsic_version) : MeasurableSet {h : StripField | GoodReading h} := by
  obtain ⟨m1, m2, -, -⟩ := h4.2.2 2 (Or.inr rfl)
  refine measurable_unitChart (t := {k : S04.DiskField | k ∈ intrinsicGood 2 ∧ intrinsicDiskBoundary 2 k = diskChartBoundary 2 k}) ?_
  obtain ⟨C, hC, hCm, hCe⟩ := P88.exists_test (X := ℂ)
  have e : {k : S04.DiskField | k ∈ intrinsicGood 2 ∧ intrinsicDiskBoundary 2 k = diskChartBoundary 2 k} =
      intrinsicGood 2 ∩ ⋂ A ∈ C, {k | (intrinsicGood 2).indicator (intrinsicDiskBoundary 2) k A = diskChartBoundary 2 k A} := by
    ext k
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun A _ => by rw [indicator_of_mem h1, h2]⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, hCe _ _ h1.2.1 fun A hA => ?_⟩
      have := h2 A hA
      rwa [indicator_of_mem h1] at this
  rw [e]
  refine m1.inter (MeasurableSet.biInter hC fun A hA => ?_)
  exact measurableSet_eq_fun ((Measure.measurable_coe (hCm A hA)).comp m2) ((Measure.measurable_coe (hCm A hA)).comp measurable_chart)

/-! ### The area law and the area kernel -/

theorem areaDensity_pos {s v : ℝ} (hs : 0 < s) (hv : 0 < v) : areaDensity 1 s v ≠ 0 := by
  unfold areaDensity
  rw [ite_eq_left hv]
  refine (ENNReal.ofReal_pos.2 ?_).ne'
  have := Real.Gamma_pos_of_pos one_pos
  have := Real.rpow_pos_of_pos hs (2 * 1)
  have := Real.rpow_pos_of_pos hv (-1 - 1)
  positivity

theorem measurable_areaDensity : Measurable fun p : ℝ × ℝ => areaDensity 1 p.1 p.2 := by
  unfold areaDensity
  refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
  fun_prop

theorem ae_area {s : ℝ} (hs : 0 < s) {p : ℝ → Prop} (h : ∀ᵐ v ∂diskAreaLaw 1 s, p v) : ∀ᵐ v : ℝ, 0 < v → p v := by
  have h1 := (ae_withDensity_iff (measurable_areaDensity.comp (measurable_const.prodMk measurable_id))).1 h
  exact h1.mono fun v hv h0 => hv (areaDensity_pos hs h0)

theorem shape_two : shape 2 = 1 := by norm_num [shape]

/-- Almost every critical disk is read correctly. -/
theorem criticalDisk_good (h4 : CriticalFK.S04.U4_3_intrinsic_version)
    {s : ℝ} (hs : 0 < s) : ∀ᵐ d ∂diskLaw 2 s, GoodReading d.1 := by
  have hm : AEMeasurable (fun ω => diskState 2 (S04.diskField 2 s ω)) (shapeLaw 2) :=
    ((P101.measurable_state 2).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hf : AEMeasurable (fun ω => S04.diskField 2 s ω) (shapeLaw 2) := measurable_fst.comp_aemeasurable hm
  have h1 := (h4.2.2 2 (Or.inr rfl)).2.2.1 s hs
  have m1 : Measurable (chg 2 hWin Complex.log : StripField → HField) := MoT.measurable_chg 2 conf_log
  have h2 := ae_of_ae_map (m1.comp_aemeasurable hf) (ae_of_ae_map (MoT.measurable_chg 2 conf_uncayley).aemeasurable h1)
  unfold diskLaw
  refine (ae_map_iff hm (measurable_fst (measurable_goodReading h4))).2 ?_
  filter_upwards [h2] with ω hω
  have e : chg 2 dWin uncayley (chg 2 hWin Complex.log (S04.diskField 2 s ω)) = unitChart (S04.diskField 2 s ω) :=
    chg_comp 2 conf_log conf_uncayley _
  rw [Function.comp_apply, e] at hω
  exact hω

def goodParameters : Set (ℝ × ℝ) :=
  {p | diskAreaKernel 2 p.1 p.2 {d | ¬ GoodReading d.1} = 0 ∧ diskAreaKernel 2 p.1 p.2 univ = 1}

theorem measurable_goodParameters (h4 : CriticalFK.S04.U4_3_intrinsic_version) (h : IsDiskAreaKernel 2 (diskAreaKernel 2)) :
    MeasurableSet goodParameters := by
  have hK : Measurable fun p : ℝ × ℝ => diskAreaKernel 2 p.1 p.2 := h.1
  exact (((Measure.measurable_coe (measurable_fst (measurable_goodReading h4)).compl).comp hK) (measurableSet_singleton _)).inter
    (((Measure.measurable_coe MeasurableSet.univ).comp hK) (measurableSet_singleton _))

theorem ae_goodParameters (h4 : CriticalFK.S04.U4_3_intrinsic_version) (h : IsDiskAreaKernel 2 (diskAreaKernel 2)) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ v : ℝ, 0 < v → (s, v) ∈ goodParameters := by
  obtain ⟨k0, -, k2, k3⟩ := h.2 s hs
  have h1 := criticalDisk_good h4 hs
  rw [k2] at h1
  rw [shape_two] at h1 k3
  refine ae_area hs ?_
  filter_upwards [Measure.ae_ae_of_ae_bind k0.aemeasurable h1, k3] with v h2 h3
  exact ⟨ae_iff.1 h2, h3.1.measure_univ⟩

theorem palm_good (h4 : CriticalFK.S04.U4_3_intrinsic_version) (h : IsDiskAreaKernel 2 (diskAreaKernel 2)) (C : ℝ) :
    ∀ᵐ p ∂palmParameterLaw 1 C, p ∈ goodParameters ∧ (p.1, 1 - p.2) ∈ goodParameters := by
  have m := measurable_goodParameters h4 h
  have r : Measurable fun p : ℝ × ℝ => (p.1, 1 - p.2) := by fun_prop
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 → 0 < p.2 → p.2 < 1 → p ∈ goodParameters ∧ (p.1, 1 - p.2) ∈ goodParameters} := by
    have e : ∀ A B C D : ℝ × ℝ → Prop, {p | A p → B p → C p → D p} = {p | A p}ᶜ ∪ ({p | B p}ᶜ ∪ ({p | C p}ᶜ ∪ {p | D p})) := fun A B C D => by
      ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
    rw [e]
    exact ((measurableSet_lt measurable_const measurable_fst).compl).union
      (((measurableSet_lt measurable_const measurable_snd).compl).union
        (((measurableSet_lt measurable_snd measurable_const).compl).union (m.inter (r m))))
  have hv : ∀ᵐ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → p.2 < 1 → p ∈ goodParameters ∧ (p.1, 1 - p.2) ∈ goodParameters := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 (ae_of_all _ fun s => ?_)
    by_cases hs : 0 < s
    · have a1 := ae_goodParameters h4 h hs
      have a2 : ∀ᵐ v : ℝ, 0 < 1 - v → (s, 1 - v) ∈ goodParameters :=
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).quasiMeasurePreserving.ae a1
      filter_upwards [a1, a2] with v b1 b2 _ h0 h1 using ⟨b1 h0, b2 (by linarith)⟩
    · exact ae_of_all _ fun v h0 => absurd h0 hs
  unfold palmParameterLaw
  have hd : Measurable (palmDensity 1 C) := by
    unfold palmDensity
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const))
    · exact (Measurable.ennreal_ofReal (by fun_prop)).mul measurable_areaDensity |>.mul (measurable_areaDensity.comp r)
  refine (ae_withDensity_iff hd).2 (hv.mono fun p hp h0 => ?_)
  have : 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 := by by_contra hc; exact h0 (ite_eq_right hc)
  exact hp this.1 this.2.1 this.2.2

theorem palm_sigma (C : ℝ) : SigmaFinite (palmParameterLaw 1 C) := by
  refine SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun p => ?_)
  unfold palmDensity areaDensity
  split_ifs <;> simp [ENNReal.mul_eq_top]

instance phase_probability : IsProbabilityMeasure phaseLaw := ⟨by simp [phaseLaw]⟩

/-- The pair law as a mixture of probability kernels: its parameters have the prescribed law and
almost every pair is proper. -/
theorem pair_facts_of (h4 : CriticalFK.S04.U4_3_intrinsic_version) (h : IsDiskAreaKernel 2 (diskAreaKernel 2)) :
    (quantumPairLaw 2 criticalPalmConstant).map Prod.fst = palmParameterLaw 1 criticalPalmConstant ∧
    ∀ᵐ p ∂quantumPairLaw 2 criticalPalmConstant, ProperPair p := by
  have mA := measurable_goodParameters h4 h
  have hK : Measurable fun p : ℝ × ℝ => diskAreaKernel 2 p.1 p.2 := h.1
  have r : Measurable fun p : ℝ × ℝ => (p.1, 1 - p.2) := by fun_prop
  have := palm_sigma criticalPalmConstant
  have d0 : DiskState := diskState 2 0
  let K' : Kernel (ℝ × ℝ) DiskState :=
    ⟨fun p => if p ∈ goodParameters then diskAreaKernel 2 p.1 p.2 else Measure.dirac d0, Measurable.ite mA hK measurable_const⟩
  have hK' : ∀ p, K' p = if p ∈ goodParameters then diskAreaKernel 2 p.1 p.2 else Measure.dirac d0 := fun _ => rfl
  have : IsMarkovKernel K' := ⟨fun p => by
    rw [hK']; split_ifs with hp
    · exact ⟨hp.2⟩
    · infer_instance⟩
  let κ : Kernel (ℝ × ℝ) ((DiskState × DiskState) × ℝ) := (K' ×ₖ (K'.comap _ r)) ×ₖ (Kernel.const _ phaseLaw)
  have hκ : ∀ p, κ p = ((K' p).prod (K' (p.1, 1 - p.2))).prod phaseLaw := fun p => by
    simp only [κ, Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]
  have e : quantumPairLaw 2 criticalPalmConstant = palmParameterLaw 1 criticalPalmConstant ⊗ₘ κ := by
    rw [Measure.compProd_eq_comp_prod]
    unfold quantumPairLaw matchedPairLaw
    rw [shape_two]
    refine Measure.bind_congr_right ?_
    filter_upwards [palm_good h4 h criticalPalmConstant] with p hp
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, hκ, hK', hK', ite_eq_left hp.1, ite_eq_left hp.2]
  rw [e]
  refine ⟨Measure.fst_compProd _ _, ?_⟩
  have mG : MeasurableSet {d : DiskState | GoodReading d.1} := measurable_fst (measurable_goodReading h4)
  have mP : MeasurableSet {p : QuantumPair | ProperPair p} :=
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)) mG).inter
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)) mG)
  refine (Measure.ae_compProd_iff mP).2 ?_
  filter_upwards [palm_good h4 h criticalPalmConstant] with p hp
  have g1 : ∀ᵐ d ∂K' p, GoodReading d.1 := by rw [hK', ite_eq_left hp.1]; exact hp.1.1
  have g2 : ∀ᵐ d ∂K' (p.1, 1 - p.2), GoodReading d.1 := by rw [hK', ite_eq_left hp.2]; exact hp.2.1
  rw [hκ]
  have f1 : ∀ᵐ q ∂((K' p).prod (K' (p.1, 1 - p.2))), GoodReading q.1.1 ∧ GoodReading q.2.1 :=
    (Measure.quasiMeasurePreserving_fst.ae g1).and (Measure.quasiMeasurePreserving_snd.ae g2)
  exact Measure.quasiMeasurePreserving_fst.ae f1

/-- The pair law is sigma-finite and almost every pair is proper. If no jointly measurable family of
area kernels existed, the law would be zero. -/
theorem pair_facts (h4 : CriticalFK.S04.U4_3_intrinsic_version) :
    SigmaFinite (quantumPairLaw 2 criticalPalmConstant) ∧
    ∀ᵐ p ∂quantumPairLaw 2 criticalPalmConstant, ProperPair p := by
  by_cases hex : ∃ K, IsDiskAreaKernel 2 K
  · obtain ⟨q1, q2⟩ := pair_facts_of h4 (by rw [show diskAreaKernel 2 = hex.choose from dite_eq_left hex]; exact hex.choose_spec)
    have := palm_sigma criticalPalmConstant
    exact ⟨SigmaFinite.of_map _ measurable_fst.aemeasurable (by rw [q1]; infer_instance), q2⟩
  · have e : diskAreaKernel 2 = fun _ _ => 0 := dite_eq_right hex
    have e0 : quantumPairLaw 2 criticalPalmConstant = 0 := by
      unfold quantumPairLaw matchedPairLaw
      rw [e]
      simp
    rw [e0]
    exact ⟨inferInstance, by simp⟩

end CriticalFK.P189

import CriticalFK.P291Inv
import CriticalFK.P189Proper
import CriticalFK.P494Kernel

/-! P639, part 5: almost every pair of critical disks has a critical boundary length in every chart, on both disks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P639
open S04 S08 P189

/-- The field of a disk on the half-plane. -/
def hf (d : DiskState) : HField := chg 2 hWin Complex.log d.1

/-- A Borel set of disks with nice fields, of full measure for every perimeter. -/
theorem exists_nice : ∃ A : Set DiskState, MeasurableSet A ∧ (∀ d ∈ A, P291.Nice (hf d)) ∧
    ∀ s : ℝ, ∀ᵐ d ∂diskLaw 2 s, d ∈ A := by
  have hP := P88.half_prob (γ := 2) (Or.inr rfl) 1
  obtain ⟨G, mG, hG, haG, -, hsh⟩ := P291.exists_good (p := P291.Nice) (fun a ha h => P291.nice_dil ha) (fun c h => P291.nice_shift)
    (P291.nice_ae (P88.half_edge_law 2 1))
  have ml : Measurable (chg 2 hWin Complex.log : StripField → HField) := MoT.measurable_chg 2 conf_log
  have mA : MeasurableSet {d : DiskState | hf d ∈ G} := (ml.comp measurable_fst) mG
  refine ⟨{d | hf d ∈ G}, mA, fun d hd => hG _ hd, fun s => ?_⟩
  have key : ∀ (t : ℝ) (ω : StripNoise), P88.halfSample 2 t ω ∈ G ↔ chg 2 hWin Complex.log (stripShape 2 ω) ∈ G := fun t ω => by
    unfold P88.halfSample S04.diskField
    rw [S08J.chg_shift conf_log]
    exact hsh _ _
  have h1 : ∀ᵐ ω ∂shapeLaw 2, P88.halfSample 2 1 ω ∈ G := ae_of_ae_map (P88.measurable_halfSample 2 1).aemeasurable haG
  have hm : AEMeasurable (fun ω => diskState 2 (S04.diskField 2 s ω)) (shapeLaw 2) :=
    ((P101.measurable_state 2).comp (measurable_const.prodMk measurable_id)).aemeasurable
  unfold diskLaw
  refine (ae_map_iff hm mA).2 ?_
  filter_upwards [h1] with ω hω
  exact (key s ω).2 ((key 1 ω).1 hω)

/-- What holds for almost every disk of every perimeter holds for both disks of almost every pair. -/
theorem pair_ae {A : Set DiskState} (mA : MeasurableSet A) (hA : ∀ s : ℝ, 0 < s → ∀ᵐ d ∂diskLaw 2 s, d ∈ A) :
    ∀ᵐ p ∂quantumPairLaw 2 criticalPalmConstant, p.2.1.1 ∈ A ∧ p.2.1.2 ∈ A := by
  have h : IsDiskAreaKernel 2 (diskAreaKernel 2) := P494.chosen_kernel
  have hK : Measurable fun p : ℝ × ℝ => diskAreaKernel 2 p.1 p.2 := h.1
  let P : Set (ℝ × ℝ) := {p | diskAreaKernel 2 p.1 p.2 Aᶜ = 0 ∧ diskAreaKernel 2 p.1 p.2 univ = 1}
  have mP : MeasurableSet P := (((Measure.measurable_coe mA.compl).comp hK) (measurableSet_singleton _)).inter
    (((Measure.measurable_coe MeasurableSet.univ).comp hK) (measurableSet_singleton _))
  have r : Measurable fun p : ℝ × ℝ => (p.1, 1 - p.2) := by fun_prop
  have h1 : ∀ {s : ℝ}, 0 < s → ∀ᵐ v : ℝ, 0 < v → (s, v) ∈ P := fun {s} hs => by
    obtain ⟨k0, -, k2, k3⟩ := h.2 s hs
    have h1 := hA s hs
    rw [k2] at h1
    rw [shape_two] at h1 k3
    refine ae_area hs ?_
    filter_upwards [Measure.ae_ae_of_ae_bind k0.aemeasurable h1, k3] with v h2 h3
    exact ⟨ae_iff.1 h2, h3.1.measure_univ⟩
  have h2 : ∀ᵐ p ∂palmParameterLaw 1 criticalPalmConstant, p ∈ P ∧ (p.1, 1 - p.2) ∈ P := by
    have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 → 0 < p.2 → p.2 < 1 → p ∈ P ∧ (p.1, 1 - p.2) ∈ P} := by
      have e : {p : ℝ × ℝ | 0 < p.1 → 0 < p.2 → p.2 < 1 → p ∈ P ∧ (p.1, 1 - p.2) ∈ P} =
          {p | 0 < p.1}ᶜ ∪ ({p | 0 < p.2}ᶜ ∪ ({p | p.2 < 1}ᶜ ∪ (P ∩ (fun p => (p.1, 1 - p.2)) ⁻¹' P))) := by
        ext p; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage]; tauto
      rw [e]
      exact ((measurableSet_lt measurable_const measurable_fst).compl).union
        (((measurableSet_lt measurable_const measurable_snd).compl).union
          (((measurableSet_lt measurable_snd measurable_const).compl).union (mP.inter (r mP))))
    have hv : ∀ᵐ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → p.2 < 1 → p ∈ P ∧ (p.1, 1 - p.2) ∈ P := by
      rw [Measure.volume_eq_prod]
      refine (Measure.ae_prod_mem_iff_ae_ae_mem hm).2 (ae_of_all _ fun s => ?_)
      by_cases hs : 0 < s
      · have a1 := h1 hs
        have a2 : ∀ᵐ v : ℝ, 0 < 1 - v → (s, 1 - v) ∈ P :=
          (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).quasiMeasurePreserving.ae a1
        filter_upwards [a1, a2] with v b1 b2 _ h0 h1 using ⟨b1 h0, b2 (by linarith)⟩
      · exact ae_of_all _ fun v h0 => absurd h0 hs
    unfold palmParameterLaw
    have hd : Measurable (palmDensity 1 criticalPalmConstant) := by
      unfold palmDensity
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_const))
      · exact (Measurable.ennreal_ofReal (by fun_prop)).mul measurable_areaDensity |>.mul (measurable_areaDensity.comp r)
    refine (ae_withDensity_iff hd).2 (hv.mono fun p hp h0 => ?_)
    have : 0 < p.1 ∧ 0 < p.2 ∧ p.2 < 1 := by by_contra hc; exact h0 (ite_eq_right hc)
    exact hp this.1 this.2.1 this.2.2
  have := palm_sigma criticalPalmConstant
  have d0 : DiskState := diskState 2 0
  let K' : Kernel (ℝ × ℝ) DiskState :=
    ⟨fun p => if p ∈ P then diskAreaKernel 2 p.1 p.2 else Measure.dirac d0, Measurable.ite mP hK measurable_const⟩
  have hK' : ∀ p, K' p = if p ∈ P then diskAreaKernel 2 p.1 p.2 else Measure.dirac d0 := fun _ => rfl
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
    filter_upwards [h2] with p hp
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, hκ, hK', hK', ite_eq_left hp.1, ite_eq_left hp.2]
  rw [e]
  have mQ : MeasurableSet {p : QuantumPair | p.2.1.1 ∈ A ∧ p.2.1.2 ∈ A} :=
    ((measurable_fst.comp (measurable_fst.comp measurable_snd)) mA).inter
      ((measurable_snd.comp (measurable_fst.comp measurable_snd)) mA)
  refine (Measure.ae_compProd_iff mQ).2 ?_
  filter_upwards [h2] with p hp
  have g1 : ∀ᵐ d ∂K' p, d ∈ A := by rw [hK', ite_eq_left hp.1]; exact hp.1.1
  have g2 : ∀ᵐ d ∂K' (p.1, 1 - p.2), d ∈ A := by rw [hK', ite_eq_left hp.2]; exact hp.2.1
  rw [hκ]
  exact Measure.quasiMeasurePreserving_fst.ae
    ((Measure.quasiMeasurePreserving_fst.ae g1).and (Measure.quasiMeasurePreserving_snd.ae g2))

/-- Almost every pair is nice on both sides. -/
theorem pair_nice : ∀ᵐ p ∂quantumPairLaw 2 criticalPalmConstant, P291.Nice (hf p.2.1.1) ∧ P291.Nice (hf p.2.1.2) := by
  obtain ⟨A, mA, h1, h2⟩ := exists_nice
  exact (pair_ae mA fun s _ => h2 s).mono fun p hp => ⟨h1 _ hp.1, h1 _ hp.2⟩

end CriticalFK.P639

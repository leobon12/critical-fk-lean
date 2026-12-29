import CriticalFK.P227Condition
import CriticalFK.P227Transfer
import CriticalFK.P227Measurable
import CriticalFK.S11StatementsPaths
import CriticalFK.P223Transit

/-! P227: the path of a caller between two ends drawn from its own length is an ordinary path in the sense of P6.13; the
same holds for every sample whose law is absolutely continuous to that one. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

theorem mean_meas : Measurable fun a : PathData => a.2.1 * S10.heightGap := measurable_snd.fst.mul measurable_const

/-- The Gaussian filling of a caller. -/
abbrev fill : Kernel PathData (Fld dWin) := freshKernel (fun a : PathData => a.2.1 * S10.heightGap) mean_meas

def seedK : Kernel QuantumChart ℂ := ⟨fun q => seedLaw 0 (rim q), measurable_seedLaw 0 measurable_rim⟩
instance : IsMarkovKernel seedK := ⟨fun q => seed_prob 0 (rim q)⟩

/-- Two ends of a caller. -/
def pairK : Kernel QuantumChart (ℂ × ℂ) := seedK ×ₖ seedK
instance : IsMarkovKernel pairK := by unfold pairK; infer_instance

def slotData (d : DepthReader) (s n : ℕ) (x : ComparisonBase × (ℂ × ℂ)) : PathData :=
  (x.1.quantum s n, (slotCaller d x.1 s n).node.mean, x.2.1, x.2.2)

def slotLaw (d : DepthReader) (P : Measure ComparisonBase) (s n : ℕ) : Measure (ComparisonBase × (ℂ × ℂ)) :=
  (P.restrict {b | Present d b s n}) ⊗ₘ (pairK.comap (fun b => b.quantum s n) (measurable_quantum s n))

instance (d : DepthReader) (P : Measure ComparisonBase) [IsFiniteMeasure P] (s n : ℕ) : IsFiniteMeasure (slotLaw d P s n) := by
  unfold slotLaw; infer_instance

variable {d : DepthReader} {P : Measure ComparisonBase} [IsProbabilityMeasure P] {s n : ℕ}

theorem mean_ae (hP : CallerBirthMarginal d P s n) :
    AEMeasurable (fun b => (slotCaller d b s n).node.mean) (P.restrict {b | Present d b s n}) := by
  have h := hP.1.snd.div_const S10.heightGap
  refine h.congr (ae_of_all _ fun b => ?_)
  show (slotCaller d b s n).node.mean * S10.heightGap / S10.heightGap = _
  exact mul_div_cancel_right₀ _ S10.heightGap_pos.ne'

theorem data_ae (hP : CallerBirthMarginal d P s n) : AEMeasurable (slotData d s n) (slotLaw d P s n) := by
  have h1 : Measurable fun x : ComparisonBase × (ℂ × ℂ) => x.1.quantum s n := (measurable_quantum s n).comp measurable_fst
  have h2 : AEMeasurable (fun x : ComparisonBase × (ℂ × ℂ) => (slotCaller d x.1 s n).node.mean) (slotLaw d P s n) :=
    (mean_ae hP).comp_quasiMeasurePreserving ⟨measurable_fst, by
      show ((_ : Measure ComparisonBase) ⊗ₘ _).map Prod.fst ≪ _
      rw [← Measure.fst, Measure.fst_compProd]⟩
  exact h1.aemeasurable.prodMk (h2.prodMk (measurable_snd.fst.prodMk measurable_snd.snd).aemeasurable)

theorem field_ae (hP : CallerBirthMarginal d P s n) : AEMeasurable (fun x : ComparisonBase × (ℂ × ℂ) => unitScalar d x.1 s n) (slotLaw d P s n) :=
  hP.2.1.comp_quasiMeasurePreserving ⟨measurable_fst, by
    show ((_ : Measure ComparisonBase) ⊗ₘ _).map Prod.fst ≪ _
    rw [← Measure.fst, Measure.fst_compProd]⟩

theorem ordinary_fibre (hP : CallerBirthMarginal d P s n) {N : Set (PathData × Fld dWin)} (hN : MeasurableSet N) (h0 : ((slotLaw d P s n).map (slotData d s n) ⊗ₘ fill) N = 0) :
    ∀ᵐ b ∂P.restrict {b | Present d b s n}, pairK (b.quantum s n) {p | (slotData d s n (b, p), unitScalar d b s n) ∈ N} = 0 := by
  set M := P.restrict {b | Present d b s n} with hM
  have hq := measurable_quantum s n
  have hgap := S10.heightGap_pos.ne'
  let D : CallerMetadata × QuantumChart → ℂ × ℂ → PathData := fun x p => (x.2, x.1.2 / S10.heightGap, p.1, p.2)
  have hD : Measurable fun y : (CallerMetadata × QuantumChart) × (ℂ × ℂ) => D y.1 y.2 :=
    measurable_fst.snd.prodMk ((measurable_fst.fst.snd.div_const _).prodMk (measurable_snd.fst.prodMk measurable_snd.snd))
  have hDb : ∀ b p, D (callerMetadata d b s n, b.quantum s n) p = slotData d s n (b, p) := fun b p => by
    show (_, (slotCaller d b s n).node.mean * S10.heightGap / S10.heightGap, _, _) = _
    rw [mul_div_cancel_right₀ _ hgap]; rfl
  have hNs : MeasurableSet {y : ((CallerMetadata × QuantumChart) × Fld dWin) × (ℂ × ℂ) | (D y.1.1 y.2, y.1.2) ∈ N} :=
    ((hD.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd) hN
  let κ : Kernel ((CallerMetadata × QuantumChart) × Fld dWin) (ℂ × ℂ) := pairK.comap (fun y => y.1.2) measurable_fst.snd
  let Z : Set ((CallerMetadata × QuantumChart) × Fld dWin) := {y | κ y {p | (D y.1 p, y.2) ∈ N} ≠ 0}
  have hZ : MeasurableSet Z := (Kernel.measurable_kernel_prodMk_left (κ := κ) hNs) (measurableSet_singleton 0).compl
  -- the fibres of N are null
  have h1 : ∀ᵐ b ∂M, ∀ᵐ p ∂pairK (b.quantum s n), gffLaw dWin (fun _ => (callerMetadata d b s n).2) {k | (slotData d s n (b, p), k) ∈ N} = 0 := by
    rw [Measure.compProd_apply hN, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)] at h0
    have h2 : ∀ᵐ x ∂slotLaw d P s n, fill (slotData d s n x) (Prod.mk (slotData d s n x) ⁻¹' N) = 0 := ae_of_ae_map (data_ae hP) h0
    unfold slotLaw at h2
    filter_upwards [Measure.ae_ae_of_ae_compProd h2] with b hb
    filter_upwards [hb] with p hp
    exact hp
  have h3 : ∀ᵐ b ∂M, gffLaw dWin (fun _ => (callerMetadata d b s n).2) (Prod.mk (callerMetadata d b s n, b.quantum s n) ⁻¹' Z) = 0 := by
    filter_upwards [h1] with b hb
    have hfin : IsProbabilityMeasure (gffLaw dWin fun _ => (callerMetadata d b s n).2) :=
      N25_2.isProbabilityMeasure_gffLaw P226.adm_disk' (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)
    have hS : MeasurableSet {y : (ℂ × ℂ) × Fld dWin | (D (callerMetadata d b s n, b.quantum s n) y.1, y.2) ∈ N} :=
      ((hD.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd) hN
    have h4 : ((pairK (b.quantum s n)).prod (gffLaw dWin fun _ => (callerMetadata d b s n).2))
        {y : (ℂ × ℂ) × Fld dWin | (D (callerMetadata d b s n, b.quantum s n) y.1, y.2) ∈ N} = 0 := by
      rw [Measure.measure_prod_null hS]
      filter_upwards [hb] with p hp
      have e : Prod.mk p ⁻¹' {y : (ℂ × ℂ) × Fld dWin | (D (callerMetadata d b s n, b.quantum s n) y.1, y.2) ∈ N} = {k | (slotData d s n (b, p), k) ∈ N} := by
        ext k; show (D _ p, k) ∈ N ↔ _; rw [hDb]; rfl
      rw [e]; exact hp
    rw [Measure.prod_apply_symm hS, lintegral_eq_zero_iff (measurable_measure_prodMk_right hS)] at h4
    exact measure_eq_zero_iff_ae_notMem.2 (h4.mono fun k hk hh => hh hk)
  -- the field avoids the exceptional set
  have h5 : ∀ᵐ b ∂M, ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n) ∉ Z := by
    have hmq : AEMeasurable (fun b => (callerMetadata d b s n, b.quantum s n)) M := hP.1.prodMk hq.aemeasurable
    have hac := hP.2.2.2
    have hc : Measurable fun x : CallerMetadata × QuantumChart => x.1.2 := measurable_fst.snd
    rw [fresh_bind _ (fun x : CallerMetadata × QuantumChart => x.1.2) hc] at hac
    refine ae_of_ae_map (hmq.prodMk hP.2.1) (measure_eq_zero_iff_ae_notMem.1 (hac ?_))
    rw [Measure.compProd_apply hZ, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hZ)]
    exact (ae_map_iff hmq ((Kernel.measurable_kernel_prodMk_left (κ := freshKernel (fun x : CallerMetadata × QuantumChart => x.1.2) hc) hZ) (measurableSet_singleton 0))).2 h3
  filter_upwards [h5] with b hb
  have h6 : κ ((callerMetadata d b s n, b.quantum s n), unitScalar d b s n) {p | (D (callerMetadata d b s n, b.quantum s n) p, unitScalar d b s n) ∈ N} = 0 := not_not.1 hb
  simp only [hDb] at h6
  exact h6

/-- **The filling is fresh given the chart, the mean and the two ends.** -/
theorem ordinary_core (hP : CallerBirthMarginal d P s n) :
    (slotLaw d P s n).map (fun x => (slotData d s n x, unitScalar d x.1 s n)) ≪ (slotLaw d P s n).map (slotData d s n) ⊗ₘ fill := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have h5 := ordinary_fibre hP hN h0
  set M := P.restrict {b | Present d b s n} with hM
  have hq := measurable_quantum s n
  -- back
  have hj : AEMeasurable (fun x => (slotData d s n x, unitScalar d x.1 s n)) (slotLaw d P s n) := (data_ae hP).prodMk (field_ae hP)
  rw [Measure.map_apply_of_aemeasurable hj hN]
  -- a measurable version of the field and the mean
  let u := hP.2.1.mk
  let μ := (mean_ae hP).mk
  let g : ComparisonBase × (ℂ × ℂ) → PathData × Fld dWin := fun x => ((x.1.quantum s n, μ x.1, x.2.1, x.2.2), u x.1)
  have hg : Measurable g := ((hq.comp measurable_fst).prodMk (((mean_ae hP).measurable_mk.comp measurable_fst).prodMk
    (measurable_snd.fst.prodMk measurable_snd.snd))).prodMk (hP.2.1.measurable_mk.comp measurable_fst)
  have h6 : (slotLaw d P s n) (g ⁻¹' N) = 0 := by
    unfold slotLaw
    rw [Measure.compProd_apply (hg hN), lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left (hg hN))]
    filter_upwards [h5, hP.2.1.ae_eq_mk, (mean_ae hP).ae_eq_mk] with b hb e1 e2
    refine (measure_mono fun p hp => ?_).trans hb.le |>.antisymm zero_le
    show ((b.quantum s n, (slotCaller d b s n).node.mean, p.1, p.2), unitScalar d b s n) ∈ N
    rw [e1, e2]; exact hp
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  have hqm : ∀ {R : ComparisonBase → Prop}, (∀ᵐ b ∂M, R b) → ∀ᵐ x ∂slotLaw d P s n, R x.1 := fun hR =>
    (show Measure.QuasiMeasurePreserving Prod.fst (slotLaw d P s n) M from ⟨measurable_fst, by
      show ((_ : Measure ComparisonBase) ⊗ₘ _).map Prod.fst ≪ _
      rw [← Measure.fst, Measure.fst_compProd]⟩).ae hR
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h6, hqm hP.2.1.ae_eq_mk, hqm (mean_ae hP).ae_eq_mk] with x hx e1 e2 hh
  refine hx ?_
  show ((x.1.quantum s n, μ x.1, x.2.1, x.2.2), u x.1) ∈ N
  rw [show u x.1 = unitScalar d x.1 s n from e1.symm, show μ x.1 = _ from e2.symm]; exact hh

/-- Freshness given the own data passes to every sample with an absolutely continuous law. -/
theorem fresh_sub {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {ρ : Measure Ω'} [SFinite ρ] {R : Measure Ω} [SFinite R]
    {a : Ω' → PathData} {h : Ω' → Fld dWin} (ha : AEMeasurable a ρ) (hh : AEMeasurable h ρ)
    (H : ρ.map (fun x => (a x, h x)) ≪ ρ.map a ⊗ₘ fill) {φ : Ω → Ω'} (hφ : AEMeasurable φ R) (hac : R.map φ ≪ ρ) :
    R.map (fun ω => (a (φ ω), h (φ ω))) ≪ R.map (fun ω => a (φ ω)) ⊗ₘ fill := by
  have ha' : AEMeasurable (fun ω => a (φ ω)) R := (ha.mono_ac hac).comp_aemeasurable hφ
  have hh' : AEMeasurable (fun ω => h (φ ω)) R := (hh.mono_ac hac).comp_aemeasurable hφ
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  have hm := Kernel.measurable_kernel_prodMk_left (κ := fill) hN
  let A₀ : Set PathData := {x | fill x (Prod.mk x ⁻¹' N) = 0}
  have hA : MeasurableSet A₀ := hm (measurableSet_singleton 0)
  rw [Measure.compProd_apply hN, lintegral_eq_zero_iff hm] at h0
  have h1 : ∀ᵐ ω ∂ R, a (φ ω) ∈ A₀ := ae_of_ae_map ha' h0
  have h2 : (ρ.map a ⊗ₘ fill) (N ∩ Prod.fst ⁻¹' A₀) = 0 := by
    have hN' := hN.inter (measurable_fst hA)
    rw [Measure.compProd_apply hN', lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN')]
    refine ae_of_all _ fun x => ?_
    show fill x (Prod.mk x ⁻¹' (N ∩ Prod.fst ⁻¹' A₀)) = 0
    by_cases hx : x ∈ A₀
    · exact measure_mono_null (fun k hk => hk.1) hx
    · have : Prod.mk x ⁻¹' (N ∩ Prod.fst ⁻¹' A₀) = ∅ := eq_empty_of_forall_notMem fun k hk => hx hk.2
      rw [this]; exact measure_empty
  have h3 := ae_of_ae_map (ha.prodMk hh) (measure_eq_zero_iff_ae_notMem.1 (H h2))
  have h4 := ae_of_ae_map hφ (hac.ae_le h3)
  rw [Measure.map_apply_of_aemeasurable (ha'.prodMk hh') hN]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1, h4] with ω a1 a2 hh
  exact a2 ⟨hh, a1⟩

/-- **Ordinary paths of the experiment.** -/
theorem ordinary_of (hP : CallerBirthMarginal d P s n) {Ω : Type} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
    {φ : Ω → ComparisonBase × (ℂ × ℂ)} (hφ : AEMeasurable φ R) (hac : R.map φ ≪ slotLaw d P s n)
    (hE : ∀ᵐ ω ∂ R, ValidQuantumChart d (φ ω).1 s n ∧ Ends (φ ω).2) :
    OrdinaryPath R (fun ω => slotData d s n (φ ω)) (fun ω => unitScalar d (φ ω).1 s n) := by
  refine ⟨((data_ae hP).mono_ac hac).comp_aemeasurable hφ, ((field_ae hP).mono_ac hac).comp_aemeasurable hφ, ?_, ?_⟩
  · filter_upwards [hE] with ω hω
    obtain ⟨⟨⟨S, hS, hu⟩, hi, -⟩, e1, e2, e3⟩ := hω
    refine ⟨?_, hi, e1, e2, e3⟩
    have : ((φ ω).1.quantum s n).embed '' IGBlueprint.D = S := P223.embed_image hu
    show IsUniformization _ disc (((φ ω).1.quantum s n).embed '' IGBlueprint.D)
    rw [this]; exact hu
  · have := fresh_sub (data_ae hP) (field_ae hP) (ordinary_core hP) hφ hac
    rwa [← fresh_bind _ _ mean_meas] at this

end CriticalFK.P227
#print axioms CriticalFK.P227.ordinary_of

import CriticalFK.P1945Event
import CriticalFK.P1854Draw

/-! P1945, part 7: **the charts are those of critical disks with a free field** (`birth_law`): the clause `birth` of `P1854.ChartLaws`. The sample space is cut into
the countably many events "the first cell of n is A, the mean of n is z". -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open S44 (levelLaw)
open P1854 P650 P1940
open K13 (depth)

/-! ### General -/

/-- An independent variable does not fall into a null section. -/
theorem avoid {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω} {f : Ω → X} {g : Ω → Y} {π : Measure Y} [SFinite π]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (e : μ.map (fun w => (f w,g w)) = (μ.map f).prod π) {N : Set (X × Y)} (mN : MeasurableSet N) :
    ∀ᵐ w ∂μ, π {y | (f w,y) ∈ N} = 0 → (f w,g w) ∉ N := by
  have ms : Measurable fun x => π (Prod.mk x ⁻¹' N) := measurable_measure_prodMk_left mN
  let N' : Set (X × Y) := N ∩ Prod.fst ⁻¹' {x | π (Prod.mk x ⁻¹' N) = 0}
  have mN' : MeasurableSet N' := mN.inter (measurable_fst (ms (measurableSet_singleton 0)))
  have h0 : (μ.map fun w => (f w,g w)) N' = 0 := by
    rw [e, Measure.measure_prod_null mN']
    refine .of_forall fun x => ?_
    by_cases hx : π (Prod.mk x ⁻¹' N) = 0
    · exact measure_mono_null (fun y hy => hy.1) hx
    · exact measure_mono_null (fun y hy => absurd hy.2 hx) measure_empty
  exact (ae_of_ae_map (hf.prodMk hg) (measure_eq_zero_iff_ae_notMem.1 h0)).mono fun w hw h1 h2 => hw ⟨h2, h1⟩

theorem ac_of {Ω M E : Type} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace E] {ν : Measure Ω} {m : Ω → M} {d : Ω → E}
    (hm : AEMeasurable m ν) (hd : AEMeasurable d ν) {η : M → Measure E} (hκ : Measurable fun x => (η x).map fun y => (x,y))
    (key : ∀ N : Set (M × E), MeasurableSet N → ∀ᵐ w ∂ν, η (m w) {y | (m w,y) ∈ N} = 0 → (m w,d w) ∉ N) :
    ν.map (fun w => (m w,d w)) ≪ (ν.map m).bind fun x => (η x).map fun y => (x,y) := by
  refine Measure.AbsolutelyContinuous.mk fun N mN h0 => ?_
  have hκN : Measurable fun x => ((η x).map fun y => (x,y)) N := (Measure.measurable_coe mN).comp hκ
  rw [Measure.bind_apply mN hκ.aemeasurable, lintegral_eq_zero_iff hκN] at h0
  rw [Measure.map_apply_of_aemeasurable (hm.prodMk hd) mN]
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [key N mN, ae_of_ae_map hm h0] with w h1 h2
  refine h1 ?_
  change ((η (m w)).map fun y => (m w,y)) N = 0 at h2
  rwa [Measure.map_apply measurable_prodMk_left mN] at h2

theorem descend_set {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [IsFiniteMeasure μ]
    {g : X → Y} (hg : AEMeasurable g μ) {s : Set Y} (h : NullMeasurableSet (g ⁻¹' s) μ) : NullMeasurableSet s (μ.map g) := by
  have h1 : AEMeasurable (fun y => decide (y ∈ s)) (μ.map g) := by
    refine descend hg (ae_of_null fun b => ?_)
    cases b with
    | true => exact h.congr (.of_forall fun x => propext ⟨fun hx => (decide_eq_true hx).symm, fun hx => of_decide_eq_true (Eq.symm hx)⟩)
    | false => exact h.compl.congr (.of_forall fun x => propext ⟨fun hx => (decide_eq_false hx).symm, fun hx => of_decide_eq_false (Eq.symm hx)⟩)
  exact (h1.nullMeasurableSet_preimage (measurableSet_singleton true)).congr (.of_forall fun x => propext ⟨fun hx => of_decide_eq_true hx, fun hx => decide_eq_true hx⟩)

theorem restrict_down {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {g : X → Y} (hg : AEMeasurable g μ) {s : Set Y}
    (h : NullMeasurableSet s (μ.map g)) : (μ.map g).restrict s = (μ.restrict (g ⁻¹' s)).map g := by
  obtain ⟨t, -, mt, e⟩ := h.exists_measurable_superset_ae_eq
  have e' : (g ⁻¹' t : Set X) =ᵐ[μ] g ⁻¹' s := (ae_of_ae_map hg e).mono fun x hx => hx
  rw [← Measure.restrict_congr_set e, ← Measure.restrict_congr_set e', Measure.restrict_map_of_aemeasurable hg mt]

/-- **`BirthMarginal` on a sample space.** -/
theorem birth_of_sample {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → S11.ComparisonBase}
    (hg : AEMeasurable g μ) (n : ℕ) {T : Set Ω} (eT : T = {w | S11.Present depth (g w) 0 n ∧ (S11.slotCaller depth (g w) 0 n).kind ≠ 1})
    (hT : NullMeasurableSet T μ) (hm : AEMeasurable (fun w => S11.callerMetadata depth (g w) 0 n) (μ.restrict T))
    (hu : AEMeasurable (fun w => S11.unitScalar depth (g w) 0 n) (μ.restrict T))
    (k1 : ∀ N : Set (S11.CallerMetadata × S04.DiskState), MeasurableSet N → ∀ᵐ w ∂μ, w ∈ T →
      S04.criticalDisk (S11.callerMetadata depth (g w) 0 n).1 {y | (S11.callerMetadata depth (g w) 0 n,y) ∈ N} = 0 →
        (S11.callerMetadata depth (g w) 0 n,((g w).quantum 0 n).disk) ∉ N)
    (k2 : ∀ N : Set ((S11.CallerMetadata × S11.QuantumChart) × Fld dWin), MeasurableSet N → ∀ᵐ w ∂μ, w ∈ T →
      levelLaw (S11.callerMetadata depth (g w) 0 n).2 {y | ((S11.callerMetadata depth (g w) 0 n,(g w).quantum 0 n),y) ∈ N} = 0 →
        ((S11.callerMetadata depth (g w) 0 n,(g w).quantum 0 n),S11.unitScalar depth (g w) 0 n) ∉ N) : K13.BirthMarginal (μ.map g) n := by
  have := P227.base_standard
  have hq := P227.measurable_quantum 0 n
  have hg' : AEMeasurable g (μ.restrict T) := hg.restrict
  let s : Set S11.ComparisonBase := {b | S11.Present depth b 0 n ∧ (S11.slotCaller depth b 0 n).kind ≠ 1}
  have es : T = g ⁻¹' s := eT
  have eM : (μ.map g).restrict s = (μ.restrict T).map g := by
    rw [es]; exact restrict_down hg (descend_set hg (es ▸ hT))
  have a1 : AEMeasurable (fun b => S11.callerMetadata depth b 0 n) ((μ.restrict T).map g) := descend hg' hm
  have a2 : AEMeasurable (fun b => S11.unitScalar depth b 0 n) ((μ.restrict T).map g) := by
    have : Nonempty (Fld dWin) := ⟨0⟩
    exact descend hg' hu
  have hd : Measurable fun b : S11.ComparisonBase => (b.quantum 0 n).disk := P231.measurable_disk.comp hq
  have b1 := a1.prodMk hd.aemeasurable
  have b2 := a1.prodMk hq.aemeasurable
  have b3 := b2.prodMk a2
  have hG : Measurable fun x : S11.CallerMetadata × S11.QuantumChart => (levelLaw x.1.2).map fun z => (x,z) := by
    have : ∀ x : S11.CallerMetadata × S11.QuantumChart, IsProbabilityMeasure (levelLaw x.1.2) := fun x => P231.gff_prob _
    exact K13.pair_kernel (P231.measurable_gff.comp measurable_fst.snd)
  show AEMeasurable _ ((μ.map g).restrict s) ∧ AEMeasurable _ ((μ.map g).restrict s) ∧ ((μ.map g).restrict s).map _ ≪ (((μ.map g).restrict s).map _).bind _ ∧
    ((μ.map g).restrict s).map _ ≪ (((μ.map g).restrict s).map _).bind _
  rw [eM]
  refine ⟨a1, a2, ?_, ?_⟩
  · rw [AEMeasurable.map_map_of_aemeasurable b1 hg', AEMeasurable.map_map_of_aemeasurable a1 hg']
    exact ac_of hm (hd.comp_aemeasurable hg') P223.measurable_mixture
      fun N mN => (ae_restrict_iff'₀ hT).2 (k1 N mN)
  · rw [AEMeasurable.map_map_of_aemeasurable b3 hg', AEMeasurable.map_map_of_aemeasurable b2 hg']
    exact ac_of (hm.prodMk (hq.comp_aemeasurable hg')) hu hG fun N mN => (ae_restrict_iff'₀ hT).2 (k2 N mN)

/-! ### Scaled disks -/

/-- Perimeter of a disk. -/
def per (d : S04.DiskState) : ℝ := ((d.2.2 : Measure ℂ) univ).toReal
theorem per_meas : Measurable per := ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp measurable_snd.snd)).ennreal_toReal

theorem per_scale {r : ℝ} (hr : r ≠ 0) {d : S04.DiskState} (h : S04.CircleLength d.2.2 1) : per (S08.scaleDisk (r ^ 2) d) = |r| := by
  unfold per
  rw [P494.scaleDisk_eq (by positivity), Real.sqrt_sq_eq_abs]
  show (((|r|.toNNReal • d.2.2 : FiniteMeasure ℂ) : Measure ℂ) univ).toReal = |r|
  rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, h.2.1]
  change (((|r|.toNNReal : ℝ≥0∞)) * _).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (abs_nonneg r)]
  simp

theorem scaled_law {r : ℝ} (hr : r ≠ 0) : S04.criticalDisk |r| = (S05.K 2 1).map fun d => S08.scaleDisk (r ^ 2) d.1 := by
  have m : Measurable (S08.scaleDisk (r ^ 2)) := P494.measurable_scaleAt _
  unfold S04.criticalDisk
  rw [P494.disk_scale (abs_pos.2 hr), sq_abs]
  have e : S04.diskLaw 2 1 = (S05.K 2 1).map Prod.fst := (P158.K_fst one_pos).symm
  rw [e, Measure.map_map m measurable_fst]
  rfl

theorem unit_length : ∀ᵐ d ∂S05.K 2 1, S04.CircleLength d.1.2.2 1 := by
  have h := P149.critical_boundary_good one_pos
  rw [show S04.diskLaw 2 1 = (S05.K 2 1).map Prod.fst from (P158.K_fst one_pos).symm] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

end CriticalFK.P1945

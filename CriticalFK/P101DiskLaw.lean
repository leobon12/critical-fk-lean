import CriticalFK.P91Marking
import CriticalFK.P53BoundaryWeyl
import CriticalFK.S04Statements4
import CriticalFK.S05Statements5

/-! P101: the disk kernels `K` and `J` are measurable and have mass one (`S05.DiskKernelRegularity`, first clauses).
The critical boundary measure is a measurable selection of a vague limit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Classical

namespace CriticalFK.P101
open CriticalFK.S04

/-! ## The critical boundary measure -/

theorem boundaryBelow_fin {γ : ℝ} (hγ : γ < 2) {U : Window} (I : Set ℝ) (h : Fld U) {k : Set ℝ} (hk : IsCompact k)
    (hkI : k ⊆ I) : boundaryBelow γ I h k < ⊤ := by
  have h1 : (ENNReal.ofReal (gap γ))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hγ))
  refine ENNReal.mul_lt_top h1 ?_
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.2.1 k hk hkI
  · simp

theorem limit_iff {U : Window} {I : Set ℝ} (a : ℕ → ℕ) (h : Fld U) (μ : Measure ℝ) :
    BoundarySequenceLimit I (fun n => S01.nearParameter (a n)) h μ ↔
      Lib.N76_1VagueLocal.LocalVague I (fun n => boundaryBelow (S01.nearParameter (a n)) I h) μ :=
  ⟨fun H => ⟨H.1, fun k hkI hk => H.2.1 k hk hkI, fun _ hkI hk => Eventually.of_forall fun n =>
      boundaryBelow_fin (P47.nearParameter_mem (a n)).2 I h hk hkI, H.2.2⟩,
    fun H => ⟨H.1, fun k hk hkI => H.2.1 k hkI hk, H.2.2.2⟩⟩

theorem choice_congr {p q : Measure ℝ → Prop} (e : p = q) :
    (if H : ∃ μ, p μ then H.choose else 0) = if H : ∃ μ, q μ then H.choose else 0 := by subst e; rfl

theorem measurable_boundaryCritical {U : Window} {I : Set ℝ} (hI : FlatEdge U I) :
    Measurable (boundaryCritical U I) := by
  have hm := fun n => P53.measurable_boundaryBelow (S01.nearParameter (boundarySubsequence n)) hI
  have hint : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ I → ∀ n, Measurable fun h : Fld U =>
      ∫ z, f z ∂boundaryBelow (S01.nearParameter (boundarySubsequence n)) I h := fun f hf _ _ n =>
    (hf.measurable.stronglyMeasurable.integral_kernel
      (κ := (⟨_, hm n⟩ : Kernel (Fld U) ℝ))).measurable
  convert Lib.N76_1VagueReader.measurable_measure_choice hI.1 hm hint using 1
  funext h
  exact choice_congr (funext fun μ => propext (limit_iff _ h μ))

theorem measurable_smul {T X : Type*} [MeasurableSpace T] [MeasurableSpace X] {f : T → Measure X} (hf : Measurable f)
    (a : ℝ≥0∞) : Measurable fun t => a • f t :=
  Measure.measurable_of_measurable_coe _ fun A hA => by
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((Measure.measurable_coe hA).comp hf).const_mul a

/-- The state is a measurable function of the field, for every parameter. -/
theorem measurable_diskState (γ : ℝ) : Measurable (diskState γ) := by
  by_cases hγ : γ = 2
  · subst hγ
    refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
    · refine P91.measurable_finiteVersion.comp ((Measure.measurable_map _ P91.measurable_compactify).comp ?_)
      have e : S04.stripArea 2 = stripAreaCritical := by funext h; exact ite_eq_left rfl
      rw [e]; exact P47.measurable_criticalChaos _
    · refine P91.measurable_finiteVersion.comp ((Measure.measurable_map _ P91.measurable_compactify).comp
        (measurable_smul ?_ _))
      have e : stripLengthInitial 2 = stripBoundaryCritical := by funext h; exact ite_eq_left rfl
      rw [e]
      exact (Measure.measurable_map _ P90.measurable_stripBoundary).comp
        ((measurable_boundaryCritical S08L.flat_zero).comp (measurable_chg 2 S06P9.conf_log))
  · exact P91.measurable_diskState hγ

theorem measurable_stripLengthMass (γ : ℝ) : Measurable fun h : StripField => stripLengthInitial γ h univ := by
  by_cases hγ : γ = 2
  · subst hγ
    have e : stripLengthInitial 2 = stripBoundaryCritical := by funext h; exact ite_eq_left rfl
    rw [e]
    exact (Measure.measurable_coe MeasurableSet.univ).comp ((Measure.measurable_map _ P90.measurable_stripBoundary).comp
      ((measurable_boundaryCritical S08L.flat_zero).comp (measurable_chg 2 S06P9.conf_log)))
  · have e : stripLengthInitial γ = stripBoundaryBelow γ := by funext h; exact ite_eq_right hγ
    rw [e]; exact P90.measurable_total γ

/-! ## The disk law -/

theorem measurable_state (γ : ℝ) : Measurable fun p : ℝ × StripNoise => diskState γ (diskField γ p.1 p.2) := by
  refine (measurable_diskState γ).comp (S04C3.meas_shift ((P90.measurable_stripShape γ).comp measurable_snd) ?_)
  have h : Measurable (shapePerimeter γ) := (measurable_stripLengthMass γ).comp (P90.measurable_stripShape γ)
  exact (((measurable_fst.div_const _).div (h.comp measurable_snd).ennreal_toReal).log).const_mul _

theorem sub_iff {γ : ℝ} : S05.Subcritical γ ↔ S04.Subcritical γ := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨(Real.sqrt_lt' h0).2 h1, h2⟩
  · rintro ⟨h1, h2⟩
    have h0 : 0 < γ := (Real.sqrt_nonneg _).trans_lt h1
    exact ⟨h0, (Real.sqrt_lt' h0).1 h1, h2⟩

theorem shape_prob {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) : IsProbabilityMeasure (shapeLaw γ) := by
  rcases hγ with h | rfl
  · rw [P91.shapeLaw_eq h.2.ne]; exact P90.tilt_probability (P90.sub_mem h)
  · rw [shapeLaw, ite_eq_left rfl]; infer_instance

theorem disk_prob {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) (s : ℝ) : IsProbabilityMeasure (diskLaw γ s) := by
  have := shape_prob hγ
  exact (Measure.isProbabilityMeasure_map_iff ((measurable_state γ).comp measurable_prodMk_left).aemeasurable).2 this

theorem measurable_diskLaw {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) : Measurable (diskLaw γ) := by
  have := shape_prob hγ
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun ℓ => diskLaw γ ℓ s) = fun ℓ => shapeLaw γ
      (Prod.mk ℓ ⁻¹' ((fun p : ℝ × StripNoise => diskState γ (diskField γ p.1 p.2)) ⁻¹' s)) := by
    funext ℓ
    exact Measure.map_apply ((measurable_state γ).comp measurable_prodMk_left) hs
  rw [e]
  exact measurable_measure_prodMk_left (measurable_state γ hs)

/-- The boundary measure of almost every disk is a length measure of the circle, of total mass `s`.
At `γ = 2` this is a clause of `S04.L4_4_limit`; below it is a theorem of P91. -/
theorem disk_good (h : S04.L4_4_limit) {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ d ∂diskLaw γ s, CircleLength d.2.2 s := by
  rcases hγ with hγ | rfl
  · exact P91.diskLaw_good hγ hs
  · exact (h s hs).2.1.mono fun d hd => hd.1

/-! ## The two kernels -/

theorem measurable_K {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) : Measurable (sampledRootLaw γ) :=
  (Measure.measurable_bind' (P91.measurable_graph (P91.lenOf id measurable_id))).comp (measurable_diskLaw hγ)

theorem K_le {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) (s : ℝ) : sampledRootLaw γ s univ ≤ 1 := by
  have := disk_prob hγ s
  rw [P91.sampled_eq, P91.graph_apply _ MeasurableSet.univ]
  refine (lintegral_mono fun a => (measure_mono (subset_univ _)).trans (P91.lengthProbability_le _)).trans ?_
  simp

theorem measurable_J {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) : Measurable (S05.J γ) := by
  let κ : Kernel S05.Split RootedState := ⟨fun z => sampledRootLaw γ (S05.total z),
    (measurable_K hγ).comp (measurable_fst.add measurable_snd)⟩
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun z => K_le hγ _⟩⟩
  have hF : Measurable fun q : S05.Split × RootedState =>
      (q.2, boundaryLabel q.2.1.2.2 q.2.2 (q.1.1 / S05.total q.1)) :=
    measurable_snd.prodMk (P91.measurable_label.comp (measurable_snd.fst.snd.snd.prodMk (measurable_snd.snd.prodMk
      (measurable_fst.fst.div (measurable_fst.fst.add measurable_fst.snd)))))
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have e : (fun z => S05.J γ z B) = fun z => κ z (Prod.mk z ⁻¹' ((fun q : S05.Split × RootedState =>
      (q.2, boundaryLabel q.2.1.2.2 q.2.2 (q.1.1 / S05.total q.1))) ⁻¹' B)) := by
    funext z
    exact Measure.map_apply (P91.measurable_mark _) hB
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left (hF hB)

theorem K_prob (h : S04.L4_4_limit) {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (sampledRootLaw γ s) :=
  have := disk_prob hγ s
  P91.sampled_prob hs (disk_good h hγ hs)

theorem J_prob (h : S04.L4_4_limit) {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    IsProbabilityMeasure (prescribedTargetLaw γ s t) :=
  have := K_prob h hγ hs
  (Measure.isProbabilityMeasure_map_iff (P91.measurable_mark t).aemeasurable).2 this

/-- Almost surely the root and the auxiliary mark are two different points of the circle. -/
theorem aux_good (h : S04.L4_4_limit) {γ : ℝ} (hγ : S04.Subcritical γ ∨ γ = 2) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    ∀ᵐ p ∂auxiliaryMarkLaw γ s t, p.1.1.2 ∈ boundaryCircle ∧ p.2 ∈ boundaryCircle ∧ p.1.1.2 ≠ p.2 := by
  refine P91.ae_graph (P91.lenOf (fun p : RootedState × ℂ => p.1.1) measurable_fst.fst)
    (p := fun p => p.1.1.2 ∈ boundaryCircle ∧ p.2 ∈ boundaryCircle ∧ p.1.1.2 ≠ p.2) ?_ ?_
  · exact (P91.measurableSet_circle.preimage measurable_fst.fst.snd).inter
      ((P91.measurableSet_circle.preimage measurable_snd).inter
        (measurableSet_eq_fun measurable_fst.fst.snd measurable_snd).compl)
  · have hm := ((P91.measurableSet_circleLength s).preimage
      (measurable_fst.fst.snd.snd : Measurable fun p : RootedState × ℂ => p.1.1.2.2)).inter
      (P91.measurableSet_circle.preimage (measurable_fst.snd : Measurable fun p : RootedState × ℂ => p.1.2))
    have h1 : ∀ᵐ p ∂prescribedTargetLaw γ s t, CircleLength p.1.1.2.2 s ∧ p.1.2 ∈ boundaryCircle :=
      (ae_map_iff (P91.measurable_mark t).aemeasurable hm).2 (P91.sampled_good hs (disk_good h hγ hs))
    refine h1.mono fun p hp => ?_
    have h2 : ∀ᵐ z ∂lengthProbability (p.1.1.2.2 : Measure ℂ), z ≠ p.1.2 := by
      rw [ae_iff]
      have e : {a : ℂ | ¬a ≠ p.1.2} = {p.1.2} := by ext a; simp
      rw [e, lengthProbability, Measure.smul_apply, hp.1.2.2.1, smul_zero]
    filter_upwards [P91.lengthProbability_circle hp.1, h2] with z hz hz2
    exact ⟨hp.2, hz, hz2.symm⟩

end CriticalFK.P101

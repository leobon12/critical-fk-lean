import CriticalFK.P53Shift
import CriticalFK.P53LocalClass
import MoT.S03A4

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.S03A2

theorem normalizedChaos_restrict {U V : Window} (hVU : V ≤ U)
    {γ : ℝ} {h : Fld U} (H : MoT.Sk03.AreaGood γ h) :
    normalizedChaos γ (restrictField V h) = (normalizedChaos γ h).restrict (points V) := by
  simp only [normalizedChaos, (MoT.S03A4.area_restrict hVU H.lim).2, Measure.restrict_smul]

theorem chaosSequenceLimit_restrict {U V : Window} (hVU : V ≤ U)
    {h : Fld U} {μ : Measure ℂ} (H : ChaosSequenceLimit chaosSubsequence h μ)
    (ha : ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h) :
    ChaosSequenceLimit chaosSubsequence (restrictField V h) (μ.restrict (points V)) := by
  apply (chaosSequenceLimit_iff _ _ _).2
  apply (((chaosSequenceLimit_iff _ _ _).1 H).restrict V.isOpen hVU).congr
  intro K hK hKV
  exact Eventually.of_forall fun n => by
    rw [normalizedChaos_restrict hVU (ha n), Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.mpr (show K ⊆ points V from hKV)]

theorem measurableSet_sequenceLimit (U : Window) :
    MeasurableSet {h : Fld U | ∃ μ, ChaosSequenceLimit chaosSubsequence h μ} := by
  let m : ℕ → Fld U → Measure ℂ := fun n h => normalizedChaos (nearParameter (chaosSubsequence n)) h
  have hm : ∀ n, Measurable (m n) := fun n => measurable_normalizedChaos _ U
  have hfin : ∀ h, LocFin (points U) (fun n => m n h) := fun h K hK hKU =>
    Eventually.of_forall fun n => (normalizedChaos_localMeasure (nearParameter_mem _).2 h).2 K hK hKU
  have hI : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ points U →
      ∀ n, Measurable fun h => ∫ z, f z ∂m n h := fun f hf hc hs n =>
    measurable_integral_of_localMeasure (hm n)
      (fun h => normalizedChaos_localMeasure (nearParameter_mem _).2 h) ⟨f, hf⟩ ⟨hc, hs⟩
  have he : ∀ h μ, ChaosSequenceLimit chaosSubsequence h μ ↔
      Lib.N76_1VagueLocal.LocalVague (points U) (fun n => m n h) μ := fun h μ =>
    (chaosSequenceLimit_iff _ _ _).trans (MoT.S03A2M.vg_iff (hfin h) μ)
  have ht := Lib.N76_1VagueCertificate.measurableSet_exists_localVague U.isOpen hm hI
  change MeasurableSet {h | ∃ μ,
    Lib.N76_1VagueLocal.LocalVague (points U) (fun n => m n h) μ} at ht
  simpa only [he] using ht

theorem reference_sequenceLimit (hE : E2_1) (V : Window) (ρ : Test V) :
    ∀ᵐ h ∂pinnedReference V ρ, ∃ μ, ChaosSequenceLimit chaosSubsequence h μ := by
  have hm := (measurable_pin ρ).comp
    (Lib.N2_3R.measurable_restrictField (show V ≤ ⊤ from le_top))
  apply (ae_map_iff hm.aemeasurable (measurableSet_sequenceLimit V)).2
  have ha : ∀ᵐ h ∂wholePlaneLaw, ∀ n,
      MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h :=
    ae_all_iff.2 fun n => MoT.S03A9A.area_good (nearParameter_mem _) wholePlane_locGFF
  filter_upwards [hE.1.2, ha] with h hh ha
  obtain ⟨μ, hμ⟩ := hh
  exact ⟨_, chaosSequenceLimit_shift (chaosSequenceLimit_restrict le_top hμ ha) _⟩

theorem pinnedAC_sequenceLimit (hE : E2_1) {U V : Window} {P : Measure (Fld U)}
    {ρ : Test V} (H : PinnedAC P V ρ) :
    ∀ᵐ h ∂P, ∃ μ, ChaosSequenceLimit chaosSubsequence (restrictField V h) μ := by
  have h := ae_of_ae_map ((measurable_pin ρ).comp
    (Lib.N2_3R.measurable_restrictField H.1)).aemeasurable
      (H.2.2.ae_le (reference_sequenceLimit hE V ρ))
  filter_upwards [h] with k hk
  obtain ⟨μ, hμ⟩ := hk
  have hs := chaosSequenceLimit_shift hμ (restrictField V k ρ)
  simp only [Function.comp_apply] at hs
  rw [shift_pin] at hs
  exact ⟨_, hs⟩

theorem localAC_sequenceLimit (hE : E2_1) {U : Window} {P : Measure (Fld U)}
    [IsProbabilityMeasure P] (H : LocalAC U P) :
    ∀ᵐ h ∂P, ChaosSequenceLimit chaosSubsequence h (criticalChaos h) := by
  have ha : ∀ᵐ h ∂P, ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h :=
    ae_all_iff.2 fun n => localAC_areaGood H (nearParameter_mem _)
  obtain ⟨V, ρ, hcover, hpin⟩ := H
  have hVU : ∀ i, V i ≤ U := fun i x hx => by
    change x ∈ points U
    rw [hcover]
    exact mem_iUnion.2 ⟨i, hx⟩
  have hv : ∀ᵐ h ∂P, ∀ i, ∃ μ, ChaosSequenceLimit chaosSubsequence (restrictField (V i) h) μ := by
    apply ae_all_iff.2
    intro i
    by_cases hi : (points (V i)).Nonempty
    · exact pinnedAC_sequenceLimit hE (hpin i hi).1
    · apply ae_of_all
      intro h
      have he : points (V i) = ∅ := not_nonempty_iff_eq_empty.mp hi
      refine ⟨0, ⟨⟨by simp, by simp⟩, fun φ hφ => ?_⟩⟩
      have hf : (φ : ℂ → ℝ) = 0 := by
        funext z
        exact image_eq_zero_of_notMem_tsupport (by simpa [he] using fun hz => hφ.2 hz)
      simpa only [hf, Pi.zero_apply, integral_zero, integral_zero_measure] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  filter_upwards [ha, hv] with h ha hv
  choose μ hμ using hv
  have hlim : ∀ i, Vg (points (V i))
      (fun n => normalizedChaos (nearParameter (chaosSubsequence n)) h) (μ i) := by
    intro i
    apply ((chaosSequenceLimit_iff _ _ _).1 (hμ i)).congr
    intro K hK hKV
    exact Eventually.of_forall fun n => by
      rw [normalizedChaos_restrict (hVU i) (ha n),
        Measure.restrict_restrict hK.measurableSet, inter_eq_left.mpr hKV]
  have hl := (chaosSequenceLimit_iff _ _ _).2
    (Vg.glue (fun i => (V i).isOpen) hVU hcover.subset
      (fun K hK hKU => Eventually.of_forall fun n =>
        (normalizedChaos_localMeasure (nearParameter_mem _).2 h).2 K hK hKU) hlim)
  simpa only [criticalChaos_eq hl] using hl

theorem localAC_criticalChaos_restrict (hE : E2_1) {U : Window} {P : Measure (Fld U)}
    [IsProbabilityMeasure P] (H : LocalAC U P) {V : Window} (hVU : V ≤ U) :
    ∀ᵐ h ∂P, criticalChaos (restrictField V h) = (criticalChaos h).restrict (points V) := by
  have ha : ∀ᵐ h ∂P, ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h :=
    ae_all_iff.2 fun n => localAC_areaGood H (nearParameter_mem _)
  filter_upwards [localAC_sequenceLimit hE H, ha] with h hh ha
  exact criticalChaos_eq (chaosSequenceLimit_restrict hVU hh ha)

end CriticalFK.P53

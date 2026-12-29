import CriticalFK.S05Statements4
import InteractingSLE.Spec.Supplement.GW2aPieceChart

/-! P103: under U4.4-exploration almost every branch has a continuous full
trace in the closed half-plane. Continuity of the driver is not a clause
there; it follows from the existence of one Loewner solution. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P103
open CriticalFK.S05

/-- A driver with one solution up to time `T` is continuous there. -/
theorem driver_continuousOn {W : ℝ → ℝ} {z : ℂ} {T : ℝ} {u : ℝ → ℂ} (hT : 0 ≤ T)
    (h : QuantumZipper.IsForwardSol W z T u) : ContinuousOn W (Icc 0 T) := by
  have h1 : ContinuousOn (fun s => 2 / u s) (Icc 0 T) :=
    continuousOn_const.div h.1 fun s hs => (h.2 s hs).1
  have h2 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, 2 / u s) (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => 2 / u s) (a := 0) (b := T) (by
        rw [uIcc_of_le hT]; exact h1.integrableOn_Icc)
    rwa [uIcc_of_le hT] at this
  have h3 : ContinuousOn (fun t => (z - u t + ∫ s in (0 : ℝ)..t, 2 / u s).re) (Icc 0 T) :=
    Complex.continuous_re.comp_continuousOn ((continuousOn_const.sub h.1).add h2)
  refine h3.congr fun t ht => ?_
  have := congrArg Complex.re (h.2 t ht).2
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re] at this ⊢
  linarith

theorem driver_continuous {w : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}
    (h : InteractingSLE.IsGeneratingTrace w ⊤ η) : Continuous w := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨⟨z, hz, -⟩, -⟩ := h.2.2 (t + 1) ENNReal.coe_lt_top
  have hs : ENNReal.ofReal ((t + 1 : ℝ≥0) : ℝ) <
      QuantumZipper.swallowTime (fun s : ℝ => w s.toNNReal) z :=
    not_le.1 fun hle => hz.2 ⟨hz.1, hle⟩
  obtain ⟨_, ⟨T, ⟨hT, u, hu⟩, rfl⟩, hlt⟩ := lt_sSup_iff.1 hs
  have hlt' : ((t + 1 : ℝ≥0) : ℝ) < T := (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1
  have hc := driver_continuousOn hT hu
  have h1 : ContinuousOn (fun r : ℝ≥0 => w (r : ℝ).toNNReal) {r : ℝ≥0 | (r : ℝ) < T} :=
    hc.comp NNReal.continuous_coe.continuousOn fun r (hr : (r : ℝ) < T) => ⟨r.2, hr.le⟩
  have h2 : ContinuousAt (fun r : ℝ≥0 => w (r : ℝ).toNNReal) t := by
    refine h1.continuousAt ((isOpen_lt NNReal.continuous_coe continuous_const).mem_nhds ?_)
    have : (t : ℝ) + 1 < T := by simpa using hlt'
    show (t : ℝ) < T
    linarith
  simpa using h2

theorem driver_zero (κ : ℝ) {b : BranchSample} (hb : b.1 0 = 0) : branchDriver κ b 0 = 0 := by
  have h1 : pvIntegral b 0 = 0 := by
    unfold pvIntegral
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun ε => ?_)
    simp [pvApprox]
  simp [branchDriver, branchForce, h1, signedGap, hb]

/-- What the closure step needs of a branch. -/
def Tame (g : Geometry) : Prop := Continuous g.full ∧ ∀ t, 0 ≤ (g.full t).im

theorem measurableSet_tame : MeasurableSet {g : Geometry | Tame g} := by
  have hm : Measurable fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock,
      g.complete, g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver), decide (Continuous g.force)) :=
    comap_measurable _
  have hf : Measurable fun g : Geometry => g.full := measurable_fst.comp hm
  have hd : Measurable fun g : Geometry => decide (Continuous g.full) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))))).comp hm
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have he : {g : Geometry | Tame g} = {g | decide (Continuous g.full) = true} ∩
      ⋂ q ∈ Q, {g : Geometry | 0 ≤ (g.full q).im} := by
    ext g
    simp only [Tame, mem_ofPred_eq, mem_inter_iff, decide_eq_true_eq, mem_iInter]
    refine and_congr_right fun hc => ⟨fun h q _ => h q, fun h t => ?_⟩
    have hcl : IsClosed {t | 0 ≤ (g.full t).im} :=
      isClosed_le continuous_const (Complex.continuous_im.comp hc)
    have := hcl.closure_subset_iff.2 (show Q ⊆ {t | 0 ≤ (g.full t).im} from fun q hq => h q hq)
    exact this (hQd.closure_eq ▸ mem_univ t)
  rw [he]
  refine (hd (measurableSet_singleton true)).inter (MeasurableSet.biInter hQc fun q _ => ?_)
  exact measurableSet_le measurable_const
    (Complex.measurable_im.comp ((measurable_pi_apply q).comp hf))

theorem ae_tame (h : U4_4_exploration) {γ : ℝ} (hγ : Subcritical γ) :
    ∀ᵐ g ∂branchLaw (kappa γ), Tame g := by
  obtain ⟨hB, -, hm, ht, -⟩ := h.2.2 γ hγ
  rw [branchLaw, ae_map_iff hm measurableSet_tame]
  have hP := hB.1
  have hc : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩
  have : SFinite fairSigns := by unfold fairSigns; infer_instance
  have h0 : ∀ᵐ b ∂branchSampleLaw (kappa γ), b.1 0 = 0 :=
    Measure.quasiMeasurePreserving_fst.ae (hB.2.1.mono fun w hw => hw.1)
  filter_upwards [ht, h0] with b hb hb0
  refine ⟨hb.2.1, fun t => ?_⟩
  exact InteractingSLE.Theorem14.GW2aPiece.trace_mem_Hbar hb.2.2.2.1
    (driver_continuous hb.2.2.2.1) (driver_zero _ hb0) t

end CriticalFK.P103

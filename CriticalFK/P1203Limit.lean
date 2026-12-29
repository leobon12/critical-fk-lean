import CriticalFK.P1203Kernel
import CriticalFK.P1112SideLaw
import CriticalFK.P209Mean

/-! P1203: one window. Characters for the core of tests off the trace give them for all tests off the trace. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped Classical ENNReal
namespace CriticalFK.P1203
open S10 P202 P209

/-- The mean is locally constant off the trace, whatever the labels are. -/
theorem layerMean_cont (U : Window) (A : Layer) :
    ContinuousOn (layerMean U A) (points (offL U A)) := by
  intro z hz
  rw [points_offL] at hz
  have hz' : z ∈ P201.off U A := hz
  refine ContinuousAt.continuousWithinAt ?_
  have hn : (P201.cel (P201.off U A) (P201.ix (P201.off U A) z) : Set ℂ) ∈ 𝓝 z :=
    (P201.cel _ _).isOpen.mem_nhds (P201.mem_cel_ix hz')
  have he : layerMean U A =ᶠ[𝓝 z] fun _ => A.label (P201.ix (P201.off U A) z) := by
    filter_upwards [hn] with w hw
    have h := P201.mem_cel.1 hw
    rw [P201.layerMean_eq, ite_eq_left h.1, h.2.1]
  exact continuousAt_const.congr he.symm

theorem measurableSet_offL (U : Window) {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {A : Layer | K ⊆ points (offL U A)} :=
  (measurable_offL.comp (measurable_const.prodMk measurable_id)) (MoT.S05M2.meas_sub hK)

theorem measurable_vl {U : Window} (φ : Test U) : Measurable fun A : Layer => vl U A φ := by
  have h4 : Measurable fun O : Window => greenCov (points O) φ φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  exact cont_char.measurable.comp ((measurable_mean φ).prodMk
    (h4.comp (measurable_offL.comp (measurable_const.prodMk measurable_id))))

theorem measurable_defect {U : Window} (φ : Test U) : Measurable fun y : PlaneField × Layer =>
    cis (y.1 (testIncl U ⊤ φ)) - vl U y.2 φ :=
  (Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply _).comp measurable_fst)).sub
    ((measurable_vl φ).comp measurable_snd)

theorem norm_defect {U : Window} (hU : ZBAdmissible U) (φ : Test U) (y : PlaneField × Layer) :
    ‖cis (y.1 (testIncl U ⊤ φ)) - vl U y.2 φ‖ ≤ 2 := by
  have h1 := Lib.N27_1Fin.norm_cis_one (y.1 (testIncl U ⊤ φ))
  have h2 := vl_norm hU y.2 φ
  linarith [norm_sub_le (cis (y.1 (testIncl U ⊤ φ))) (vl U y.2 φ)]

/-- **All tests off the trace.** -/
theorem all_tests {U : Window} (hU : ZBAdmissible U) {κ : Measure (PlaneField × Layer)} [IsFiniteMeasure κ]
    (H : ∀ q, ∀ B : Set Layer, MeasurableSet B →
      (∀ A ∈ B, tsupport (P1112.core q : ℂ → ℝ) ⊆ points (offL U A)) →
      ∫ y in Prod.snd ⁻¹' B, (cis (y.1 (P1112.core q)) - vl U y.2 (P1112.core q)) ∂κ = 0)
    (φ : Test U) {B : Set Layer} (hB : MeasurableSet B)
    (hd : ∀ A ∈ B, Disjoint (tsupport (φ : ℂ → ℝ)) A.trace) :
    ∫ y in Prod.snd ⁻¹' B, (cis (y.1 (testIncl U ⊤ φ)) - vl U y.2 φ) ∂κ = 0 := by
  let ι := {F : Finset (ℕ × ℕ) // tsupport (φ : ℂ → ℝ) ⊆ points (fb F) ∧ kb F ⊆ points U}
  refine zero_of_cover (ι := ι) (a := Prod.snd) (D := fun F => {A | kb F.1 ⊆ points (offL U A)})
    measurable_snd (Integrable.of_bound (measurable_defect φ).aestronglyMeasurable 2
      (ae_of_all _ (norm_defect hU φ)))
    (fun F => measurableSet_offL U (isCompact_kb _)) ?_ hB ?_
  · rintro ⟨F, hF, hFU⟩ B' hB' hs
    have hle : fb F ≤ U := (fb_sub_kb F).trans hFU
    let φ' : Test (fb F) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hF⟩
    obtain ⟨j, hj⟩ := Lib.N27_1Fin.exists_seq_test φ'
    let ψ : ℕ → Test U := fun i => testIncl (fb F) U (distGen (fb F) (j i))
    have hφ : testIncl (fb F) U φ' = φ := TestFunction.ext fun z => by rw [coe_testIncl hle]; rfl
    have hψ : Tendsto ψ atTop (𝓝 φ) := by
      have h3 := ((testIncl (fb F) U).continuous.tendsto φ').comp hj
      rwa [hφ] at h3
    have hc : ∀ i, P1112.core (F, j i) = testIncl U ⊤ (ψ i) := fun i => TestFunction.ext fun z => by
      unfold P1112.core
      rw [coe_testIncl le_top, coe_testIncl le_top, coe_testIncl hle]
    have hcf : ∀ i, (P1112.core (F, j i) : ℂ → ℝ) = ψ i := fun i => by rw [hc, coe_testIncl le_top]
    have hψf : ∀ i, (ψ i : ℂ → ℝ) = distGen (fb F) (j i) := fun i => coe_testIncl hle _
    have hz : ∀ i, ∫ y in Prod.snd ⁻¹' B', (cis (y.1 (testIncl U ⊤ (ψ i))) - vl U y.2 (ψ i)) ∂κ = 0 := fun i => by
      rw [← H (F, j i) B' hB' fun A hA => ?_]
      · simp only [hcf]
        simp only [hc]
      · rw [hcf, hψf]
        exact (distGen (fb F) (j i)).tsupport_subset.trans ((fb_sub_kb F).trans (hs hA))
    have hlim : Tendsto (fun i => ∫ y in Prod.snd ⁻¹' B', (cis (y.1 (testIncl U ⊤ (ψ i))) - vl U y.2 (ψ i)) ∂κ)
        atTop (𝓝 (∫ y in Prod.snd ⁻¹' B', (cis (y.1 (testIncl U ⊤ φ)) - vl U y.2 φ) ∂κ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun i => (measurable_defect (ψ i)).aestronglyMeasurable) (integrable_const _)
        (fun i => ae_of_all _ (norm_defect hU (ψ i))) ?_
      refine (ae_restrict_iff' (measurable_snd hB')).2 (ae_of_all _ fun y hy => ?_)
      have hK : kb F ⊆ points (offL U y.2) := hs hy
      have hli : LocallyIntegrableOn (layerMean U y.2) (points (fb F)) :=
        ((layerMean_cont U y.2).mono ((fb_sub_kb F).trans hK)).locallyIntegrableOn
          (fb F).isOpen.measurableSet
      have h1 : Tendsto (fun i => ∫ z, layerMean U y.2 z * ψ i z) atTop (𝓝 (∫ z, layerMean U y.2 z * φ z)) := by
        have h3 : ∀ χ : Test (fb F), regular (fb F) (layerMean U y.2) χ = ∫ z, layerMean U y.2 z * χ z :=
          Lib.N25_2.regular_apply hli
        have h2 : Tendsto (fun i => regular (fb F) (layerMean U y.2) (distGen (fb F) (j i))) atTop
            (𝓝 (regular (fb F) (layerMean U y.2) φ')) :=
          ((regular (fb F) (layerMean U y.2)).continuous.tendsto φ').comp hj
        rw [h3 φ'] at h2
        exact h2.congr fun i => by rw [h3, hψf]
      refine Tendsto.sub ?_ ((cont_char.tendsto _).comp
        (h1.prodMk_nhds (Lib.N27_1Fin.tendsto_cov hU (offL_le U y.2) hψ)))
      exact (Lib.N27_1Fin.cis_cont.tendsto _).comp
        ((y.1.continuous.tendsto _).comp (((testIncl U ⊤).continuous.tendsto φ).comp hψ))
    exact tendsto_nhds_unique hlim (by simp only [hz]; exact tendsto_const_nhds)
  · intro A hA
    have hK : tsupport (φ : ℂ → ℝ) ⊆ points (offL U A) := by
      rw [points_offL]
      exact fun z hz => ⟨φ.tsupport_subset hz, fun h => (hd A hA).le_bot ⟨hz, h⟩⟩
    obtain ⟨F, h1, h2⟩ := exists_fb φ.hasCompactSupport.isCompact (offL U A).isOpen hK
    exact mem_iUnion.2 ⟨⟨F, h1, h2.trans (offL_le U A)⟩, h2⟩

end CriticalFK.P1203

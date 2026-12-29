import CriticalFK.P53InteriorSH
import CriticalFK.S32StatementsTransfer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53.Interior
open S01 MoT.S03A2

theorem dom_circleGood (hE : E2_1) (hSH : U2_1_SHZero)
    {z : ℂ} {r : ℝ} {P : Measure (Fld (ballW z r))} (HD : DomGFF (ballW z r) P) :
    ∀ᵐ h ∂P, Lib.N76_1Fin.CircleGood h := by
  have ha : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n => by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity⟩
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_mono (fun _ => by linarith) tendsto_natCast_atTop_atTop)
  obtain ⟨ns, hns, hn⟩ := dom_shGood hE hSH HD ha
  exact hn.mono fun h hh => hh.1

theorem local_tested (hE : E2_1) (hSH : U2_1_SHZero)
    {U : Window} {P : Measure (Fld U)} [IsProbabilityMeasure P] (H : LocGFF U P)
    {z : ℂ} {r : ℝ} (hVU : ballW z r ≤ U)
    (HD : DomGFF (ballW z r) (P.map (restrictField (ballW z r))))
    (φ : C(ℂ, ℝ)) (hφ : TestIn (ballW z r) φ) :
    TestedLimits P id φ ∧ PairIntegrable P φ := by
  let V := ballW z r
  have hm : Measurable (restrictField V : Fld U → Fld V) := Lib.N2_3R.measurable_restrictField hVU
  haveI : IsProbabilityMeasure (P.map (restrictField V)) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hφU : TestIn U φ := ⟨hφ.1, hφ.2.trans hVU⟩
  have hL := L2_2_of hE hSH
  have hC := P05.U2_1_Ceiling_proved
  have hD := P52.randomField_derivative hL hC (X := id) measurable_id
    (by simpa only [Measure.map_id] using H) φ hφU
  have ht := (P47.inMeasure_map_iff hm.aemeasurable
    (fun ε => measurable_shPair V φ ε)
    ((measurable_critPair φ hφ).const_mul (Real.sqrt (2 / Real.pi)))).mp
      (dom_sh hE hSH HD φ hφ)
  have hr : ∀ᵐ h ∂P, critPair φ (restrictField V h) = critPair φ h := by
    filter_upwards [P47.criticalGood_locGFF hE H] with h hh
    dsimp only [critPair]
    rw [P47.criticalChaos_restrict hVU hh, integral_restrict_tsupport hφ.2]
  have hp := pair_restrict hVU φ hφ
  refine ⟨⟨(P47.localWeak_locGFF hE H φ hφU).2.2, hD.1, ?_, hD.2⟩, ?_⟩
  · exact ht.congr' (hp.mono fun ε he => ae_of_all _ fun h => by
      dsimp only [shPair, Function.comp_def, id_eq]
      rw [(he h).1]) (hr.mono fun _ he => congrArg (Real.sqrt (2 / Real.pi) * ·) he)
  · filter_upwards [P42.eventually_fit hφ.1 hφ.2, self_mem_nhdsWithin] with ε he hp
    filter_upwards [ae_of_ae_map hm.aemeasurable (dom_circleGood hE hSH HD)] with h hh
    have hi := circleGood_pair_integrable hh φ hφ hp
      (fun w hw => (Metric.closedBall_subset_closedBall
        (by linarith [show 0 < ε from hp] : ε ≤ 2 * ε)).trans (he w hw))
    have ha : (fun w => φ w * ε ^ 2 * Real.exp (2 * quantumCircle (restrictField V h) w ε)) =
        (fun w => φ w * ε ^ 2 * Real.exp (2 * quantumCircle h w ε)) := by
      funext w
      by_cases hw : w ∈ tsupport φ
      · rw [qc_window hVU h hp (he w hw)]
      · simp [image_eq_zero_of_notMem_tsupport hw]
    have hd : (fun w => φ w * (2 * Real.log (1 / ε) - quantumCircle (restrictField V h) w ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle (restrictField V h) w ε)) =
        (fun w => φ w * (2 * Real.log (1 / ε) - quantumCircle h w ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle h w ε)) := by
      funext w
      by_cases hw : w ∈ tsupport φ
      · rw [qc_window hVU h hp (he w hw)]
      · simp [image_eq_zero_of_notMem_tsupport hw]
    rwa [ha, hd] at hi

theorem locGFF_tested (hE : E2_1) (hSH : U2_1_SHZero)
    {U : Window} {P : Measure (Fld U)} [IsProbabilityMeasure P] (H : LocGFF U P)
    (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) : TestedLimits P id φ ∧ PairIntegrable P φ := by
  obtain ⟨z, r, hsub, hcover, hd⟩ := H
  let V : ℕ → Window := fun n => ballW (z n) (r n)
  have hVU : ∀ n, V n ≤ U := fun n => Metric.ball_subset_closedBall.trans (hsub n)
  obtain ⟨t, ht⟩ := hφ.1.elim_finite_subcover (fun n => points (V n))
    (fun n => (V n).isOpen) (hφ.2.trans hcover)
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have ht' : tsupport φ ⊆ ⋃ i : Fin (Fintype.card t), points (V (e i)) := by
    intro w hw
    obtain ⟨i, hi, hw⟩ := mem_iUnion₂.mp (ht hw)
    refine mem_iUnion.mpr ⟨e.symm ⟨i, hi⟩, ?_⟩
    rw [e.apply_symm_apply]
    exact hw
  obtain ⟨χ, hχs, hχ1, -, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i : Fin (Fintype.card t) => (V (e i)).isOpen) hφ.1 ht'
  let ψ : Fin (Fintype.card t) → C(ℂ, ℝ) := fun i => χ i * φ
  have hs (i : Fin (Fintype.card t)) : TestIn (V (e i)) (ψ i) :=
    ⟨hφ.1.mul_left, tsupport_mul_subset_left.trans (hχs i)⟩
  apply sum_tested φ ψ (fun i => ⟨(hs i).1, (hs i).2.trans (hVU (e i))⟩) _
    (fun i => local_tested hE hSH ⟨z, r, hsub, hcover, hd⟩ (hVU (e i)) (hd (e i)) _ (hs i))
  intro w
  by_cases hw : w ∈ tsupport φ
  · have hc := hχ1 hw
    simp only [Finset.sum_apply, Pi.one_apply] at hc
    change φ w = ∑ i, χ i w * φ w
    rw [← Finset.sum_mul, hc, one_mul]
  · simp [ψ, image_eq_zero_of_notMem_tsupport hw]

end Interior

theorem R2_InteriorTransfer_of (hE : S01.E2_1) (hSH : S01.U2_1_SHZero) :
    S32.R2_InteriorTransfer := by
  intro U P hP H
  letI := hP
  refine ⟨measurable_criticalChaos U,
    (P47.criticalGood_locGFF hE H).mono (fun h hh => hh.2.1),
    P47.localWeak_locGFF hE H, ?_, ?_⟩
  · intro φ hφ
    exact ⟨fun ε _ => (measurable_derivativePair U ε φ).aemeasurable,
      (Interior.locGFF_tested hE hSH H φ hφ).2.mono fun ε he => he.mono fun h hh => hh.2,
      (Interior.locGFF_tested hE hSH H φ hφ).1.derivative⟩
  · intro φ hφ
    exact ⟨(Interior.locGFF_tested hE hSH H φ hφ).1.sh,
      (Interior.locGFF_tested hE hSH H φ hφ).1.zero⟩

end CriticalFK.P53

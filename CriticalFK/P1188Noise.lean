import CriticalFK.P1188Read
import CriticalFK.P1073Kernels

/-! P1188: the residual of a full record has the reading zero in the charts of
a recorded cell which CONTAINS the observed domain. The random domains are
treated by disintegration, as in P1130Residual. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1188
open S10 P205 P38 P801 LQGMetric MoT.S05M2 IGBlueprint.Lib IGBlueprint.Lib.N79_1Cmn

theorem ae_noise_reads {U E O : Window} (hU : ZBAdmissible U) (hEU : E ≤ U)
    (hE : S43.BoundedDisk E) (hOE : O ≤ E) {Q : Measure (Fld U)} [IsProbabilityMeasure Q]
    {g : Fld U} (hc : N37_4Fin.Gau O Q id g) : ∀ᵐ T ∂Q, Reads E 0 (T - g) := by
  refine ae_all_iff.2 fun m => ?_
  by_cases hz : Disky E (rationalPoint m)
  swap
  · exact Eventually.of_forall fun _ h => (hz h).elim
  refine (ae_ball_iff tests_countable |>.2 fun ψ hψ => ?_).mono fun k hk _ => hk
  have ha := tests_angular ψ hψ
  have hch := rinv_chart hE hz.1
  obtain ⟨M, hM⟩ := ha.2.1.exists_bound_of_continuousOn ha.1.continuous.continuousOn
  have hb : ∀ t, |ψ t| ≤ max M 0 := by
    intro t
    by_cases ht : t ∈ tsupport ψ
    · exact (hM t ht).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _
  let S : ℕ → Test U := fun n => asTest U (pull E (rinv E (rationalPoint m)) (sleeveDensity n ψ))
  have key : ∀ᵐ T ∂Q, Tendsto (fun n => N37_4Fin.dev id g (S n) T) atTop (𝓝 0) := by
    apply N25_5BankDyadic.ae_tendsto_zero_of_geometric_sq
      (fun n => (N37_4Fin.measurable_dev measurable_id (S n)).aemeasurable)
      (C := ENNReal.ofReal (256 * (max M 0) ^ 2 * Real.pi ^ 2 /
        (∫ t, sleeveBump t) ^ 2)) ENNReal.ofReal_ne_top
    filter_upwards [P206.sleeve_cov_le hch (le_max_right _ _) hb] with n hn
    obtain ⟨-, hT, -⟩ := chartField_sleeve hEU hE hz.1 ha n (0 : Fld U)
    obtain ⟨-, hχ, -⟩ := chartField_sleeve le_rfl hE hz.1 ha n (0 : Fld E)
    have hcov := N30_5FinMkCov.green_mono hch.adm hOE (S n)
    rw [P206.gaussian_zero_sq_lintegral
      (N37_4Fin.measurable_dev measurable_id (S n)).aemeasurable hcov.1
      (N37_4Fin.dev_law hU (hOE.trans hEU) measurable_id hc (S n))]
    have hbound : greenCov (points O) (S n) (S n) ≤
        (256 * (max M 0) ^ 2 * Real.pi ^ 2 / (∫ t, sleeveBump t) ^ 2) * (1 / 2) ^ n := by
      apply hcov.2.trans
      have h := hn _ hχ
      change greenCov (points E) (S n) (S n) ≤ _
      change greenCov (points E) _ _ ≤ _ at h
      rw [hχ] at h
      simp only [S]
      rw [hT]
      exact h
    apply (ENNReal.ofReal_le_ofReal hbound).trans_eq
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    congr 2
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  filter_upwards [key] with T hT
  rw [zero_mul]
  refine hT.congr fun n => ?_
  rw [(chartField_sleeve hEU hE hz.1 ha n (T - g)).1]
  rfl

theorem ae_residual_reads {Ω : Type} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} (hU : S43.BoundedDisk U) {G : Set Ω} {h g : Ω → Fld U}
    {O E : Ω → Window} (hr : FullRecordOn 𝒢 P U G h g O) (hE : Measurable[𝒢] E)
    (hEU : ∀ᵐ ω ∂P, ω ∈ G → O ω ≤ E ω ∧ E ω ≤ U) :
    ∀ᵐ ω ∂P, ω ∈ G → S43.BoundedDisk (E ω) → Reads (E ω) 0 (h ω - g ω) := by
  have hu : ZBAdmissible U := P201.adm hU.2
  have hG : MeasurableSet G := hr.le _ hr.success
  let r : Ω → (Window × Window) × Fld U := fun ω => ((O ω, E ω), g ω)
  have hrG : @Measurable Ω ((Window × Window) × Fld U) 𝒢 _ r := (hr.om.prodMk hE).prodMk hr.gm
  have hrm : Measurable r := hrG.mono hr.le le_rfl
  have hA0 : ∀ᵐ ω ∂P.restrict G, O ω ≤ E ω ∧ E ω ≤ U := (ae_restrict_iff' hG).2 hEU
  have hA : ∀ᵐ x ∂(P.restrict G).map r, x.1.1 ≤ U :=
    (ae_map_iff hrm.aemeasurable (measurable_fst.fst (N25_1.measurableSet_le_window U))).2
      (hA0.mono fun ω h => h.1.trans h.2)
  obtain ⟨K, hK, hj, hc⟩ := P1073.kernel_chars (P := P.restrict G) hu hr.hm hrm
    measurable_snd (measurable_fst.fst) hA (by
      intro B hB φ
      simp only [Measure.restrict_restrict (hrm hB)]
      exact hr.cond (r ⁻¹' B ∩ G) ((hrG hB).inter hr.success) inter_subset_right φ)
  let := hK
  let S : Set (((Window × Window) × Fld U) × Fld U) := {p | p.1.1.2 ≤ U ∧
    Reads p.1.1.2 0 (p.2 - p.1.2)}
  have hS : MeasurableSet S :=
    (measurable_fst.fst.snd.prodMk (measurable_const.prodMk
      (N27_3K1.measurable_sub_fld2 measurable_snd measurable_fst.snd)) :
      Measurable fun p : ((Window × Window) × Fld U) × Fld U => (p.1.1.2, (0 : ℝ), p.2 - p.1.2))
      (measurableSet_reads U)
  let M : Set ((Window × Window) × Fld U) := {x | ∀ᵐ T ∂K x, (x, T) ∈ S}
  have hM : MeasurableSet M := by
    simp only [M, ae_iff]
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hS.compl) measurable_const
  have hD' : ∀ᵐ ω ∂P.restrict G, S43.BoundedDisk (E ω) → r ω ∈ M := by
    filter_upwards [hA0, ae_of_ae_map hrm.aemeasurable hc] with ω hω hcω hd
    exact (ae_noise_reads hu hω.2 hd hω.1 hcω).mono fun T hT => ⟨hω.2, hT⟩
  have hE1 : ∀ᵐ p ∂(P.restrict G).map r ⊗ₘ K, p ∈ (Prod.fst ⁻¹' Mᶜ) ∪ S := by
    apply Measure.ae_compProd_of_ae_ae ((measurable_fst hM.compl).union hS)
    refine ae_of_all _ fun x => ?_
    by_cases hx : x ∈ M
    · exact Filter.Eventually.mono hx fun T hT => Or.inr hT
    · exact ae_of_all _ fun T => Or.inl hx
  rw [← hj] at hE1
  have hE' := (ae_restrict_iff' hG).1 (ae_of_ae_map (hrm.prodMk hr.hm).aemeasurable hE1)
  filter_upwards [hE', (ae_restrict_iff' hG).1 hD'] with ω h1 h2 hω hd
  exact ((h1 hω).resolve_left fun hn => hn (h2 hω hd)).2

end CriticalFK.P1188

import CriticalFK.P1246Moment

/-! P1318: exponential moments of one test on a recorded event, and the tail of the mean of a finer
record on an event of a coarser one where the coarser mean and variance are small. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1318
open S10 P801 P1018 P1065 P1074 P1246
open InteractingSLE InteractingSLE.LocalSets

/-- `P1246.moment` on a recorded event. -/
theorem moment_on {Ω : Type} {ℛ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {G E : Set Ω} {K g : Ω → PlaneField} {O : Ω → Window}
    (H : FullRecordOn ℛ Q ⊤ G K g O) (hE : MeasurableSet[ℛ] E) (hEG : E ⊆ G) (φ : PlaneTest)
    {W : Ω → S10.Wall} {s : Side} (hW : ∀ᵐ ω ∂Q, ω ∈ E → (W ω).Valid ∧
      O ω ≤ sideWindow (W ω) s ∧ tsupport φ ⊆ points (sideWindow (W ω) s)) (l : ℝ) :
    ∫⁻ ω in E, ex (l * K ω φ) ∂Q =
      ∫⁻ ω in E, ex (l * g ω φ + l ^ 2 * greenCov (points (O ω)) φ φ / 2) ∂Q := by
  have e := LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have hX : Measurable fun ω => K ω φ := e.comp H.hm
  have hm : Measurable[ℛ] fun ω => g ω φ := e.comp H.gm
  have hv : Measurable[ℛ] fun ω => greenCov (points (O ω)) φ φ := P1209.measurable_green H.om φ
  have h0 : ∀ᵐ ω ∂Q, ω ∈ E → 0 ≤ greenCov (points (O ω)) φ φ := by
    filter_upwards [hW] with ω h hω
    exact P1209.green_nonneg (h hω).1 s (h hω).2.1 φ (h hω).2.2
  have hS : ScalarLawOn ℛ Q E (fun ω => K ω φ) (fun ω => g ω φ)
      (fun ω => greenCov (points (O ω)) φ φ) :=
    P1209.scalar_of_record H hEG φ (W := W) (s := s)
      (hW.mono fun ω h hω => ⟨(h hω).1, (h hω).2.1, (h hω).2.2, rfl, rfl⟩)
  have C := P1187.condGauss_of_scalar H.le hE hX hm hv h0 hS
  have hYm : Measurable fun ω => E.indicator (fun ω => K ω φ) ω - E.indicator (fun ω => g ω φ) ω :=
    (hX.indicator (H.le _ hE)).sub (C.meanM.mono H.le le_rfl)
  have hw : Measurable[ℛ] (E.indicator fun ω => ex (l * g ω φ)) :=
    (measurable_ex.comp (hm.const_mul l)).indicator hE
  have h := lintegral_mul_exp_of_condCharFun C.le hYm (C.varM.mono H.le le_rfl)
    (Eventually.of_forall C.var0) C.char hw l
  rw [← lintegral_indicator (H.le _ hE), ← lintegral_indicator (H.le _ hE)]
  refine (lintegral_congr_ae ?_).trans (h.trans (lintegral_congr_ae ?_))
  · refine Eventually.of_forall fun ω => ?_
    by_cases hω : ω ∈ E
    · show _ = _ * ex _
      simp only [indicator_of_mem hω]
      rw [← ex_add]
      congr 1; ring
    · simp only [indicator_of_notMem hω, zero_mul]
  · filter_upwards [h0] with ω h0
    by_cases hω : ω ∈ E
    · show _ * ex _ = _
      simp only [indicator_of_mem hω, max_eq_left (h0 hω)]
      rw [← ex_add]
    · simp only [indicator_of_notMem hω, zero_mul]

/-- **The tail of the finer mean.** -/
theorem tail {Ω : Type} {𝒞 𝒰 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {G E : Set Ω} {K m g : Ω → PlaneField} {C O : Ω → Window}
    (hle : 𝒞 ≤ 𝒰) (HC : FullRecordOn 𝒞 Q ⊤ univ K m C) (HU : FullRecordOn 𝒰 Q ⊤ G K g O)
    (hE : MeasurableSet[𝒞] E) (φ : PlaneTest) {W : Ω → S10.Wall} {s : Side} {L : ℝ} (hL : 1 ≤ L)
    (hW : ∀ᵐ ω ∂Q, ω ∈ E → (W ω).Valid ∧ C ω ≤ sideWindow (W ω) s ∧ O ω ≤ sideWindow (W ω) s ∧
      tsupport φ ⊆ points (sideWindow (W ω) s))
    (hs : ∀ ω ∈ E, |m ω φ| ≤ 1 / L ^ 2 ∧ greenCov (points (C ω)) φ φ ≤ 1 / L ^ 2) (t : ℝ) :
    Q (E ∩ G ∩ {ω | t ≤ |g ω φ|}) ≤ 2 * ex (2 - L * t) * Q E := by
  have hL0 : 0 < L := by linarith
  have hEG : MeasurableSet[𝒰] (E ∩ G) := (hle _ hE).inter HU.success
  have hgm : Measurable fun ω => g ω φ :=
    (LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ).comp (HU.gm.mono HU.le le_rfl)
  have key : ∀ l : ℝ, |l| = L → ∫⁻ ω in E ∩ G, ex (l * g ω φ) ∂Q ≤ ex 2 * Q E := by
    intro l hl
    have hl2 : l ^ 2 = L ^ 2 := by rw [← sq_abs, hl]
    calc ∫⁻ ω in E ∩ G, ex (l * g ω φ) ∂Q
        ≤ ∫⁻ ω in E ∩ G, ex (l * g ω φ + l ^ 2 * greenCov (points (O ω)) φ φ / 2) ∂Q := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem (HU.le _ hEG), ae_restrict_of_ae hW] with ω h1 h2
          obtain ⟨a, -, b, c⟩ := h2 h1.1
          have := P1209.green_nonneg a s b φ c
          exact ex_mono (by nlinarith [mul_nonneg (sq_nonneg l) this])
      _ = ∫⁻ ω in E ∩ G, ex (l * K ω φ) ∂Q :=
          (moment_on HU hEG inter_subset_right φ (W := W) (s := s)
            (hW.mono fun ω h hω => ⟨(h hω.1).1, (h hω.1).2.2⟩) l).symm
      _ ≤ ∫⁻ ω in E, ex (l * K ω φ) ∂Q := lintegral_mono_set inter_subset_left
      _ = ∫⁻ ω in E, ex (l * m ω φ + l ^ 2 * greenCov (points (C ω)) φ φ / 2) ∂Q :=
          moment_on HC hE (subset_univ _) φ (W := W) (s := s)
            (hW.mono fun ω h hω => ⟨(h hω).1, (h hω).2.1, (h hω).2.2.2⟩) l
      _ ≤ ∫⁻ _ in E, ex 2 ∂Q := by
          refine setLIntegral_mono' (HC.le _ hE) fun ω hω => ex_mono ?_
          obtain ⟨a, b⟩ := hs ω hω
          have h1 : l * m ω φ ≤ 1 := by
            calc _ ≤ |l * m ω φ| := le_abs_self _
              _ = L * |m ω φ| := by rw [abs_mul, hl]
              _ ≤ L * (1 / L ^ 2) := mul_le_mul_of_nonneg_left a hL0.le
              _ = 1 / L := by field_simp
              _ ≤ 1 := (div_le_one hL0).2 hL
          have h2 : l ^ 2 * greenCov (points (C ω)) φ φ ≤ 1 := by
            rw [hl2]
            calc _ ≤ L ^ 2 * (1 / L ^ 2) := mul_le_mul_of_nonneg_left b (sq_nonneg _)
              _ = 1 := by field_simp
          linarith
      _ = ex 2 * Q E := setLIntegral_const _ _
  have one : ∀ l : ℝ, |l| = L → Q (E ∩ G ∩ {ω | L * t ≤ l * g ω φ}) ≤ ex (2 - L * t) * Q E := by
    intro l hl
    have mS : MeasurableSet {ω | L * t ≤ l * g ω φ} :=
      measurableSet_le measurable_const (hgm.const_mul l)
    have h1 : ex (L * t) * Q (E ∩ G ∩ {ω | L * t ≤ l * g ω φ}) ≤ ex 2 * Q E := by
      refine le_trans ?_ (key l hl)
      rw [← setLIntegral_const]
      refine le_trans ?_ (lintegral_mono_set (inter_subset_left (t := {ω | L * t ≤ l * g ω φ})))
      exact setLIntegral_mono' ((HU.le _ hEG).inter mS) fun ω hω => ex_mono hω.2
    calc Q (E ∩ G ∩ {ω | L * t ≤ l * g ω φ})
        = ex (-(L * t)) * (ex (L * t) * Q (E ∩ G ∩ {ω | L * t ≤ l * g ω φ})) := by
          rw [← mul_assoc, ← ex_add, neg_add_cancel]
          simp [ex]
      _ ≤ ex (-(L * t)) * (ex 2 * Q E) := mul_le_mul_right h1 _
      _ = ex (2 - L * t) * Q E := by rw [← mul_assoc, ← ex_add]; congr 2; ring
  have hsub : E ∩ G ∩ {ω | t ≤ |g ω φ|} ⊆
      (E ∩ G ∩ {ω | L * t ≤ L * g ω φ}) ∪ (E ∩ G ∩ {ω | L * t ≤ -L * g ω φ}) := by
    rintro ω ⟨h1, h2⟩
    have h2 : t ≤ |g ω φ| := h2
    rcases le_total 0 (g ω φ) with h | h
    · rw [abs_of_nonneg h] at h2
      exact Or.inl ⟨h1, mul_le_mul_of_nonneg_left h2 hL0.le⟩
    · rw [abs_of_nonpos h] at h2
      refine Or.inr ⟨h1, ?_⟩
      show L * t ≤ -L * g ω φ
      nlinarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ex (2 - L * t) * Q E + ex (2 - L * t) * Q E :=
        add_le_add (one L (abs_of_pos hL0)) (one (-L) (by rw [abs_neg, abs_of_pos hL0]))
    _ = _ := by rw [two_mul, add_mul]

end CriticalFK.P1318

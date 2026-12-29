import CriticalFK.P1246Laplace
import CriticalFK.P1209Law
import CriticalFK.P1187Gauss

/-! P1246: exponential moments of one test of a field from a full record of the field, and the
constancy of recorded data on a trivial record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1246
open S10 P801 P1018 P1065 P1074
open InteractingSLE InteractingSLE.LocalSets

/-- **Exponential moments given a record.** -/
theorem moment {Ω : Type} {ℛ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {G : Set Ω} {K g : Ω → PlaneField} {O : Ω → Window}
    (H : FullRecordOn ℛ Q ⊤ G K g O) (hG : ∀ᵐ ω ∂Q, ω ∈ G) (φ : PlaneTest) {W : Ω → S10.Wall}
    {s : Side} (hW : ∀ᵐ ω ∂Q, (W ω).Valid ∧ O ω ≤ sideWindow (W ω) s ∧
      tsupport φ ⊆ points (sideWindow (W ω) s)) (l : ℝ) :
    ∫⁻ ω, ex (l * K ω φ) ∂Q =
      ∫⁻ ω, ex (l * g ω φ + l ^ 2 * greenCov (points (O ω)) φ φ / 2) ∂Q := by
  have e := LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have hX : Measurable fun ω => K ω φ := e.comp H.hm
  have hm : Measurable[ℛ] fun ω => g ω φ := e.comp H.gm
  have hv : Measurable[ℛ] fun ω => greenCov (points (O ω)) φ φ := P1209.measurable_green H.om φ
  have h0 : ∀ᵐ ω ∂Q, 0 ≤ greenCov (points (O ω)) φ φ := by
    filter_upwards [hW] with ω h
    exact P1209.green_nonneg h.1 s h.2.1 φ h.2.2
  have hS : ScalarLawOn ℛ Q G (fun ω => K ω φ) (fun ω => g ω φ)
      (fun ω => greenCov (points (O ω)) φ φ) :=
    P1209.scalar_of_record H subset_rfl φ (W := W) (s := s)
      (hW.mono fun ω h _ => ⟨h.1, h.2.1, h.2.2, rfl, rfl⟩)
  have C := P1187.condGauss_of_scalar H.le H.success hX hm hv (h0.mono fun _ h _ => h) hS
  have hYm : Measurable fun ω => G.indicator (fun ω => K ω φ) ω - G.indicator (fun ω => g ω φ) ω :=
    (hX.indicator (H.le _ H.success)).sub (C.meanM.mono H.le le_rfl)
  have hw : Measurable[ℛ] fun ω => ex (l * G.indicator (fun ω => g ω φ) ω) :=
    measurable_ex.comp (C.meanM.const_mul l)
  have h := lintegral_mul_exp_of_condCharFun C.le hYm (C.varM.mono H.le le_rfl)
    (Eventually.of_forall C.var0) C.char hw l
  refine (lintegral_congr_ae ?_).trans (h.trans (lintegral_congr_ae ?_))
  · filter_upwards [hG] with ω hω
    show _ = _ * ex _
    rw [← ex_add]
    simp only [indicator_of_mem hω]
    congr 1; ring
  · filter_upwards [hG, h0] with ω hω h0
    show _ * ex _ = _
    rw [← ex_add]
    simp only [indicator_of_mem hω, max_eq_left h0]

/-- On a trivial record a recorded real number is almost surely constant. -/
theorem const_real {Ω : Type} {ℛ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hle : ℛ ≤ mΩ)
    (hf : ∀ E : Set Ω, MeasurableSet[ℛ] E → Q E = 0 ∨ Q E = 1) {X : Ω → ℝ} (hX : Measurable[ℛ] X) :
    ∃ c, ∀ᵐ ω ∂Q, X ω = c := by
  obtain ⟨c, hc⟩ := exists_eventuallyEq_const_of_forall_separating (l := ae Q) (f := X)
    MeasurableSet fun U hU => by
      rcases hf _ (hX hU) with h | h
      · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
      · exact Or.inl ((prob_compl_eq_zero_iff (hle _ (hX hU))).2 h)
  exact ⟨c, hc⟩

/-- Windows are separated by countably many closed balls. -/
theorem window_eq {A B : Window} (h : ∀ q : ℕ × ℕ,
    Lib.N46_2Fin.cb q ⊆ points A ↔ Lib.N46_2Fin.cb q ⊆ points B) : A = B := by
  refine SetLike.coe_injective (Set.ext fun w => ?_)
  show w ∈ points A ↔ w ∈ points B
  rw [Lib.N46_2Fin.mem_iff_cb, Lib.N46_2Fin.mem_iff_cb]
  exact exists_congr fun q => and_congr_right fun _ => h q

/-- On a trivial record a recorded window is almost surely constant. -/
theorem const_window {Ω : Type} {ℛ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] (hle : ℛ ≤ mΩ)
    (hf : ∀ E : Set Ω, MeasurableSet[ℛ] E → Q E = 0 ∨ Q E = 1) {O : Ω → Window}
    (hO : Measurable[ℛ] O) : ∃ A, ∀ᵐ ω ∂Q, O ω = A := by
  have h : ∀ q : ℕ × ℕ, ∃ p : Prop, ∀ᵐ ω ∂Q, (Lib.N46_2Fin.cb q ⊆ points (O ω) ↔ p) := by
    intro q
    have hm := hO (Lib.N46_2Fin.meas_cb q)
    rcases hf _ hm with h | h
    · exact ⟨False, (measure_eq_zero_iff_ae_notMem.1 h).mono fun ω h => iff_false_intro h⟩
    · refine ⟨True, ?_⟩
      filter_upwards [(prob_compl_eq_zero_iff (hle _ hm)).2 h] with ω h
      exact iff_true_intro h
  choose p hp using h
  have h1 := ae_all_iff.2 hp
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure Q
  obtain ⟨ω₀, h₀⟩ := h1.exists
  exact ⟨O ω₀, h1.mono fun ω h => window_eq fun q => (h q).trans (h₀ q).symm⟩

end CriticalFK.P1246

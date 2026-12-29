import CriticalFK.P348Patch
import CriticalFK.P53PinnedLaws
import IGBlueprint.Lib.N79_1PosFldGen
import IGBlueprint.Lib.N22_1WeightCut

/-! P348: the zero boundary field plus a bounded harmonic function, read well inside; one bound for all functions with the same
bound. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open MoT.S03S2 LQGMetric

/-- **Shift by a bounded harmonic function.** -/
theorem shift_bound {r : ℝ} (hr : 0 < r) {V : Window} (hV : IsCompact (closure (points V))) (hVr : closure (points V) ⊆ points (Dk r))
    : ∃ κ : ℝ, 0 < κ ∧ κ < r ∧ ∀ C : ℝ, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points (Dk r)) →
      (∀ z : ℂ, ‖z‖ ≤ κ → |g z| ≤ C) → ∀ f : Fld V → ℝ≥0∞, Measurable f →
      (∫⁻ h, f (restrictField V h + regular V g) ∂S01.diskLaw 0 r) ^ 2 ≤
        B * ∫⁻ h, f (restrictField V h) ^ 2 ∂S01.diskLaw 0 r := by
  obtain ⟨X, mX, ν, ψ, M, K', hν, hK', hK'W, hψM, hψ0, hψm, hcut⟩ :=
    Lib.N22_1Weight.exists_probe (W := Dk r) hV hVr
  have hP := P53.disk_probability 0 hr
  have hadm : ZBAdmissible (Dk r) := P40.disk_admissible 0 r
  have hne : (points (Dk r)).Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  have hVs : V ≤ Dk r := subset_closure.trans hVr
  obtain ⟨κ, hκr, hκ⟩ := exists_lt_subset_ball hK'.isClosed hK'W
  refine ⟨max κ (r / 2), lt_max_of_lt_right (by linarith), max_lt hκr (by linarith), fun C => ?_⟩
  set c : ℝ := C * M * (volume K').toReal
  set E : ℝ≥0∞ := ENNReal.ofReal (c ^ 2) * ν univ with hE
  have hEt : E ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)
  refine ⟨ENNReal.ofReal (Real.exp E.toReal), ENNReal.ofReal_ne_top, fun g hg hgC f hf => ?_⟩
  have hgc : ContinuousOn g (points (Dk r)) := harm_cont hg
  have hk : HarmonicDist (regular (Dk r) g) (points (Dk r)) := ⟨g, hg, fun φ _ => reg_apply (loc_cont hgc) φ⟩
  obtain ⟨u, hu1, hu2⟩ := hcut _ hk
  have hC : 0 ≤ C := (abs_nonneg _).trans (hgC 0 (by rw [norm_zero]; exact le_max_of_le_right (by linarith)))
  have h1 : ENNReal.ofReal (energy (points (Dk r)) u.1) ≤ E := by
    refine hu2.trans ((lintegral_mono fun x => ?_).trans_eq (lintegral_const (ENNReal.ofReal (c ^ 2))))
    refine ENNReal.ofReal_le_ofReal ?_
    rw [reg_apply (loc_cont hgc)]
    have e : ∫ z, g z * ψ x z = ∫ z in K', g z * ψ x z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hψ0 x z hz, mul_zero]).symm
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K') (f := fun z => g z * ψ x z) (C := C * M)
      hK'.measure_lt_top fun z hz => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hgC z ((mem_ball_zero_iff.1 (hκ hz)).le.trans (le_max_left _ _))) (hψM x z) (abs_nonneg _) hC
    rw [e]
    rw [Real.norm_eq_abs] at h2
    exact sq_le_sq' (by linarith [neg_abs_le (∫ z in K', g z * ψ x z), show c = C * M * volume.real K' from rfl])
      ((le_abs_self _).trans h2)
  have h2 : energy (points (Dk r)) u.1 ≤ E.toReal := (ENNReal.ofReal_le_iff_le_toReal hEt).1 h1
  have mR : Measurable (restrictField (U := Dk r) V) := Lib.N2_3R.measurable_restrictField hVs
  have h3 := Lib.N79_1Pos.Gen.shift_fun hadm hne (P40.disk_zeroGFF 0 r) u (hf.comp mR)
  have e : ∀ T : Fld (Dk r), restrictField V (T + regular (Dk r) u.1) = restrictField V T + regular V g := fun T => by
    rw [rest_add hVs]; congr 1
    refine fext fun φ => ?_
    have hs : tsupport (asTest (Dk r) φ : ℂ → ℝ) ⊆ closure (points V) := by
      rw [show (asTest (Dk r) φ : ℂ → ℝ) = φ from funext fun z => MoT.S03F1.asTest_apply hVs φ z]
      exact φ.tsupport_subset.trans subset_closure
    rw [MoT.S03F1.restrict_eval hVs, ← hu1 _ hs, ← MoT.S03F1.restrict_eval hVs, rest_reg hVs (loc_cont hgc)]
  simp only [Function.comp_apply, e] at h3
  refine h3.trans (mul_le_mul_left ?_ _)
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h2)

/-- The same for sets, on the scale of probabilities. -/
theorem shift_set {r : ℝ} (hr : 0 < r) {V : Window} (hV : IsCompact (closure (points V))) (hVr : closure (points V) ⊆ points (Dk r))
    : ∃ κ : ℝ, 0 < κ ∧ κ < r ∧ ∀ C : ℝ, ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points (Dk r)) →
      (∀ z : ℂ, ‖z‖ ≤ κ → |g z| ≤ C) → ∀ A : Set (Fld V), MeasurableSet A →
      (S01.diskLaw 0 r {h | restrictField V h + regular V g ∈ A}) ^ 2 ≤ B * S01.diskLaw 0 r {h | restrictField V h ∈ A} := by
  obtain ⟨κ, hκ0, hκr, H0⟩ := shift_bound hr hV hVr
  refine ⟨κ, hκ0, hκr, fun C => ?_⟩
  obtain ⟨B, hB, H⟩ := H0 C
  have hVs : V ≤ Dk r := subset_closure.trans hVr
  have mR : Measurable (restrictField (U := Dk r) V) := Lib.N2_3R.measurable_restrictField hVs
  refine ⟨B, hB, fun g hg hgC A hA => ?_⟩
  have h := H g hg hgC (A.indicator 1) (measurable_one.indicator hA)
  have e1 : ∫⁻ h, A.indicator (1 : Fld V → ℝ≥0∞) (restrictField V h + regular V g) ∂S01.diskLaw 0 r =
      S01.diskLaw 0 r {h | restrictField V h + regular V g ∈ A} := by
    have hm : MeasurableSet {h : Fld (Dk r) | restrictField V h + regular V g ∈ A} :=
      ((Lib.N25_2.measurable_add_fld (regular V g)).comp mR) hA
    rw [← lintegral_indicator_one hm]; rfl
  have e2 : ∫⁻ h, A.indicator (1 : Fld V → ℝ≥0∞) (restrictField V h) ^ 2 ∂S01.diskLaw 0 r =
      S01.diskLaw 0 r {h | restrictField V h ∈ A} := by
    have hm : MeasurableSet {h : Fld (Dk r) | restrictField V h ∈ A} := mR hA
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun h => ?_
    by_cases hh : restrictField V h ∈ A
    · rw [indicator_of_mem hh, indicator_of_mem (show h ∈ {h : Fld (Dk r) | restrictField V h ∈ A} from hh)]; simp
    · rw [indicator_of_notMem hh, indicator_of_notMem (show h ∉ {h : Fld (Dk r) | restrictField V h ∈ A} from hh)]; simp
  rwa [e1, e2] at h

end CriticalFK.P348

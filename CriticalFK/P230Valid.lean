import CriticalFK.P230Unshift
import CriticalFK.P223Transit
import CriticalFK.P54Local
import IGBlueprint.Lib.N4_6FieldCompose
import MoT.S08JH

/-! P230: a constant added to the Liouville field and to the disk leaves the chart valid. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S11

/-- The transported test has the same total mass. -/
theorem pullAdd_mass {U V : Window} {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V)) (hm : MapsTo f (points V) (points U)) {φ : Test V} {ψ : Test U}
    (h1 : tsupport ψ ⊆ f '' points V) (h2 : ∀ z ∈ points V, ψ (f z) * ‖deriv f z‖ ^ 2 = φ z) :
    ∫ z, ψ z = ∫ z, φ z := by
  obtain ⟨P, hP, -, hI, hj⟩ := Lib.N4_6FieldCompose.pullAdd_rule (b := fun _ => 0) hd hi hm
    continuousOn_const
  have e : ∀ y, ψ y = P φ y := by
    intro y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hne : deriv f z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
      have h3 : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hne)
      exact mul_right_cancel₀ h3 ((h2 z hz).trans (hj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (h1 h),
        image_eq_zero_of_notMem_tsupport fun h => hy (hP φ h)]
  have h3 := hI (fun _ => 1) φ
  simp only [one_mul] at h3
  rw [← h3]
  exact integral_congr_ae (Eventually.of_forall e)

theorem pullAdd_shift {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) {h : Fld U} {k : Fld V} (H : PullAdd f b h k) (c : ℝ) :
    PullAdd f b (shift h c) (shift k c) := by
  intro φ
  obtain ⟨ψ, h1, h2, h3⟩ := H φ
  refine ⟨ψ, h1, h2, ?_⟩
  rw [MoT.S03F1.shift_eval, MoT.S03F1.shift_eval, h3, pullAdd_mass hd hi hm h1 h2]
  ring

/-- A cut-off test, as a test. -/
theorem exists_cutTest (φ : Test dWin) {χ : ℂ → ℝ} (hχ : smooth χ) (z₀ : ℂ) (ε : ℝ) :
    ∃ T : Test dWin, ∀ z, T z = χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z : ℂ => χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z :=
    (hχ.comp ((contDiff_id.sub contDiff_const).const_smul _)).mul φ.contDiff
  have ht : tsupport (fun z : ℂ => χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z) ⊆ tsupport φ :=
    closure_mono (Function.support_mul_subset_right _ _)
  exact ⟨⟨_, hs, φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans φ.tsupport_subset⟩, fun _ => rfl⟩

theorem cutTest_apply (φ : Test dWin) {χ : ℂ → ℝ} (hχ : smooth χ) (z₀ : ℂ) (ε : ℝ) (z : ℂ) :
    asTest dWin (fun z => χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z) z = χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z :=
  Classical.epsilon_spec (p := fun T : Test dWin => ∀ z, T z = χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z)
    (exists_cutTest φ hχ z₀ ε) z

/-- Constants have no part at a point. -/
theorem noPointPart_shift {k : Fld dWin} {z₀ : ℂ} (h : NoPointPart k z₀) (c : ℝ) :
    NoPointPart (shift k c) z₀ := by
  intro φ χ hχ hc
  have h1 := h φ χ hχ hc
  have h2 : Tendsto (fun ε : ℝ => ∫ z, χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z) (𝓝[>] 0)
      (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ.continuous
    have hφ : Continuous φ := φ.contDiff.continuous
    refine tendsto_integral_filter_of_dominated_convergence (fun z => C * ‖φ z‖) ?_ ?_
      ((hφ.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.const_mul C) ?_
    · refine Eventually.of_forall fun ε => Continuous.aestronglyMeasurable ?_
      have h0 := hχ.continuous
      fun_prop
    · refine Eventually.of_forall fun ε => ae_of_all _ fun z => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton z₀)] with z hz
      have hz' : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
      refine tendsto_const_nhds.congr' ?_
      have hp : 0 < ‖z - z₀‖ / (|R| + 1) := div_pos hz' (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
      have h0 : χ ((ε⁻¹ : ℝ) • (z - z₀)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => ?_
        have h3 := mem_closedBall_zero_iff.1 (hR hm)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.1.le, inv_mul_le_iff₀ hε.1] at h3
        have h4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < |R| + 1)).1 hε.2
        nlinarith [le_abs_self R, hε.1]
      rw [h0, zero_mul]
  rw [integral_zero] at h2
  have h3 := h1.add (h2.const_mul c)
  rw [mul_zero, add_zero] at h3
  refine h3.congr fun ε => ?_
  rw [MoT.S03F1.shift_eval]
  simp only [cutTest_apply φ hχ]

theorem unitField_resc (D : S04.DiskState) (c : ℝ) :
    S05.unitField 2 (resc c D) = shift (S05.unitField 2 D) c :=
  MoT.S08J.chg_shift P104.conf_strip _ _

theorem valid_unsh {d : DepthReader} {b : ComparisonBase} {s n : ℕ} (a : ℕ → ℝ)
    (h : ValidQuantumChart d b s n) : ValidQuantumChart d (unsh a b) s n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : MoT.Conf (b.quantum s n).coord (P223.offPole (b.quantum s n)) ⊤ :=
    P223.Fits.coord_conf (D := (slotCaller d b s n).node.domain) ⟨h1, h2⟩
  refine ⟨h1, h2, ?_, fun z hz => ?_⟩
  · have h5 := pullAdd_shift hc.diff hc.inj hc.maps h3 (-a s)
    have hle : P223.offPole (b.quantum s n) ≤ dWin := by
      intro z hz
      have hz' : z ∈ IGBlueprint.D \ (b.quantum s n).poles := by
        rw [← P223.points_offPole]; exact hz
      exact interior_maximal Subset.rfl (Metric.isOpen_ball : IsOpen IGBlueprint.D) hz'.1
    have h6 := P54.restrict_shift hle (S05.unitField 2 (b.quantum s n).disk) (-a s)
    rw [← unitField_resc] at h6
    exact h6.symm ▸ h5
  · have h5 := noPointPart_shift (h4 z hz) (-a s)
    rw [← unitField_resc] at h5
    exact h5

end CriticalFK.P230

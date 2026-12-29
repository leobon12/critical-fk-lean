import CriticalFK.P156RawScale

/-! P653: a scale-invariant small-ball event for the raw Cauchy pair. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P653
open F04

def calm (r : ℝ) (t : ℝ≥0) : Set CadlagPath :=
  {w | ∀ s ≤ t, ‖w.val s‖ ≤ r}

lemma measurableSet_calm (r : ℝ) (t : ℝ≥0) : MeasurableSet (calm r t) := by
  have h := (P156.measurableSet_stays (Metric.isClosed_closedBall (x := (0 : ℝ × ℝ)) (ε := r)) 0).preimage
    (measurable_id.prodMk (measurable_const (a := t)))
  simpa [calm, zero_add, Metric.mem_closedBall, dist_zero_right] using h

lemma calm_time_mono {r : ℝ} {s t : ℝ≥0} (hst : s ≤ t) : calm r t ⊆ calm r s :=
  fun _ hw u hu => hw u (hu.trans hst)

lemma exists_calm_time {r : ℝ} (hr : 0 < r) (w : CadlagPath) (hw : w.val 0 = 0) :
    ∃ t : ℝ≥0, 0 < t ∧ w ∈ calm r t := by
  have he : ∀ᶠ s in 𝓝[≥] (0 : ℝ≥0), ‖w.val s‖ < r := by
    have h := (P156.right_tendsto w 0).norm
    rw [hw, norm_zero] at h
    exact h.eventually (gt_mem_nhds hr)
  obtain ⟨t, ht, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp he
  exact ⟨t, ht, fun s hs => (hsub ⟨zero_le, hs⟩).le⟩

theorem exists_calm_half {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ≥0, 0 < t ∧ (1 / 2 : ℝ≥0∞) < P (calm r t) := by
  have := hP.1
  let ts : ℕ → ℝ≥0 := fun n => 1 / (n + 1 : ℕ)
  have hm : Monotone fun n => calm r (ts n) := by
    intro i j hij
    apply calm_time_mono
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have hu : P (⋃ n, calm r (ts n)) = 1 := by
    have hae : ∀ᵐ w ∂P, w ∈ ⋃ n, calm r (ts n) := by
      filter_upwards [P156.start_zero hP] with w hw
      obtain ⟨t, ht, hwt⟩ := exists_calm_time hr w hw
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
      exact mem_iUnion.mpr ⟨n, calm_time_mono (by simpa [ts] using hn.le) hwt⟩
    calc
      P (⋃ n, calm r (ts n)) = P univ := measure_congr (by
        filter_upwards [hae] with w hw
        exact propext ⟨fun _ => mem_univ w, fun _ => hw⟩)
      _ = 1 := measure_univ
  have hs : (1 / 2 : ℝ≥0∞) < ⨆ n, P (calm r (ts n)) := by
    rw [← hm.measure_iUnion, hu]
    norm_num
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hs
  exact ⟨ts n, by dsimp [ts]; positivity, hn⟩

lemma norm_dz (l : ℝ≥0) (x : ℝ × ℝ) : ‖P156.dz l x‖ = (l : ℝ) * ‖x‖ := by
  change ‖(l : ℝ) • x‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg l.coe_nonneg]

lemma calm_scale {l : ℝ≥0} (hl : 0 < l) (r : ℝ) (t : ℝ≥0) :
    P156.dl hl ⁻¹' calm ((l : ℝ) * r) (l * t) = calm r t := by
  ext w
  change (∀ s ≤ l * t, ‖P156.dz l (w.val (s / l))‖ ≤ (l : ℝ) * r) ↔ _
  simp only [norm_dz, mul_le_mul_iff_right₀ (show (0 : ℝ) < l from hl)]
  constructor
  · intro h s hs
    have h' := h (l * s) (by simpa [mul_comm] using mul_le_mul_left hs l)
    simpa [mul_div_cancel_left₀ _ hl.ne'] using h'
  · intro h s hs
    exact h (s / l) ((div_le_iff₀ hl).mpr (by simpa [mul_comm] using hs))

theorem calm_scale_measure {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {l : ℝ≥0} (hl : 0 < l) (r : ℝ) (t : ℝ≥0) :
    P (calm ((l : ℝ) * r) (l * t)) = P (calm r t) := by
  calc
    P (calm ((l : ℝ) * r) (l * t)) =
        (P.map (P156.dl hl)) (calm ((l : ℝ) * r) (l * t)) := by rw [P156.raw_scale hP hl]
    _ = _ := by
      rw [Measure.map_apply (P156.measurable_dl hl) (measurableSet_calm _ _), calm_scale]

/-- One deterministic time works at all spatial scales. -/
theorem uniform_calm_half {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) :
    ∃ t₀ : ℝ≥0, 0 < t₀ ∧ ∀ l : ℝ≥0, 0 < l →
      (1 / 2 : ℝ≥0∞) < P (calm ((l : ℝ) / 4) (l * t₀)) := by
  obtain ⟨t₀, ht, h⟩ := exists_calm_half hP (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨t₀, ht, fun l hl => ?_⟩
  have e := calm_scale_measure hP hl (1 / 4) t₀
  rw [mul_one_div] at e
  rwa [e]

end CriticalFK.P653

#print axioms CriticalFK.P653.exists_calm_half
#print axioms CriticalFK.P653.uniform_calm_half

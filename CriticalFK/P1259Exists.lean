import CriticalFK.P1259Start
import CriticalFK.P192Limit
import CriticalFK.P38JordanBoundary
import CriticalFK.P191Probability
import CriticalFK.P508Placement
import CriticalFK.S09StatementsSampling

/-! P1259: the finite sphere has a loop with both perimeters in a fixed macroscopic window, with
probability near one (Corollary 5.19: the limit has a loop, and its length is positive). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1259
open I01 S03

/-- No loop with both perimeters in the window `m`. -/
def Fail (m : ℕ) : Set S09.FiniteSample := {x | ¬ ∃ L : S09.SourceLoop x,
  S19.PerimeterWindow (1 / (m+1 : ℝ)) (m+1) x.1 (bluePerimeter (ST1.representative x.2.1) L) ∧
  S19.PerimeterWindow (1 / (m+1 : ℝ)) (m+1) x.1 (redPerimeter (ST1.representative x.2.1) L)}

theorem fail_measurable (m : ℕ) : MeasurableSet (Fail m) := by
  have h : Measurable (fun x : S09.FiniteSample => (x ∈ Fail m : Prop)) := by
    apply P508.measurable_sigma
    intro N
    apply P508.measurable_sigma
    intro c
    exact measurable_const (a := ((⟨N, c, ST1.cornerMarks _⟩ : S09.FiniteSample) ∈ Fail m : Prop))
  exact h.setOf

theorem flags_of_loop {n : ℕ} (m : ℕ) (y : ST1.Sample (ST4.size n))
    (h : centralFlags y.1 m = []) : (⟨ST4.size n, y⟩ : S09.FiniteSample) ∈ Fail m := by
  rintro ⟨L, h1, h2⟩
  have hc := P85.starts_card (ST1.representative y.1) L
  have hp : 0 < (P85.starts (ST1.representative y.1) L).card := by
    rw [hc]; exact Nat.add_pos_left h1.1 _
  obtain ⟨t, ht⟩ := Finset.card_pos.1 hp
  obtain ⟨rfl, hb⟩ := (Finset.mem_filter.1 ht).2
  simp only [centralFlags, Finset.toList_eq_nil, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies] at h
  exact h ⟨hb, h1, h2⟩

/-- A perimeter near a positive length lies in every large window. -/
theorem window_of_near {k n m : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (h : |(k:ℝ) / S03.B n - ℓ| < ℓ/2)
    (h1 : 2/ℓ ≤ m) (h2 : 2*ℓ ≤ m) : S19.PerimeterWindow (1 / (m+1 : ℝ)) (m+1) n k := by
  obtain ⟨h3, h4⟩ := abs_lt.1 h
  have hr : 0 < (k:ℝ) / S03.B n := by linarith
  have hB : 0 < S03.B n := by
    rcases (B_nonneg n).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hr; exact absurd hr (lt_irrefl _)
  have hk : (0:ℝ) < k := (div_pos_iff_of_pos_right hB).1 hr
  refine ⟨by exact_mod_cast hk, (le_div_iff₀ hB).1 ?_, (div_le_iff₀ hB).1 (by linarith)⟩
  have h5 : 1 / (m+1 : ℝ) ≤ ℓ/2 := by
    rw [div_le_iff₀ hℓ] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- On a good sample the windows are eventually occupied. -/
theorem good_eventually {x : ℕ → S09.FiniteSample} {y : S09.SphereSample}
    (h : S09.OrdinaryComparison x y) (hn : Nonempty (ST3.Occurrence y.1.2))
    (hl : ∀ i : ST3.Occurrence y.1.2, 0 < S09.intrinsicLength y.1.1 (ST3.occurrenceLoop i))
    (hd : ∀ i : ST3.Occurrence y.1.2, 0 < (ST3.occurrenceLoop i).diameter)
    {s : ℕ → ℕ} (hs : StrictMono s) : ∀ᶠ n in atTop, x n ∉ Fail (s n) := by
  obtain ⟨H, -, -, -, ⟨η, -, hη⟩, -⟩ := h
  obtain ⟨i⟩ := hn
  set ℓ := S09.intrinsicLength y.1.1 (ST3.occurrenceLoop i) with hℓ
  have h0 : 0 < ℓ := hl i
  have hd0 := hd i
  have hS : Tendsto (fun n => (s n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.tendsto_atTop
  filter_upwards [hη (min (ℓ/2) ((ST3.occurrenceLoop i).diameter/2)) (by positivity),
    hS.eventually_ge_atTop (2/ℓ), hS.eventually_ge_atTop (2*ℓ)] with n hn h1 h2 hf
  obtain ⟨A, B, e, h3, -, h4⟩ := hn
  have hi : i ∈ B := by
    by_contra hc
    have := (h4 i hc).trans (min_le_right _ _)
    linarith
  obtain ⟨-, h5, h6⟩ := h3 (e.symm ⟨i, hi⟩)
  rw [Equiv.apply_symm_apply] at h5 h6
  exact hf ⟨_, window_of_near h0 (h5.trans_le (min_le_left _ _)) h1 h2,
    window_of_near h0 (h6.trans_le (min_le_left _ _)) h1 h2⟩

/-- **Existence of a central loop**, from the comparison of the finite spheres with the limit. -/
theorem CentralExists_of (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect)
    (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S08.P5_9) : CentralExists := by
  by_contra hc
  unfold CentralExists at hc
  push Not at hc
  obtain ⟨η, hη, hc⟩ := hc
  obtain ⟨r, hr, hbad⟩ := extraction_forall_of_frequently hc
  have hν : IsProbabilityMeasure S09.sphereSamplingLaw :=
    P191.sampling_probability (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure ST3.LoopCollection)
  obtain ⟨s, hs, Q, hQ, hfin, hlim, hgood⟩ := h1.2 (by rw [measure_univ]; exact one_ne_zero) r hr
  have hlim' : Q.map Prod.snd = S09.sphereSamplingLaw := by
    rw [hlim, S09.normalizedFinite, measure_univ, inv_one, one_smul]
  have hlen := h2.2.2.2
  have hsph := P192.goodSphere_ae h3 h4
  have hall : ∀ᵐ x ∂Q, ∀ᶠ j in atTop, x.1 j ∉ Fail (s j) := by
    have t1 : ∀ᵐ x ∂Q, _ := ae_of_ae_map measurable_snd.aemeasurable (hlim' ▸ hlen)
    have t2 : ∀ᵐ x ∂Q, _ := ae_of_ae_map measurable_snd.aemeasurable (hlim' ▸ hsph)
    filter_upwards [hgood, t1, t2] with x a b c
    exact good_eventually a c.2.1 b
      (fun i => P38.simple_loop_positive_diameter (c.1.loops i).1.1) hs
  have hmeas : ∀ j, MeasurableSet {x : (ℕ → S09.FiniteSample) × S09.SphereSample |
      x.1 j ∈ Fail (s j)} := fun j =>
    ((measurable_pi_apply j).comp measurable_fst) (fail_measurable (s j))
  have h0 : Tendsto (fun j => Q {x | x.1 j ∈ Fail (s j)}) atTop (𝓝 (Q ∅)) := by
    refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty
      hmeas ?_
    filter_upwards [hall] with x hx
    filter_upwards [hx] with j hj
    simpa using hj
  rw [measure_empty] at h0
  obtain ⟨j, hj⟩ := (h0.eventually_lt_const (ENNReal.ofReal_pos.2 hη)).exists
  refine absurd hj (not_lt.2 ((hbad (s j)).le.trans ?_))
  have e1 : Q {x | x.1 j ∈ Fail (s j)} = S09.finiteSphereLaw (r (s j)) (Fail (s j)) := by
    have := P191.finiteSphereLaw_probability (r (s j))
    have e2 := congrArg (fun μ => μ (Fail (s j))) (hfin j)
    have hmj : Measurable fun x : (ℕ → S09.FiniteSample) × S09.SphereSample => x.1 j :=
      (measurable_pi_apply j).comp measurable_fst
    rw [S09.normalizedFinite, measure_univ, inv_one, one_smul] at e2
    rw [← e2]
    exact (Measure.map_apply hmj (fail_measurable (s j))).symm
  rw [e1]
  exact (measure_mono fun y hy => flags_of_loop (s j) y hy).trans
    (Measure.le_map_apply (μ := ST1.sampleMeasure (ST4.size (r (s j))))
      (P191.measurable_sigma_in (ST4.size (r (s j)))).aemeasurable (Fail (s j)))

end CriticalFK.P1259

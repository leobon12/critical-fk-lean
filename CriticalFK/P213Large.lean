import CriticalFK.P213Net
import CriticalFK.P213Targets
import CriticalFK.S10StatementsEnergy
import CriticalFK.S10StatementsFans

/-! P213: the event that some cell has a large image is covered, for every chart, by a measurable set
which depends on the chart only through the areas of the images of countably many boxes. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib

instance discLaw_prob (m : ℝ) : IsProbabilityMeasure (gffLaw dWin (fun _ => m)) :=
  N25_2.isProbabilityMeasure_gffLaw (LQGMetric.zbAdmissible_of_isBounded S10.round_isJordanWindow.2)
    (continuousOn_const.locallyIntegrableOn dWin.isOpen.measurableSet)

/-- What is used of L6.5. -/
def GoodCells (c : ℝ) (h : Fld dWin) : Prop := ∀ n, S10.CellIndex dWin (S10.halfLayer dWin c h) n →
  S10.IsJordanWindow (S10.cell dWin (S10.halfLayer dWin c h) n) ∧
    (closure (points (S10.cell dWin (S10.halfLayer dWin c h) n)) ∩ frontier (points dWin)).Nonempty

theorem ae_goodCells (h1 : CriticalFK.S10.L6_5_identification) (c : ℝ) :
    ∀ᵐ h ∂gffLaw dWin (fun _ => c * S10.heightGap), GoodCells c h := by
  obtain ⟨y, hy, -⟩ := exists_targets (ζ := 1) (by simp) one_pos
  exact (h1.fixed S10.round_isJordanWindow c (fun _ => pt (ac 1 (-1 : ℝ))) (fun _ => y) (fun _ => hy)).mono
    fun h hh => hh.2.2.1

theorem exists_far {f : ℂ → ℂ} (hf : ContinuousOn f (closure D)) {S : Set ℂ} (hS : S ⊆ D) {r : ℝ} (hr : 0 < r)
    (h : r < diam (f '' closure S)) : ∃ a ∈ S, ∃ b ∈ S, r < dist (f a) (f b) := by
  by_contra hn
  push Not at hn
  have h1 : diam (f '' S) ≤ r := diam_le_of_forall_dist_le hr.le (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hn a ha b hb)
  have h2 : f '' closure S ⊆ closure (f '' S) := (hf.mono (closure_mono hS)).image_closure
  have h3 : Bornology.IsBounded (f '' S) := by
    refine isBounded_iff.2 ⟨r, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hn a ha b hb
  have h4 := diam_mono h2 h3.closure
  rw [diam_closure] at h4
  linarith

/-- The threshold of the area at level `j`. -/
def thr (r : ℝ) (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((r / 96 * wt j) ^ 2)

/-- **A large cell needs a long contact at a box of large image, or a chart of large area.** -/
theorem large_needs {f : ℂ → ℂ} {U : Window} (hf : S10.JordanConformalMap f U) {τ r c : ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hr : 0 < r) (Y : Nets τ) (harea : volume (points U) ≤ ENNReal.ofReal ((r * τ / 96) ^ 2)) {h : Fld dWin}
    (hg : GoodCells c h) (hl : S10.LargeCell f r c h) :
    ∃ (p : Y.Idx) (j : ℕ), thr r j < volume (f '' Y.bx p) ∧ S10.LongTentContact 3 2 p.1.2 (sc τ p.1.1) j c h := by
  obtain ⟨-, hd, -, hb, hc, hi⟩ := hf
  obtain ⟨n, hn, hlt⟩ := hl
  obtain ⟨hJ, q, hq, hqf⟩ := hg n hn
  set S := points (S10.cell dWin (S10.halfLayer dWin c h) n)
  have hSD : S ⊆ D := fun z hz => ((cell_shape hn hJ).2.1 hz).1
  have hq1 : ‖q‖ = 1 := by
    rw [S10.points_dWin, D, frontier_ball _ one_ne_zero] at hqf
    simpa using hqf
  obtain ⟨a, ha, b, hb', hab⟩ := exists_far hc hSD hr hlt
  by_contra hno
  push Not at hno
  have key := cell_chain hd (hi.mono subset_closure) hτ hτ4 (M := r / 96) (N := r * τ / 96) (by positivity) (by positivity) Y hSD
    hq hq1 (fun p j ht => by
      by_contra hlt'
      exact hno p j (not_le.1 hlt') ⟨n, hn, ht.1, ht.2⟩) (by rw [hb.image_eq]; exact harea) ha hb'
  have e : 24 * (r * τ / 96) / τ = r / 4 := by field_simp; ring
  rw [e] at key
  linarith

theorem summable_levels {d : ℝ} (hd : 0 < d) (A : ℝ) (hA : 0 ≤ A) :
    Summable fun j : ℕ => A * Real.exp (-d * j) * (96 / wt j) ^ 2 := by
  have h1 := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul 4 hd)
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (h1.mul_left (A * 96 ^ 2 * Real.exp (2 * d)))
  have e1 : 96 / wt j = 96 * ((j + 1) * (j + 2)) := by unfold wt; field_simp
  have e2 : Real.exp (2 * d) * Real.exp (-d * ((j + 2 : ℕ) : ℝ)) = Real.exp (-d * j) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2 : ((j : ℝ) + 1) * (j + 2) ≤ (j + 2) ^ 2 := by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have h3 : (((j : ℝ) + 1) * (j + 2)) ^ 2 ≤ ((j + 2) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  calc A * Real.exp (-d * j) * (96 / wt j) ^ 2 = A * 96 ^ 2 * Real.exp (-d * j) * (((j : ℝ) + 1) * (j + 2)) ^ 2 := by
        rw [e1]; ring
    _ ≤ A * 96 ^ 2 * Real.exp (-d * j) * ((j + 2) ^ 2) ^ 2 := by gcongr
    _ = _ := by rw [← e2]; push_cast; ring

/-- **The measurable cover, with its probability, for all charts at once.** -/
theorem cover (h1 : CriticalFK.S10.U6_2e) (h2 : CriticalFK.S10.L6_5_identification) :
    ∃ A : ℝ, 0 < A ∧ ∃ (τ : ℝ) (Y : Nets τ), 0 < τ ∧ ∀ c r : ℝ, 0 < r →
      ∃ (T₀ : Set (Fld dWin)) (T : Y.Idx → ℕ → Set (Fld dWin)), MeasurableSet T₀ ∧ (∀ p j, MeasurableSet (T p j)) ∧
        ∀ (U : Window) (f : ℂ → ℂ), S10.JordanConformalMap f U →
          (∀ h, S10.LargeCell f r c h → ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal A * volume (points U) ∨ h ∈ T₀ ∨
            ∃ p j, thr r j < volume (f '' Y.bx p) ∧ h ∈ T p j) ∧
          gffLaw dWin (fun _ => c * S10.heightGap) {h | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal A * volume (points U) ∨
            h ∈ T₀ ∨ ∃ p j, thr r j < volume (f '' Y.bx p) ∧ h ∈ T p j} ≤
              min 1 (ENNReal.ofReal A * volume (points U) / ENNReal.ofReal (r ^ 2)) := by
  obtain ⟨A₀, d, t₀, hA₀, hd, ht₀, H⟩ := h1 3 2 (by norm_num) (by norm_num)
  set τ := min t₀ (1 / 4) with hτdef
  have hτ : 0 < τ := lt_min ht₀ (by norm_num)
  have hτ4 : τ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨Y⟩ := exists_nets hτ
  obtain ⟨M, hM⟩ := overlap
  set k : ℕ → ℝ := fun j => A₀ * Real.exp (-d * j) * (96 / wt j) ^ 2 with hk
  have hk0 : ∀ j, 0 ≤ k j := fun j => by positivity
  have hks : Summable k := summable_levels hd A₀ hA₀.le
  set S := ∑' j, k j with hS
  have hS0 : 0 ≤ S := tsum_nonneg hk0
  have hA : 0 < M * S + (96 / τ) ^ 2 := by positivity
  refine ⟨M * S + (96 / τ) ^ 2, hA, τ, Y, hτ, fun c r hr => ?_⟩
  set μ := gffLaw dWin (fun _ => c * S10.heightGap) with hμ
  set A := M * S + (96 / τ) ^ 2 with hAdef
  have hr2 : 0 < r ^ 2 := by positivity
  have hr0 : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 hr2).ne'
  refine ⟨toMeasurable μ {h | ¬ GoodCells c h}, fun p j => toMeasurable μ {h | S10.LongTentContact 3 2 p.1.2 (sc τ p.1.1) j c h},
    measurableSet_toMeasurable _ _, fun p j => measurableSet_toMeasurable _ _, fun U f hf => ⟨fun h hl => ?_, ?_⟩⟩
  · by_contra hno
    push Not at hno
    obtain ⟨n1, n2, n3⟩ := hno
    have hg : GoodCells c h := by
      by_contra hg; exact n2 (subset_toMeasurable _ _ hg)
    have harea : volume (points U) ≤ ENNReal.ofReal ((r * τ / 96) ^ 2) := by
      have e : (r * τ / 96) ^ 2 = r ^ 2 / (96 / τ) ^ 2 := by field_simp
      rw [e, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (Or.inl ENNReal.ofReal_ne_top), mul_comm]
      refine le_trans ?_ n1.le
      gcongr
      have : 0 ≤ M * S := by positivity
      linarith
    obtain ⟨p, j, h3, h4⟩ := large_needs hf hτ hτ4 hr Y harea hg hl
    exact n3 p j h3 (subset_toMeasurable _ _ h4)
  · by_cases hbig : ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal A * volume (points U)
    · refine prob_le_one.trans (le_min le_rfl ?_)
      rw [ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl ENNReal.ofReal_ne_top), one_mul]
      exact hbig
    refine le_min prob_le_one ?_
    have hsub : {h | ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal A * volume (points U) ∨
        h ∈ toMeasurable μ {h | ¬ GoodCells c h} ∨ ∃ p j, thr r j < volume (f '' Y.bx p) ∧
          h ∈ toMeasurable μ {h | S10.LongTentContact 3 2 p.1.2 (sc τ p.1.1) j c h}} ⊆
        toMeasurable μ {h | ¬ GoodCells c h} ∪ ⋃ p : Y.Idx, ⋃ j : ℕ, {h | thr r j < volume (f '' Y.bx p) ∧
          h ∈ toMeasurable μ {h | S10.LongTentContact 3 2 p.1.2 (sc τ p.1.1) j c h}} := by
      rintro h (h3 | h3 | ⟨p, j, h3⟩)
      · exact (hbig h3).elim
      · exact Or.inl h3
      · exact Or.inr (mem_iUnion₂.2 ⟨p, j, h3⟩)
    have hz : μ (toMeasurable μ {h | ¬ GoodCells c h}) = 0 := by
      rw [measure_toMeasurable]; exact ae_goodCells h2 c
    have hone : ∀ (p : Y.Idx) (j : ℕ), μ {h | thr r j < volume (f '' Y.bx p) ∧
        h ∈ toMeasurable μ {h | S10.LongTentContact 3 2 p.1.2 (sc τ p.1.1) j c h}} ≤
          volume (f '' Y.bx p) * (ENNReal.ofReal (k j) / ENNReal.ofReal (r ^ 2)) := by
      intro p j
      by_cases hv : thr r j < volume (f '' Y.bx p)
      · have h3 : μ (toMeasurable μ {h | S10.LongTentContact 3 2 p.1.2 (sc τ p.1.1) j c h}) ≤
            ENNReal.ofReal (A₀ * Real.exp (-d * j)) := by
          rw [measure_toMeasurable]
          exact H c p.1.2 (Y.one _ _ p.2) _ (sc_pos hτ _) ((sc_le hτ _).trans (min_le_left _ _)) j
        refine (measure_mono fun h hh => hh.2).trans (h3.trans ?_)
        have h4 : ENNReal.ofReal (A₀ * Real.exp (-d * j)) = thr r j * (ENNReal.ofReal (k j) / ENNReal.ofReal (r ^ 2)) := by
          have hw := wt_pos j
          rw [thr, ← ENNReal.ofReal_div_of_pos hr2, ← ENNReal.ofReal_mul (by positivity), hk]
          congr 1; field_simp
        rw [h4]
        exact mul_le_mul_left hv.le _
      · rw [show {h | thr r j < volume (f '' Y.bx p) ∧
          h ∈ toMeasurable μ {h | S10.LongTentContact 3 2 p.1.2 (sc τ p.1.1) j c h}} = ∅ from
            eq_empty_of_forall_notMem fun h hh => hv hh.1, measure_empty]
        exact bot_le
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [hz, zero_add]
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun p => (measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun j => hone p j)).trans ?_)
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right]
    have h5 : ∑' j, ENNReal.ofReal (k j) / ENNReal.ofReal (r ^ 2) = ENNReal.ofReal S / ENNReal.ofReal (r ^ 2) := by
      simp_rw [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hk0 hks]
    have h6 := area_sum hM hτ Y hf.2.1 (hf.2.2.2.2.2.mono subset_closure)
    rw [hf.2.2.2.1.image_eq] at h6
    rw [h5, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ((mul_le_mul_left h6 _).trans ?_) _
    rw [mul_right_comm]
    refine mul_le_mul_left ?_ _
    rw [show (M : ℝ≥0∞) = ENNReal.ofReal M by simp, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ (96 / τ) ^ 2 := by positivity
    linarith

end CriticalFK.P213

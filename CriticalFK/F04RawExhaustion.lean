import CriticalFK.F04ProjectiveLocalLaw
import CriticalFK.F04BoundaryPolarity

/-! # Exhaustion of raw paths by the compact exit times. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

lemma boxExit_not_mem_openBox (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0)
    (w : CadlagPath) (ht : boxExit z a b T w < T) :
    z + w.val (boxExit z a b T w) ∉ Ioo a b ×ˢ Ioo a b := by
  have hc : ∀ w : CadlagPath, IsRightContinuous (fun t => z + w.val t) :=
    fun w => (w.2.continuous_comp (continuous_const.add continuous_id)).isRightContinuous
  have h := Entrance.value_mem_closure hc ht
  exact (closure_minimal (compl_subset_compl.mpr
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
    (isOpen_Ioo.prod isOpen_Ioo).isClosed_compl) h

lemma cadlag_compact_upper (z : ℝ × ℝ) (w : CadlagPath) (M : ℝ≥0) :
    ∃ R : ℝ, ∀ t ≤ M, (z + w.val t).1 ≤ R ∧ (z + w.val t).2 ≤ R := by
  have hL := isBounded_image_of_isCadlag_of_isCompact
    (w.2.continuous_comp ((continuous_const (y := z.1)).add continuous_fst)) (s := Icc 0 M) isCompact_Icc
  have hR := isBounded_image_of_isCadlag_of_isCompact
    (w.2.continuous_comp ((continuous_const (y := z.2)).add continuous_snd)) (s := Icc 0 M) isCompact_Icc
  obtain ⟨L, hL⟩ := hL.bddAbove
  obtain ⟨R, hR⟩ := hR.bddAbove
  exact ⟨max L R, fun t ht => ⟨(hL ⟨t, ⟨zero_le, ht⟩, rfl⟩).trans (le_max_left _ _),
    (hR ⟨t, ⟨zero_le, ht⟩, rfl⟩).trans (le_max_right _ _)⟩⟩

lemma eventually_positive_values_in_openBox {z : ℝ × ℝ} {w : CadlagPath} {M : ℝ≥0}
    (hsep : ∃ ε : ℝ, 0 < ε ∧ ∀ t ≤ M,
      ε ≤ |(z + w.val t).1| ∧ ε ≤ |(z + w.val t).2|) :
    ∀ᶠ n : ℕ in atTop, ∀ t ≤ M, z + w.val t ∈ positiveQuadrant →
      z + w.val t ∈ Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ×ˢ
        Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) := by
  obtain ⟨ε, hε, he⟩ := hsep
  obtain ⟨R, hR⟩ := cadlag_compact_upper z w M
  filter_upwards [eventually_contains_box (half_pos hε) (R + 1)] with n hn
  intro t ht hp
  have hb : z + w.val t ∈ Icc ε R ×ˢ Icc ε R := by
    rcases he t ht with ⟨hL, hR'⟩
    rw [abs_of_pos hp.1] at hL
    rw [abs_of_pos hp.2] at hR'
    exact ⟨⟨hL, (hR t ht).1⟩, ⟨hR', (hR t ht).2⟩⟩
  have hr : ε / 2 ≤ R + 1 := by linarith [hb.1.1, hb.1.2]
  have hlow := (hn (show (ε / 2, ε / 2) ∈ Icc (ε / 2) (R + 1) ×ˢ
    Icc (ε / 2) (R + 1) from ⟨⟨le_rfl, hr⟩, ⟨le_rfl, hr⟩⟩)).1.1
  have hupp := (hn (show (R + 1, R + 1) ∈ Icc (ε / 2) (R + 1) ×ˢ
    Icc (ε / 2) (R + 1) from ⟨⟨hr, le_rfl⟩, ⟨hr, le_rfl⟩⟩)).1.2
  exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
    ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩

theorem raw_eventually_terminal_killed {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (M : ℝ≥0) :
    ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, exitLevel z n w ≤ M →
      z + w.val (exitLevel z n w) ∉ positiveQuadrant := by
  filter_upwards [Boundary.raw_axes_avoided hP hz] with w hw
  obtain ⟨K, hK⟩ := exists_nat_ge M
  filter_upwards [eventually_positive_values_in_openBox (hw.2 M), eventually_ge_atTop K]
    with n hn hKn
  intro ht hp
  have hcap : M < (n : ℝ≥0) + 1 := by
    have : (K : ℝ≥0) ≤ n := by exact_mod_cast hKn
    exact lt_of_le_of_lt (hK.trans this) (lt_add_one _)
  exact boxExit_not_mem_openBox z _ _ _ w (ht.trans_lt hcap) (hn _ ht hp)

lemma exitLevel_le_quadrantExit (z : ℝ × ℝ) (n : ℕ) (w : CadlagPath) :
    (exitLevel z n w : ℝ≥0∞) ≤ quadrantExit (translatedPath z w) := by
  apply le_iInf
  intro t
  have he : z + w.val t.val ∉ coreBox n := by
    intro ht
    apply t.property
    exact ⟨lt_of_lt_of_le (by positivity) ht.1.1, lt_of_lt_of_le (by positivity) ht.2.1⟩
  by_cases ht : t.val ≤ (n : ℝ≥0) + 1
  · have h : exitLevel z n w ≤ t.val :=
      hittingBtwn_le_of_mem (u := fun s (w : CadlagPath) => z + w.val s)
        (s := (coreBox n)ᶜ) (ω := w) zero_le ht he
    exact_mod_cast h
  · have h : exitLevel z n w ≤ t.val :=
      (boxExit_le z _ _ _ w).trans (le_of_not_ge ht)
    exact_mod_cast h

lemma le_boxExit_of_before (z : ℝ × ℝ) (a b : ℝ) {T s : ℝ≥0} (w : CadlagPath)
    (hs : s ≤ T) (hp : ∀ t < s, z + w.val t ∈ Icc a b ×ˢ Icc a b) :
    s ≤ boxExit z a b T w := by
  by_contra hn
  obtain ⟨t, ht, hbad⟩ := (hittingBtwn_lt_iff s hs).mp (lt_of_not_ge hn)
  exact hbad (hp t ht.2)

theorem raw_local_survival_exhaustion {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < quadrantExit (translatedPath z w) ↔ ∃ n, t < exitLevel z n w := by
  filter_upwards [Boundary.raw_axes_avoided hP hz] with w hw
  intro t
  constructor
  · intro ht
    obtain ⟨M, htM, hM⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp ht
    obtain ⟨K, hK⟩ := exists_nat_ge M
    obtain ⟨n, hn, hKn⟩ := ((eventually_positive_values_in_openBox (hw.2 M)).and
      (eventually_ge_atTop K)).exists
    have hcap : M ≤ (n : ℝ≥0) + 1 := by
      have : (K : ℝ≥0) ≤ n := by exact_mod_cast hKn
      exact (hK.trans this).trans (le_add_of_nonneg_right zero_le)
    refine ⟨n, (show t < M by exact_mod_cast htM).trans_le ?_⟩
    apply le_boxExit_of_before z _ _ w hcap
    intro s hs
    have hp := mem_quadrant_before_exit ((show (s : ℝ≥0∞) < M by exact_mod_cast hs).trans hM)
    exact Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hn s hs.le hp)
  · rintro ⟨n, hn⟩
    exact (show (t : ℝ≥0∞) < (exitLevel z n w : ℝ≥0∞) by exact_mod_cast hn).trans_le
      (exitLevel_le_quadrantExit z n w)

#print axioms raw_eventually_terminal_killed
#print axioms raw_local_survival_exhaustion

end CriticalFK.F04.Localization

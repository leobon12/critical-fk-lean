import CriticalFK.P201Decay
import CriticalFK.S10StatementsFans
import CriticalFK.S43Statements

/-! P201: **D6.2a and U6.2a from U6.1a.** -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical ENNReal

namespace CriticalFK.P201
open AreaHalf

/-- **D6.2a.** Of U6.1a only the existence (first conjunct of its second clause) is used. -/
theorem D6_2a_tv (h1 : TV) : S10.D6_2a := by
  intro U hU c
  have hT := half_map h1 hU c
  refine ⟨hT, ?_⟩
  have hr := tv_rev hU.2 hT
  filter_upwards [hr.reg, hr.lab] with h h2 h3
  refine ⟨h2.1, fun n hn => ?_⟩
  rcases h3 n hn with h4 | h4
  · left; rw [h4]; ring
  · right; rw [show (halfLayer U c h).label n = _ from h4]; ring

variable {U : Window} {c : ℝ}

def Sodd (c : ℝ) : Set ℝ := {(c - 2) * heightGap, c * heightGap, (c + 2) * heightGap}
def Sev (c : ℝ) : Set ℝ :=
  {(c - 2) * heightGap, (c - 1) * heightGap, (c + 1) * heightGap, (c + 2) * heightGap}

theorem fin_odd (c : ℝ) : (Sodd c).Finite := by unfold Sodd; exact Set.toFinite _
theorem fin_ev (c : ℝ) : (Sev c).Finite := by unfold Sev; exact Set.toFinite _

theorem not_act {s : ℝ} (h : s ∉ Act0 c) : s = (c - 2) * heightGap ∨ s = (c + 2) * heightGap := by
  by_contra h'
  rw [not_or] at h'
  exact h h'

theorem new_ev : newS (Sev c) (Act0 c) heightGap heightGap ⊆ Sodd c := by
  rintro s (⟨-, h⟩ | ⟨t, h1, h2, h3⟩)
  · rcases not_act h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases h1 with h1 | h1 | h1 | h1
    · exact absurd h1 h2.1
    · rcases h3 with h3 | h3
      · left; rw [h3, h1]; ring
      · right; left; rw [h3, h1]; ring
    · rcases h3 with h3 | h3
      · right; left; rw [h3, h1]; ring
      · right; right; rw [mem_singleton_iff, h3, h1]; ring
    · exact absurd h1 h2.2

theorem new_odd : newS (Sodd c) (Act0 c) heightGap heightGap ⊆ Sev c := by
  rintro s (⟨-, h⟩ | ⟨t, h1, h2, h3⟩)
  · rcases not_act h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases h1 with h1 | h1 | h1
    · exact absurd h1 h2.1
    · rcases h3 with h3 | h3
      · right; left; rw [h3, h1]; ring
      · right; right; left; rw [h3, h1]; ring
    · exact absurd h1 h2.2

theorem new_full : newS (Sodd c) (Act0 c) (2 * heightGap) (2 * heightGap) ⊆
    {c * heightGap - 2 * heightGap, c * heightGap + 2 * heightGap} := by
  rintro s (⟨-, h⟩ | ⟨t, h1, h2, h3⟩)
  · rcases not_act h with h | h
    · left; rw [h]; ring
    · right; rw [mem_singleton_iff, h]; ring
  · rcases h1 with h1 | h1 | h1
    · exact absurd h1 h2.1
    · rcases h3 with h3 | h3
      · left; rw [h3, h1]
      · right; rw [mem_singleton_iff, h3, h1]
    · exact absurd h1 h2.2

theorem act_meas : MeasurableSet (Act0 c) :=
  (measurableSet_singleton _).compl.inter (measurableSet_singleton _).compl

/-- Every layer of the sweep is revealed. -/
theorem sweep_rev (h1 : TV) (hU : IsJordanWindow U) (c : ℝ) : ∀ j : ℕ,
    IsRev U (gffLaw U fun _ => c * heightGap) (Sev c) (MM U c (2 * j)) ∧
      IsRev U (gffLaw U fun _ => c * heightGap) (Sodd c) (MM U c (2 * j + 1)) := by
  have hg := gap_pos
  have step : ∀ {S : Set ℝ} {k : ℕ}, S.Finite →
      IsRev U (gffLaw U fun _ => c * heightGap) S (MM U c k) →
      IsRev U (gffLaw U fun _ => c * heightGap) (newS S (Act0 c) heightGap heightGap) (MM U c (k + 1)) :=
    fun hS hA => fill_fin h1 hU hg hg (by linarith) hS act_meas hA
  have fev : (Sev c).Finite := fin_ev c
  have fodd : (Sodd c).Finite := fin_odd c
  intro j
  induction j with
  | zero =>
    have h0 : IsRev U (gffLaw U fun _ => c * heightGap) (Sev c) (MM U c 0) :=
      (tv_rev hU.2 (half_map h1 hU c)).mono (by
        rintro s (h | h)
        · right; left; rw [h]; ring
        · right; right; left; rw [show s = _ from h]; ring)
    exact ⟨h0, (step fev h0).mono new_ev⟩
  | succ j ih =>
    have h2 : IsRev U (gffLaw U fun _ => c * heightGap) (Sev c) (MM U c (2 * (j + 1))) :=
      (step fodd ih.2).mono new_odd
    exact ⟨h2, (step fev h2).mono new_ev⟩

/-- The records of a filling are good. -/
theorem ae_good (h1 : TV) (hU : IsJordanWindow U) {α : ℝ} (hα : heightGap ≤ α) {c0 : ℝ}
    {S : Set ℝ} (hS : S.Finite) {A : Fld U → Layer} (hA : IsRev U (gffLaw U fun _ => c0) S A) :
    ∀ᵐ h ∂gffLaw U (fun _ => c0), GR U (Act0 c) (recA U (Act0 c) (HH α α) A h) ∧
      ∀ n, CellGood U (Act0 c) α α n (A h) (FF U (Act0 c) (HH α α) n (A h) h) := by
  have hg := gap_pos
  have := gff_prob hU.2 c0
  obtain ⟨B0, hB0⟩ := hS.isBounded.exists_norm_le
  have hb : ∀ s ∈ S, |s| ≤ |B0| := fun s hs => (hB0 s hs).trans (le_abs_self _)
  filter_upwards [hA.reg, ae_cellGood hU.2 (abs_nonneg B0) hb hS.measurableSet act_meas
    (filler h1 U (hg.trans_le hα) (hg.trans_le hα) (by linarith)) hA] with h h2 h3
  exact ⟨⟨h2, fun n hn hs => (h3 n ⟨hn, hs⟩).1⟩, h3⟩

/-- **The active area tends to zero.** -/
theorem area_zero (h1 : TV) (hU : IsJordanWindow U) (c : ℝ) :
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      Tendsto (fun j : ℕ => ar U {c * heightGap} (MM U c (2 * j + 1) h)) atTop (𝓝 0) := by
  set P := gffLaw U (fun _ => c * heightGap)
  have hP : IsProbabilityMeasure P := gff_prob hU.2 _
  have fev : (Sev c).Finite := fin_ev c
  have fodd : (Sodd c).Finite := fin_odd c
  have hr := sweep_rev h1 hU c
  set e : ℕ → ℝ≥0∞ := fun j => ∫⁻ h, ar U {c * heightGap} (MM U c (2 * j + 1) h) ∂P
  have hstep : ∀ j, 2 * e (j + 1) ≤ e j := by
    intro j
    refine (ar_half h1 hU fev (hr (j + 1)).1).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_good h1 hU le_rfl fodd (hr j).2 (c := c)] with h h2
    exact ar_side h _ h2.1 h2.2
  have he : ∀ j, e j ≤ (2⁻¹ : ℝ≥0∞) ^ j * volume (U : Set ℂ) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, one_mul]
      refine (lintegral_mono fun h => ar_le _ _).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    | succ j ih =>
      have h2 : e (j + 1) ≤ 2⁻¹ * e j := by
        have h3 := mul_le_mul_right (hstep j) (2⁻¹ : ℝ≥0∞)
        rwa [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul] at h3
      refine h2.trans ((mul_le_mul_right ih _).trans_eq ?_)
      rw [pow_succ, ← mul_assoc, mul_comm (2⁻¹ : ℝ≥0∞) (2⁻¹ ^ j)]
  have hm : ∀ j, Measurable fun h => ar U {c * heightGap} (MM U c (2 * j + 1) h) := fun j =>
    meas_ar (measurableSet_singleton _) measurable_const (hr j).2.meas
  have hs : ∫⁻ h, ∑' j, ar U {c * heightGap} (MM U c (2 * j + 1) h) ∂P ≠ ∞ := by
    rw [lintegral_tsum fun j => (hm j).aemeasurable]
    refine ((ENNReal.tsum_le_tsum he).trans_lt ?_).ne
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    refine ENNReal.mul_lt_top ?_ hU.2.measure_lt_top
    rw [ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hm) hs] with h h2
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2.ne

/-- **U6.2a.** Of U6.1a the first two clauses are used: joint measurability of the maps, their
existence, and the uniqueness of the two-valued sets. -/
theorem U6_2a_tv (h1 : TV) : S10.U6_2a := by
  intro U hU c μ hμ
  have hg := gap_pos
  refine hμ.ae_le ?_
  have hr := sweep_rev h1 hU c
  have fev : (Sev c).Finite := fin_ev c
  have fodd : (Sodd c).Finite := fin_odd c
  have hfull : ∀ j, ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap),
      (fillA U (Act0 c) (HH (2 * heightGap) (2 * heightGap)) (MM U c (2 * j + 1)) h).trace =
        (fullLayer U c h).trace := fun j =>
    rev_unique h1 hU (by linarith) (by linarith) (by linarith)
      ((fill_fin h1 hU (by linarith) (by linarith) (by linarith) fodd act_meas (hr j).2).mono new_full)
  have hF := tv_rev hU.2 (h1.2 U (jordan_dir hU) (c * heightGap) (2 * heightGap) (2 * heightGap)
    (by linarith) (by linarith) (by linarith)).1
  filter_upwards [selective h1 hU c (Or.inl rfl), selective h1 hU c (Or.inr rfl),
    ae_all_iff.2 hfull, (hr 0).1.reg, hF.reg, area_zero h1 hU c,
    ae_all_iff.2 fun j => ae_good h1 hU le_rfl fev (hr j).1 (c := c),
    ae_all_iff.2 fun j => ae_good h1 hU le_rfl fodd (hr j).2 (c := c),
    ae_all_iff.2 fun j => ae_good h1 hU (by linarith : heightGap ≤ 2 * heightGap) fodd (hr j).2 (c := c),
    ae_all_iff.2 fun j => (hr j).2.lab]
    with h s1 s2 hfl hr0 hFr hz g1 g2 g3 hlab
  have hG : ∀ k, GR U (Act0 c) (recA U (Act0 c) (HH heightGap heightGap) (MM U c k) h) := by
    intro k
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exact (g1 j).1
    · exact (g2 j).1
  have hdr : ∀ k, drawnHalfLayers U c h (k + 1) = (MM U c k h).trace := fun k =>
    (drawn_eq (fun j _ => hG j) hr0.1).2
  have hfr : frontier (points U) ⊆ (fullLayer U c h).trace := hFr.1
  have hcl : closure (fullLayer U c h).trace = (fullLayer U c h).trace :=
    (fullLayer U c h).closed.isClosed.closure_eq
  have hcomp : ∀ n : ℕ, completedHalfLayers U c h (2 * n) = (fullLayer U c h).trace := by
    intro n
    rcases n with _ | n
    · refine Subset.antisymm ?_ ?_
      · rw [← hcl]
        refine closure_mono (union_subset ?_ ?_)
        · rw [← hcl]
          refine closure_mono (union_subset hfr (iUnion_subset fun w => iUnion_subset fun hw => ?_))
          exact absurd hw (Nat.not_lt_zero _)
        · refine iUnion_subset fun w => iUnion_subset fun hw => iUnion_subset fun _ => ?_
          obtain rfl : w = [] := List.length_eq_zero_iff.1 hw
          exact Subset.rfl
      · intro z hz
        exact subset_closure (Or.inr (mem_iUnion.2 ⟨[], mem_iUnion.2 ⟨rfl, mem_iUnion.2 ⟨⟨rfl, rfl⟩, hz⟩⟩⟩))
    · rw [← hfl n]
      exact completed_eq (k := 2 * n + 1) (fun j _ => hG j) hr0.1
  have hmono : ∀ n, drawnHalfLayers U c h n ⊆ (fullLayer U c h).trace := by
    intro n
    rw [← hcomp n]
    refine subset_closure.trans (closure_mono ?_)
    refine Subset.trans ?_ subset_union_left
    refine closure_mono (union_subset_union_right _ ?_)
    refine iUnion_mono fun w => iUnion_subset fun hw => ?_
    exact subset_iUnion_of_subset (hw.trans_le (by omega)) Subset.rfl
  refine ⟨?_, hcomp, Subset.antisymm ?_ ?_⟩
  · rintro t (rfl | rfl)
    · exact s1
    · exact s2
  · rw [← hcl]; exact closure_mono (iUnion_subset hmono)
  · intro x hx
    by_contra hxT
    set T := closure (⋃ n, drawnHalfLayers U c h n)
    have hTk : ∀ k, (MM U c k h).trace ⊆ T := fun k => by
      rw [← hdr k]; exact (subset_iUnion _ _).trans subset_closure
    have hxU : x ∈ points U := by
      by_contra hxU
      have h2 : x ∈ frontier (points U) := ⟨hFr.2.1 hx, fun h3 => hxU (interior_subset h3)⟩
      exact hxT (hTk 0 (hr0.1 h2))
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (U.isOpen.inter isClosed_closure.isOpen_compl) x ⟨hxU, hxT⟩
    have hle : ∀ j : ℕ, volume (Metric.ball x ε) ≤ ar U {c * heightGap} (MM U c (2 * j + 1) h) := by
      intro j
      have hoff : Metric.ball x ε ⊆ off U (MM U c (2 * j + 1) h) := fun z hz =>
        ⟨(hb hz).1, fun h3 => (hb hz).2 (hTk _ h3)⟩
      have hxb : x ∈ Metric.ball x ε := Metric.mem_ball_self hε
      have h3 : (MM U c (2 * j + 1) h).label (ix (off U (MM U c (2 * j + 1) h)) x) ∈ Act0 c := by
        have h4 : x ∈ (fillA U (Act0 c) (HH (2 * heightGap) (2 * heightGap)) (MM U c (2 * j + 1)) h).trace := by
          rw [hfl j]; exact hx
        exact ((fill_cell (g3 j).1 (mem_cel_ix (hoff hxb))).1 h4).1
      have h5 : (MM U c (2 * j + 1) h).label (ix (off U (MM U c (2 * j + 1) h)) x) = c * heightGap := by
        rcases hlab j _ (ix_spec (hoff hxb)).1 with h6 | h6 | h6
        · exact absurd h6 h3.1
        · exact h6
        · exact absurd h6 h3.2
      refine measure_mono fun z hz => ⟨hoff hz, ?_⟩
      rw [ix_conn (convex_ball x ε).isPreconnected hoff hxb hz]
      exact h5
    have h6 := ge_of_tendsto' hz hle
    exact absurd (Metric.measure_ball_pos volume x hε) (not_lt.2 h6)

/-! ### With the old and with the new text of U6.1a -/

theorem D6_2a_of (h1 : S10.U6_1a) : S10.D6_2a := D6_2a_tv ⟨h1.1, h1.2.1⟩
theorem U6_2a_of (h1 : S10.U6_1a) : S10.U6_2a := U6_2a_tv ⟨h1.1, h1.2.1⟩
theorem D6_2a_new (h1 : S43.U6_1a) : S10.D6_2a := D6_2a_tv ⟨h1.1, h1.2.1⟩
theorem U6_2a_new (h1 : S43.U6_1a) : S10.U6_2a := U6_2a_tv ⟨h1.1, h1.2.1⟩

end CriticalFK.P201

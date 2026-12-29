import CriticalFK.K08Readout
import CriticalFK.S07DefsCanonical

/-! The completed lengths at the critical value, made right continuous. At exceptional times the raw split need not be the value of
the stored path, so the completed lengths are the values of the right continuous path which has the raw splits at almost every time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05

/-- Almost every real time is met arbitrarily soon after `t`. -/
theorem frequently_after {t T : ℝ≥0} (ht : t < T) {P : ℝ → Prop} (h : ∀ᵐ r : ℝ, P r) :
    ∃ᶠ r : ℝ≥0 in 𝓝[>] t, r < T ∧ P r := by
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨u, hu, hUu⟩ := (mem_nhdsGE_iff_exists_Ico_subset' ht).1 (mem_nhdsWithin_of_mem_nhds hU)
  have hm : t < min u T := lt_min hu ht
  have h1 : ∃ x ∈ Ioo (t : ℝ) (min u T : ℝ≥0), P x := by
    by_contra hn
    push Not at hn
    have h0 : 0 < volume (Ioo (t : ℝ) (min u T : ℝ≥0)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.2 (NNReal.coe_lt_coe.2 hm)
    exact h0.ne' (measure_mono_null (fun x hx => hn x hx) (ae_iff.1 h))
  obtain ⟨x, hx, e⟩ := h1
  lift x to ℝ≥0 using t.coe_nonneg.trans hx.1.le
  have a1 : t < x := NNReal.coe_lt_coe.1 hx.1
  have a2 : x < min u T := NNReal.coe_lt_coe.1 hx.2
  exact ⟨x, hUu ⟨a1.le, a2.trans_le (min_le_left _ _)⟩, ⟨a2.trans_le (min_le_right _ _), e⟩, a1⟩

theorem eq_at_of_ae {z w : LengthPath} {t T : ℝ≥0} (ht : t < T)
    (h : ∀ᵐ r : ℝ, (t : ℝ) < r → r < T → z.val r.toNNReal = w.val r.toNNReal) : z.val t = w.val t := by
  refine tendsto_nhds_unique_of_frequently_eq (z.2.isRightContinuous t) (w.2.isRightContinuous t) ?_
  refine ((frequently_after ht h).and_eventually self_mem_nhdsWithin).mono fun r hr => ?_
  have := hr.1.2 (NNReal.coe_lt_coe.2 hr.2) (NNReal.coe_lt_coe.2 hr.1.1)
  rwa [Real.toNNReal_coe] at this

/-- The completed lengths: the value at `t` of a right continuous path which has the raw splits at almost every time just after `t`.
No cadlag property up to the lifetime is built in: it is not the total reader `lengthReadout`. -/
def completedLengths (p : S07.CutSample) (t : ℝ≥0) : ℝ × ℝ :=
  if h : ∃ z : LengthPath, ∃ T : ℝ≥0, t < T ∧ ∀ᵐ r : ℝ, (t : ℝ) < r → r < T →
      z.val r.toNNReal = splitAt 2 p.1 p.2 (completeAt 2 p.1 p.2 r.toNNReal) then h.choose.val t else 0

variable {d : MarkedD} {g : Geometry}

theorem completedLengths_eq {z : LengthPath} {t T : ℝ≥0} (ht : t < T)
    (h : ∀ᵐ r : ℝ, (t : ℝ) < r → r < T → z.val r.toNNReal = splitAt 2 d g (completeAt 2 d g r.toNNReal)) :
    completedLengths (d, g) t = z.val t := by
  have H : ∃ z : LengthPath, ∃ T : ℝ≥0, t < T ∧ ∀ᵐ r : ℝ, (t : ℝ) < r → r < T →
      z.val r.toNNReal = splitAt 2 d g (completeAt 2 d g r.toNNReal) := ⟨z, T, ht, h⟩
  show (if h : _ then _ else _) = _
  rw [dite_eq_left H]
  obtain ⟨T', ht', h'⟩ := H.choose_spec
  refine eq_at_of_ae (lt_min ht ht') ?_
  filter_upwards [h, h'] with r a b hr hrT
  rw [NNReal.coe_min] at hrT
  exact (b hr (hrT.trans_le (min_le_right _ _))).trans (a hr (hrT.trans_le (min_le_left _ _))).symm

theorem regular_ne (h : S07.CornerRegular (S07.branchPath (S07.cutReadout 2 (d, g)))) :
    ∃ t, (pinchRun 2 d g).lengths.val t ≠ 0 := by
  refine ⟨0, fun h0 => ?_⟩
  have h1 : 0 < ((pinchRun 2 d g).lengths.val 0).1 := (h.2.2.2.1 0 (by simpa using h.1)).1
  rw [h0] at h1
  exact lt_irrefl _ h1

/-- A stored path which is not the fallback has the raw splits at almost every time. -/
theorem stored_ae (h : ∃ t, (pinchRun 2 d g).lengths.val t ≠ 0) :
    ∀ᵐ r : ℝ, 0 < r → (r.toNNReal : ℝ≥0∞) < duration 2 d g →
      (pinchRun 2 d g).lengths.val r.toNNReal = splitAt 2 d g (completeAt 2 d g r.toNNReal) := by
  change ∃ t, (lengthReadout 2 d g).val t ≠ 0 at h
  show ∀ᵐ r : ℝ, 0 < r → _ → (lengthReadout 2 d g).val r.toNNReal = _
  rw [lengthReadout_two] at h ⊢
  filter_upwards [K08.pathReadout_ae_of_ne h] with r hr h0 hT
  rw [hr h0]
  exact ite_eq_left hT

theorem before_toNNReal {r : ℝ} {T : ℝ≥0} {τ : ℝ≥0∞} (h : r < T) (hT : (T : ℝ≥0∞) ≤ τ) (h0 : 0 < r) :
    (r.toNNReal : ℝ≥0∞) < τ :=
  (ENNReal.coe_lt_coe.2 ((Real.toNNReal_lt_iff_lt_coe h0.le).2 h)).trans_le hT

/-- **A stored path which is not the fallback consists of the completed lengths**, at every time. -/
theorem stored_lengths (h : ∃ t, (pinchRun 2 d g).lengths.val t ≠ 0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < duration 2 d g) : (pinchRun 2 d g).lengths.val t = completedLengths (d, g) t := by
  obtain ⟨T, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
  refine (completedLengths_eq (z := (pinchRun 2 d g).lengths) (ENNReal.coe_lt_coe.1 h1) ?_).symm
  filter_upwards [stored_ae h] with r hr hr0 hrT
  have h0 : 0 < r := t.coe_nonneg.trans_lt hr0
  exact hr h0 (before_toNNReal hrT h2.le h0)

/-- The same for a regular sample. -/
theorem stored_sample {p : S07.CutSample} (hr : S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p))) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < duration 2 p.1 p.2) : (pinchRun 2 p.1 p.2).lengths.val t = completedLengths p t :=
  stored_lengths (d := p.1) (g := p.2) (regular_ne hr) ht

/-- **The stored path is the killed path of completed lengths**, when this path is càdlàg. -/
theorem stored_of_cadlag
    (hc : IsCadlag fun t : ℝ≥0 => if (t : ℝ≥0∞) < duration 2 d g then completedLengths (d, g) t else 0)
    (hae : ∀ᵐ r : ℝ, 0 < r → (r.toNNReal : ℝ≥0∞) < duration 2 d g →
      completedLengths (d, g) r.toNNReal = splitAt 2 d g (completeAt 2 d g r.toNNReal)) (t : ℝ≥0) :
    (pinchRun 2 d g).lengths.val t = if (t : ℝ≥0∞) < duration 2 d g then completedLengths (d, g) t else 0 := by
  have e : lengthReadout 2 d g =
      ⟨fun t : ℝ≥0 => if (t : ℝ≥0∞) < duration 2 d g then completedLengths (d, g) t else 0, hc⟩ := by
    rw [lengthReadout_two]
    refine pathReadout_of ?_
    filter_upwards [hae] with r hr h0
    show (if _ then _ else _) = rawSplit 2 d g r.toNNReal
    unfold rawSplit
    split_ifs with hT
    · exact hr h0 hT
    · rfl
  exact congrArg (fun z : LengthPath => z.val t) e

#print axioms stored_lengths
#print axioms stored_of_cadlag
end CriticalFK.P471

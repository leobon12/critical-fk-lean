import CriticalFK.P229Able
import CriticalFK.P229Track

/-! P229: the clock of one branch. It is monotone, it takes every value below the duration, and
the raw time of a cut is read from the remaining domains. Deterministic. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S05 S07 S11
open P230 (rawT size posi qT cnt born)

variable {d : MarkedD} {g : Geometry}

theorem Able.lates (A : Able d g) (s : ℝ≥0) : ∃ n ∈ posi d g, s < rawT d g n := A.late d A.marks s

theorem clock_nonneg (A : Able d g) (s : ℝ≥0) : 0 ≤ quantumClock 2 d g s := by
  refine ge_of_tendsto (A.key s) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have : (0 : ℝ) < ε := hε
  unfold cnt; positivity

theorem qT_coe (A : Able d g) (n : ℕ) : (qT d g n : ℝ) = quantumClock 2 d g (rawT d g n) :=
  Real.coe_toNNReal _ (clock_nonneg A _)

theorem qT_pos (A : Able d g) {n : ℕ} (hn : n ∈ posi d g) :
    0 < quantumClock 2 d g (rawT d g n) ∧ (qT d g n : ℝ≥0∞) < duration 2 d g := by
  obtain ⟨a, c, -, -, -, hj, -⟩ := P230.posi_jump A.matched hn
  exact ⟨by rw [← qT_coe A]; exact NNReal.coe_pos.2 hj.1, hj.2.1⟩

/-- The windows are finite for small sizes. -/
theorem windows (A : Able d g) (s : ℝ≥0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    {n | n ∈ born (posi d g) (rawT d g) s ∧ size d g n ∈ Ioc ε (2 * ε)}.Finite := by
  obtain ⟨n, hn, h⟩ := A.lates s
  refine (P230.finite_of_tendsto (qT_pos A hn).1 (A.key _)).mono fun ε hε =>
    hε.subset fun m hm => ⟨P230.born_mono h.le hm.1, hm.2⟩

theorem clock_mono (A : Able d g) : Monotone (quantumClock 2 d g) := by
  intro s t h
  refine le_of_tendsto_of_tendsto (A.key s) (A.key t) ?_
  filter_upwards [windows A t, self_mem_nhdsWithin] with ε h1 hε
  have : (0 : ℝ) < ε := hε
  exact mul_le_mul_of_nonneg_left (P230.cnt_le (P230.born_mono h) h1) (by positivity)

theorem clock_lt (A : Able d g) (s : ℝ≥0) :
    ((quantumClock 2 d g s).toNNReal : ℝ≥0∞) < duration 2 d g := by
  obtain ⟨n, hn, h⟩ := A.lates s
  exact (ENNReal.coe_le_coe.2 (Real.toNNReal_le_toNNReal (clock_mono A h.le))).trans_lt (qT_pos A hn).2

/-- There are cuts in every interval of quantum times. -/
theorem between (A : Able d g) {α β : ℝ≥0} (h : α < β) (hβ : (β : ℝ≥0∞) < duration 2 d g) :
    ∃ n ∈ posi d g, qT d g n ∈ Ioc α β := by
  have hpos : (0 : ℝ) < ((β - α : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (tsub_pos_of_lt h)
  obtain ⟨δ, hδ, k⟩ := A.uniform β hβ ∅ _ hpos
  have h4 := (k (δ / 2) ⟨by positivity, by linarith⟩ α ⟨zero_le, h.le⟩ β ⟨h.le, le_rfl⟩).1 .left
  have h5 : positiveJumpCount (branchPath (cutReadout 2 (d, g))) .left α β (δ / 2) ∅ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_sub, abs_neg, abs_of_pos hpos] at h4
    exact lt_irrefl _ h4
  obtain ⟨u, hu, hu1, hu2, -⟩ := nonempty_of_ncard_ne_zero (Nat.cast_ne_zero.1 h5)
  have h6 : 0 < sideJump (branchPath (cutReadout 2 (d, g))) .left u := lt_trans (by positivity) hu2
  obtain ⟨n, hn, hq, -⟩ := P230.jump_posi A.matched ⟨zero_le.trans_lt hu.1, hu1, h6.ne'⟩ h6
  exact ⟨n, hn, hq ▸ hu⟩

theorem complete_ne {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    {s : ℝ≥0 | (t : ℝ) < quantumClock 2 d g s}.Nonempty := by
  obtain ⟨u, hu⟩ := lt_iSup_iff.1 ht
  rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hu
  exact ⟨u, Real.lt_toNNReal_iff_coe_lt.1 hu⟩

theorem lt_clock (A : Able d g) {t r : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g)
    (h : completeAt 2 d g t < r) : (t : ℝ) < quantumClock 2 d g r := by
  obtain ⟨s, hs, hsr⟩ := (csInf_lt_iff (OrderBot.bddBelow _) (complete_ne ht)).1 h
  exact lt_of_lt_of_le hs (clock_mono A hsr.le)

theorem complete_le {t r : ℝ≥0} (h : (t : ℝ) < quantumClock 2 d g r) : completeAt 2 d g t ≤ r :=
  csInf_le (OrderBot.bddBelow _) h

/-- **The clock takes every value.** -/
theorem clock_complete (A : Able d g) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    quantumClock 2 d g (completeAt 2 d g t) = t := by
  set x := completeAt 2 d g t with hx
  have e : ((quantumClock 2 d g x).toNNReal : ℝ) = quantumClock 2 d g x :=
    Real.coe_toNNReal _ (clock_nonneg A _)
  rcases lt_trichotomy (quantumClock 2 d g x) t with h | h | h
  · exfalso
    obtain ⟨n, hn, h1, h2⟩ := between A (α := (quantumClock 2 d g x).toNNReal) (β := t)
      (NNReal.coe_lt_coe.1 (by rw [e]; exact h)) ht
    have h1' : quantumClock 2 d g x < quantumClock 2 d g (rawT d g n) := by
      rw [← e, ← qT_coe A]; exact NNReal.coe_lt_coe.2 h1
    have h2' : quantumClock 2 d g (rawT d g n) ≤ t := by
      rw [← qT_coe A]; exact NNReal.coe_le_coe.2 h2
    rcases le_or_gt (rawT d g n) x with h3 | h3
    · exact absurd (clock_mono A h3) (not_le.2 h1')
    · exact absurd (lt_clock A ht h3) (not_lt.2 h2')
  · exact h
  · exfalso
    obtain ⟨β, h1, h2⟩ := exists_between (show t < (quantumClock 2 d g x).toNNReal from
      NNReal.coe_lt_coe.1 (by rw [e]; exact h))
    obtain ⟨n, hn, h3, h4⟩ := between A h1 ((ENNReal.coe_lt_coe.2 h2).trans (clock_lt A x))
    have h3' : (t : ℝ) < quantumClock 2 d g (rawT d g n) := by
      rw [← qT_coe A]; exact NNReal.coe_lt_coe.2 h3
    have h4' : quantumClock 2 d g (rawT d g n) < quantumClock 2 d g x := by
      rw [← e, ← qT_coe A]; exact NNReal.coe_lt_coe.2 (h4.trans_lt h2)
    exact absurd (clock_mono A (complete_le h3')) (not_le.2 h4')

theorem le_complete (A : Able d g) {r t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g)
    (h : quantumClock 2 d g r ≤ t) : r ≤ completeAt 2 d g t :=
  le_csInf (complete_ne ht) fun s hs => by
    by_contra hn
    exact absurd (clock_mono A (not_le.1 hn).le) (not_le.2 (lt_of_le_of_lt h hs))

/-! ### The raw time of a cut -/

theorem born_iff {q : ℂ} (h : P100.Cuts d g q) (hd : P112.Marks d) (hg : P106.Gen g) (s : ℝ≥0) :
    (birthTime d g q).toNNReal ≤ s ↔ Disjoint (bornRegion d g q) (targetComponent d g s) := by
  have F : P100.Fair g := ⟨hg.tame, hg.full0⟩
  constructor
  · intro hs
    have H := h.cut hd F
    refine Disjoint.mono_right (target_anti hd hg hs) ?_
    obtain ⟨u, hu, e1⟩ := H.hU
    obtain ⟨v, hv, e2⟩ := H.hT
    have hne := H.ne
    rw [e1, e2] at hne ⊢
    exact disjoint_left.2 fun z h1 h2 => hne
      ((connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm)
  · intro hs
    by_contra hn
    have h1 := h.early hd F (not_le.1 hn)
    exact disjoint_left.1 hs h.2.2.1 (h1 h.2.2.1)

end CriticalFK.P229

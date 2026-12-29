import CriticalFK.P187Walk
import CriticalFK.P187Contour
import CriticalFK.P33LLT

/-! Limits along one ultrafilter. The clock of a state is its time read in the
limiting path; a state with clock `→ t` is a post state (`t ≤ clock`) or a pre state. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165
abbrev cs := S08.continuumSide

/-- Real time of a state. -/
def tm (P : ℝ) (i : ℕ) : ℝ≥0 := i * Real.toNNReal (1 / F05.peelingTime P)
def clock (l : ℝ≥0 ≃o ℝ≥0) (P : ℝ) (i : ℕ) : ℝ≥0 := l.symm (tm P i)
/-- Scaled side length. -/
def sd (P : ℝ) (b : SideLengths) (w : PeelingSequence) (a : F14.Side) (i : ℕ) : ℝ :=
  (ht b w a i : ℝ) / P

lemma mesh_pos' {P : ℝ} (hP : 1 < P) : 0 < Real.toNNReal (1 / F05.peelingTime P) :=
  Real.toNNReal_pos.mpr (one_div_pos.mpr (time_pos hP))

lemma coe_tm {P : ℝ} (hP : 1 < P) (i : ℕ) : (tm P i : ℝ) = i / F05.peelingTime P := by
  rw [tm, NNReal.coe_mul, Real.coe_toNNReal _ (one_div_pos.mpr (time_pos hP)).le]
  simp [div_eq_mul_inv]

lemma count_tm {P : ℝ} (hP : 1 < P) (i : ℕ) : count P (tm P i) = i := by
  rw [count, tm, mul_div_cancel_right₀ _ (mesh_pos' hP).ne', Nat.floor_natCast]

lemma le_count {P : ℝ} (hP : 1 < P) {i : ℕ} {t : ℝ≥0} : i ≤ count P t ↔ tm P i ≤ t := by
  rw [count, Nat.le_floor_iff zero_le, le_div_iff₀ (mesh_pos' hP), tm]

lemma tm_mono {P : ℝ} : Monotone (tm P) := fun i j h =>
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) zero_le

lemma clock_mono {l : ℝ≥0 ≃o ℝ≥0} {P : ℝ} : Monotone (clock l P) := fun _ _ h =>
  l.symm.monotone (tm_mono h)

lemma sd_eq {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : PeelingSequence) (a : F14.Side)
    (t : ℝ≥0) : S07.coordinate (cs a) (vectorEval (sequencePath P b w) t) =
      sd P b w a (count P t) := by
  rw [path_eval hP]; simp [sd, ht]

/-- Limits of one side at a copy. -/
lemma side_limit (v : S07.CornerPath) (a : S07.Side) {U : Ultrafilter ℕ} {s : ℕ → ℝ≥0} {t : ℝ≥0}
    {p : Bool} (h : Tendsto s U (𝓝 t))
    (hp : (p = true ∧ ∀ᶠ n in U, t ≤ s n) ∨ (p = false ∧ ∀ᶠ n in U, s n < t)) :
    Tendsto (fun n => S07.sidePath v a (s n)) U (𝓝 (stateHeight v a t p)) := by
  rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · have h1 : ContinuousWithinAt (S07.sidePath v a) (Ici t) t := by
      have h2 : ContinuousWithinAt v.2.val (Ici t) t :=
        continuousWithinAt_Ioi_iff_Ici.1 (v.2.2.isRightContinuous t)
      cases a
      · exact continuous_fst.continuousAt.comp_continuousWithinAt h2
      · exact continuous_snd.continuousAt.comp_continuousWithinAt h2
    simpa [stateHeight, Function.comp_def] using
      h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h, hp⟩)
  · simpa [stateHeight, Function.comp_def] using
      (P183.tendsto_sideLeft v a t).comp (tendsto_nhdsWithin_iff.2 ⟨h, hp⟩)

lemma exists_copy {U : Ultrafilter ℕ} {s : ℕ → ℝ≥0} {t : ℝ≥0} : ∃ p : Bool,
    (p = true ∧ ∀ᶠ n in U, t ≤ s n) ∨ (p = false ∧ ∀ᶠ n in U, s n < t) := by
  by_cases h : ∀ᶠ n in U, t ≤ s n
  · exact ⟨true, Or.inl ⟨rfl, h⟩⟩
  · exact ⟨false, Or.inr ⟨rfl, by simpa using Ultrafilter.eventually_not.2 h⟩⟩

lemma exists_limit {U : Ultrafilter ℕ} {s : ℕ → ℝ≥0} {H : ℝ≥0} (h : ∀ᶠ n in U, s n ≤ H) :
    ∃ t ≤ H, Tendsto s U (𝓝 t) := by
  obtain ⟨t, ht, hU⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := H)).ultrafilter_le_nhds (U.map s)
    (by
      simp only [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      filter_upwards [h] with n hn using ⟨zero_le, hn⟩)
  exact ⟨t, ht.2, hU⟩

/-- The path data up to a horizon before the lifetime. -/
structure Frame (U : Ultrafilter ℕ) (P : ℕ → ℝ) (b : ℕ → SideLengths) (w : ℕ → PeelingSequence)
    (v : S07.CornerPath) (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0) : Prop where
  reg : S07.CornerRegular v
  one : ∀ n, 1 < P n
  lim : Tendsto P U atTop
  life : (H : ℝ≥0∞) < v.1
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, (∀ t ≤ H, |(l n t : ℝ) - t| < ε) ∧
    ∀ t ≤ H, dist (vectorEval (sequencePath (P n) (b n) (w n)) (l n t)) (v.2.val t) < ε

variable {U : Ultrafilter ℕ} {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence}
  {v : S07.CornerPath} {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0}

/-- States whose clock tends to the copy `p` of `t`. -/
def At (U : Ultrafilter ℕ) (P : ℕ → ℝ) (H : ℝ≥0) (l : ℕ → ℝ≥0 ≃o ℝ≥0)
    (i : ℕ → ℕ) (t : ℝ≥0) (p : Bool) : Prop :=
  t < H ∧ Tendsto (fun n => clock (l n) (P n) (i n)) U (𝓝 t) ∧
  ((p = true ∧ ∀ᶠ n in U, t ≤ clock (l n) (P n) (i n)) ∨
    (p = false ∧ ∀ᶠ n in U, clock (l n) (P n) (i n) < t))

lemma At.pos {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool} (h : At U P H l i t p) : p = false → 0 < t := by
  rintro rfl
  rcases h.2.2 with ⟨h, _⟩ | ⟨_, h⟩
  · cases h
  · obtain ⟨n, hn⟩ := h.exists
    exact zero_le.trans_lt hn

lemma At.unique {i : ℕ → ℕ} {t s : ℝ≥0} {p q : Bool} (h : At U P H l i t p)
    (h' : At U P H l i s q) : t = s ∧ p = q := by
  obtain rfl := tendsto_nhds_unique h.2.1 h'.2.1
  refine ⟨rfl, ?_⟩
  rcases h.2.2 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h'.2.2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
    first
    | rfl
    | (obtain ⟨n, h3, h4⟩ := (h1.and h2).exists
       first | exact absurd h4 (not_lt.2 h3) | exact absurd h3 (not_lt.2 h4))

namespace Frame

lemma value (F : Frame U P b w v H l) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in U, ∀ s ≤ H, ∀ a,
    |sd (P n) (b n) (w n) a (count (P n) (l n s)) - S07.sidePath v (cs a) s| < ε := by
  filter_upwards [F.near ε hε] with n hn s hs a
  rw [← sd_eq (F.one n)]
  exact (side_le_dist _ _ _).trans_lt (hn.2 s hs)

lemma state_value (F : Frame U P b w v H l) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in U, ∀ i,
    clock (l n) (P n) i ≤ H → ∀ a,
    |sd (P n) (b n) (w n) a i - S07.sidePath v (cs a) (clock (l n) (P n) i)| < ε := by
  filter_upwards [F.value hε] with n hn i hi a
  have := hn _ hi a
  rwa [clock, OrderIso.apply_symm_apply, count_tm (F.one n)] at this

lemma at_limit (F : Frame U P b w v H l) {i : ℕ → ℕ} {t : ℝ≥0} {p : Bool}
    (h : At U P H l i t p) (a : F14.Side) :
    Tendsto (fun n => sd (P n) (b n) (w n) a (i n)) U (𝓝 (stateHeight v (cs a) t p)) := by
  have h1 := side_limit v (cs a) h.2.1 h.2.2
  rw [Metric.tendsto_nhds] at h1 ⊢
  intro ε hε
  filter_upwards [h1 (ε / 2) (half_pos hε), F.state_value (half_pos hε),
    h.2.1.eventually (gt_mem_nhds h.1)] with n h1 h2 h3
  have h4 := h2 (i n) h3.le a
  rw [Real.dist_eq] at h1 ⊢
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

/-- The clock and the time of a state have the same limit. -/
lemma time_limit (F : Frame U P b w v H l) {i : ℕ → ℕ} {t : ℝ≥0} (ht : t < H) :
    Tendsto (fun n => clock (l n) (P n) (i n)) U (𝓝 t) ↔
      Tendsto (fun n => (i n : ℝ) / F05.peelingTime (P n)) U (𝓝 (t : ℝ)) := by
  have key : ∀ ε > 0, ∀ᶠ n in U, clock (l n) (P n) (i n) ≤ H →
      |(i n : ℝ) / F05.peelingTime (P n) - clock (l n) (P n) (i n)| < ε := fun ε hε => by
    filter_upwards [F.near ε hε] with n hn h
    have := hn.1 _ h
    rwa [clock, OrderIso.apply_symm_apply, coe_tm (F.one n), ← clock] at this
  constructor
  · intro h
    have h' : Tendsto (fun n => (clock (l n) (P n) (i n) : ℝ)) U (𝓝 (t : ℝ)) :=
      NNReal.tendsto_coe.2 h
    rw [Metric.tendsto_nhds] at h' ⊢
    intro ε hε
    filter_upwards [h' (ε / 2) (half_pos hε), key (ε / 2) (half_pos hε),
      h.eventually (gt_mem_nhds ht)] with n h1 h2 h3
    have := h2 h3.le
    rw [Real.dist_eq] at h1 ⊢
    exact (abs_sub_le _ _ _).trans_lt (by linarith)
  · intro h
    refine NNReal.tendsto_coe.1 ?_
    obtain ⟨H', h1, h2⟩ := exists_between ht
    have hle : ∀ᶠ n in U, clock (l n) (P n) (i n) ≤ H := by
      filter_upwards [h.eventually (gt_mem_nhds (NNReal.coe_lt_coe.2 h1)),
        F.near ((H : ℝ) - H') (sub_pos.2 (NNReal.coe_lt_coe.2 h2))] with n h3 h4
      have h5 := (abs_lt.1 (h4.1 H le_rfl)).1
      rw [clock, OrderIso.symm_apply_le, ← NNReal.coe_le_coe, coe_tm (F.one n)]
      linarith
    rw [Metric.tendsto_nhds] at h ⊢
    intro ε hε
    filter_upwards [h (ε / 2) (half_pos hε), key (ε / 2) (half_pos hε), hle] with n h1 h2 h3
    have h4 := h2 h3
    rw [abs_sub_comm] at h4
    rw [Real.dist_eq] at h1 ⊢
    exact (abs_sub_le _ _ _).trans_lt (by linarith)

lemma exists_at (F : Frame U P b w v H l) {i : ℕ → ℕ} {t : ℝ≥0} (ht : t < H)
    (h : Tendsto (fun n => (i n : ℝ) / F05.peelingTime (P n)) U (𝓝 (t : ℝ))) :
    ∃ p, At U P H l i t p := by
  obtain ⟨p, hp⟩ := exists_copy (U := U) (s := fun n => clock (l n) (P n) (i n)) (t := t)
  exact ⟨p, ht, (F.time_limit ht).2 h, hp⟩

end Frame

lemma at_before {i j : ℕ → ℕ} {t s : ℝ≥0} {p q : Bool} (h : At U P H l i t p)
    (h' : At U P H l j s q) (hij : ∀ᶠ n in U, i n ≤ j n) : Before t p s q := by
  rcases lt_or_eq_of_le (le_of_tendsto_of_tendsto h.2.1 h'.2.1
    (hij.mono fun n hn => clock_mono hn)) with h1 | rfl
  · exact Or.inl h1
  refine Or.inr ⟨rfl, ?_⟩
  rintro rfl
  rcases h.2.2 with ⟨_, h1⟩ | ⟨h1, _⟩
  · rcases h'.2.2 with ⟨h2, _⟩ | ⟨_, h2⟩
    · exact h2
    · obtain ⟨n, h3, h4, h5⟩ := (hij.and (h1.and h2)).exists
      exact absurd (h4.trans (clock_mono h3)) (not_le.2 h5)
  · cases h1

/-- An earlier state has a limiting copy. -/
lemma exists_at_le {i j : ℕ → ℕ} {s : ℝ≥0} {q : Bool}
    (h' : At U P H l j s q) (hij : ∀ᶠ n in U, i n ≤ j n) :
    ∃ t p, At U P H l i t p ∧ Before t p s q := by
  obtain ⟨H', h1, h2⟩ := exists_between h'.1
  obtain ⟨t, ht, hl⟩ := exists_limit (U := U) (s := fun n => clock (l n) (P n) (i n)) (H := H') (by
    filter_upwards [hij, h'.2.1.eventually (gt_mem_nhds h1)] with n h3 h4
    exact (clock_mono h3).trans h4.le)
  obtain ⟨p, hp⟩ := exists_copy (U := U) (s := fun n => clock (l n) (P n) (i n)) (t := t)
  have hA : At U P H l i t p := ⟨ht.trans_lt h2, hl, hp⟩
  exact ⟨t, p, hA, at_before hA h' hij⟩

end CriticalFK.P187

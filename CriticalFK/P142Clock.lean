import CriticalFK.S07DefsPresentations
import Mathlib.Analysis.Normed.Group.Tannery

/-! The expanded clock of a contour, for abstract jump times `s n` and
nonnegative summable durations `w n`. -/
noncomputable section
open Set Filter Topology
open scoped NNReal Classical
namespace CriticalFK.P142

variable {w : ℕ → ℝ} {s : ℕ → ℝ≥0}

/-- Expanded time just before the possible jump at `t`. -/
def B (w : ℕ → ℝ) (s : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ := 1 + t + ∑' n, if s n < t then w n else 0
/-- Expanded time after the possible jump at `t`. -/
def A (w : ℕ → ℝ) (s : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ := 1 + t + ∑' n, if s n ≤ t then w n else 0

lemma summable_ite (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (p : ℕ → Prop) [DecidablePred p] :
    Summable fun n => if p n then w n else 0 :=
  hs.of_nonneg_of_le (fun n => by split_ifs <;> simp [h0]) (fun n => by split_ifs <;> simp [h0])

lemma tsum_ite_mono (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ n, p n → q n) :
    (∑' n, if p n then w n else 0) ≤ ∑' n, if q n then w n else 0 :=
  (summable_ite h0 hs p).tsum_le_tsum (fun n => by
    by_cases hp : p n
    · simp [hp, h n hp]
    · simp only [hp, ite_false]; split_ifs <;> simp [h0]) (summable_ite h0 hs q)

lemma tsum_ite_nonneg (h0 : ∀ n, 0 ≤ w n) (p : ℕ → Prop) [DecidablePred p] : 0 ≤ ∑' n, if p n then w n else 0 :=
  tsum_nonneg fun n => by split_ifs <;> simp [h0]

lemma B_le_A (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (t : ℝ≥0) : B w s t ≤ A w s t :=
  add_le_add_right (tsum_ite_mono h0 hs fun _ h => le_of_lt h) _

lemma A_add_le_B (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) {t t' : ℝ≥0} (h : t < t') :
    A w s t + ((t' : ℝ) - t) ≤ B w s t' := by
  have := tsum_ite_mono h0 hs (p := fun n => s n ≤ t) (q := fun n => s n < t') fun n hn => hn.trans_lt h
  unfold A B
  linarith

lemma A_lt_B (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) {t t' : ℝ≥0} (h : t < t') :
    A w s t < B w s t' := by
  have := A_add_le_B (s := s) h0 hs h
  have h' : (t : ℝ) < t' := NNReal.coe_lt_coe.2 h
  linarith

lemma A_strictMono (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) : StrictMono (A w s) :=
  fun _ _ h => (A_lt_B h0 hs h).trans_le (B_le_A h0 hs _)

lemma one_add_le_A (h0 : ∀ n, 0 ≤ w n) (t : ℝ≥0) : 1 + (t : ℝ) ≤ A w s t := by
  have := tsum_ite_nonneg h0 fun n => s n ≤ t
  unfold A; linarith

lemma one_add_le_B (h0 : ∀ n, 0 ≤ w n) (t : ℝ≥0) : 1 + (t : ℝ) ≤ B w s t := by
  have := tsum_ite_nonneg h0 fun n => s n < t
  unfold B; linarith

lemma B_zero : B w s 0 = 1 := by simp [B]

lemma A_zero (h : ∀ n, w n = 0 ∨ 0 < s n) : A w s 0 = 1 := by
  have : (fun n => if s n ≤ 0 then w n else 0) = fun _ => (0 : ℝ) := by
    funext n
    rcases h n with h | h
    · simp [h]
    · simp [h.ne']
  simp only [A, this]; simp

/-- Before and after agree exactly where no positive duration is inserted. -/
lemma A_eq_B_add (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (t : ℝ≥0) :
    A w s t = B w s t + ∑' n, if s n = t then w n else 0 := by
  have h : ∀ n, (if s n ≤ t then w n else 0) =
      (if s n < t then w n else 0) + if s n = t then w n else 0 := by
    intro n
    rcases lt_trichotomy (s n) t with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.not_ge, h.not_gt, h.ne']
  unfold A B
  rw [tsum_congr h, (summable_ite h0 hs _).tsum_add (summable_ite h0 hs _)]
  ring

lemma B_lt_A_iff (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (t : ℝ≥0) :
    B w s t < A w s t ↔ ∃ n, s n = t ∧ 0 < w n := by
  rw [A_eq_B_add h0 hs, lt_add_iff_pos_right]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : (fun n => if s n = t then w n else 0) = fun _ => (0 : ℝ) := by
      funext n
      split_ifs with hn
      · exact le_antisymm (hc n hn) (h0 n)
      · rfl
    rw [this] at h; simp at h
  · rintro ⟨n, hn, hw⟩
    exact (summable_ite h0 hs (fun n => s n = t)).tsum_pos
      (fun k => by split_ifs <;> simp [h0]) n (by simp [hn, hw])

lemma tendsto_A_right (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (t : ℝ≥0) :
    Tendsto (A w s) (𝓝[>] t) (𝓝 (A w s t)) := by
  refine Tendsto.add (((NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds).const_add 1) ?_
  refine tendsto_tsum_of_dominated_convergence hs (fun n => ?_)
    (.of_forall fun r n => by split_ifs <;> simp [abs_of_nonneg, h0])
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt (s n) t with h | h
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp [h, h.trans (le_of_lt hr)]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr
    simp [h.not_ge, (show r < s n from hr).not_ge]

lemma tendsto_A_left (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (t : ℝ≥0) :
    Tendsto (A w s) (𝓝[<] t) (𝓝 (B w s t)) := by
  refine Tendsto.add (((NNReal.continuous_coe.tendsto t).mono_left nhdsWithin_le_nhds).const_add 1) ?_
  refine tendsto_tsum_of_dominated_convergence hs (fun n => ?_)
    (.of_forall fun r n => by split_ifs <;> simp [abs_of_nonneg, h0])
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge (s n) t with h | h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with r hr
    simp [h, (show s n < r from hr).le]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simp [h.not_gt, ((show r < t from hr).trans_le h).not_ge]

/-- The times whose expanded clock has passed `u`. -/
def times (w : ℕ → ℝ) (s : ℕ → ℝ≥0) (u : ℝ) : Set ℝ≥0 := {t | u ≤ A w s t}

lemma times_nonempty (h0 : ∀ n, 0 ≤ w n) (u : ℝ) : (times w s u).Nonempty := by
  refine ⟨u.toNNReal, ?_⟩
  have := one_add_le_A (s := s) h0 u.toNNReal
  have h2 := Real.le_coe_toNNReal u
  show u ≤ _
  linarith

lemma sInf_mem_times (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (u : ℝ) : sInf (times w s u) ∈ times w s u := by
  by_contra hc
  have h1 : A w s (sInf (times w s u)) < u := not_le.1 hc
  have h2 := (tendsto_A_right (s := s) h0 hs _).eventually_lt_const h1
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt (times_nonempty h0 u) hb
  rcases (csInf_le (OrderBot.bddBelow _) ht).eq_or_lt with h | h
  · exact hc (h ▸ ht)
  · exact absurd (show A w s t < u from hb' ⟨h, htb⟩) (not_lt.2 ht)

lemma sInf_times_le (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) (u : ℝ) (t : ℝ≥0) :
    sInf (times w s u) ≤ t ↔ u ≤ A w s t :=
  ⟨fun h => le_trans (sInf_mem_times h0 hs u) ((A_strictMono h0 hs).monotone h),
    fun h => csInf_le (OrderBot.bddBelow _) h⟩

lemma B_sInf_le (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) {u : ℝ} (hu : 1 ≤ u) :
    B w s (sInf (times w s u)) ≤ u := by
  set t := sInf (times w s u) with ht
  rcases eq_or_ne t 0 with h | h
  · rw [h, B_zero]; exact hu
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h⟩
    refine le_of_tendsto (tendsto_A_left h0 hs t) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    by_contra hc
    exact absurd ((sInf_times_le h0 hs u r).2 (not_le.1 hc).le) (not_le.2 hr)

/-- The time at which the clock shows `u` is unique. -/
lemma time_unique (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) {u : ℝ} {t t' : ℝ≥0}
    (h1 : B w s t ≤ u) (h2 : u ≤ A w s t) (h1' : B w s t' ≤ u) (h2' : u ≤ A w s t') : t = t' := by
  rcases lt_trichotomy t t' with h | h | h
  · linarith [A_lt_B (s := s) h0 hs h]
  · exact h
  · linarith [A_lt_B (s := s) h0 hs h]

/-- All durations are inserted before the time `T`. -/
lemma B_end (h : ∀ n, w n = 0 ∨ s n < T) : B w s T = 1 + T + ∑' n, w n := by
  unfold B; congr 1; refine tsum_congr fun n => ?_
  rcases h n with h | h <;> simp [h]

lemma A_end (h : ∀ n, w n = 0 ∨ s n < T) : A w s T = 1 + T + ∑' n, w n := by
  unfold A; congr 1; refine tsum_congr fun n => ?_
  rcases h n with h | h
  · simp [h]
  · simp [h.le]

/-- Every point between one and the end is on the completed graph. -/
lemma exists_param (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) {T : ℝ≥0}
    {u : ℝ} (hu : 1 ≤ u) (hu' : u ≤ B w s T) :
    ∃ t ≤ T, B w s t ≤ u ∧ u ≤ A w s t :=
  ⟨sInf (times w s u), (sInf_times_le h0 hs u T).2 (hu'.trans (B_le_A h0 hs T)),
    B_sInf_le h0 hs hu, sInf_mem_times h0 hs u⟩

lemma exists_ratio {a b u : ℝ} (h1 : a ≤ u) (h2 : u ≤ b) :
    ∃ r ∈ Icc (0 : ℝ) 1, u = (1 - r) * a + r * b := by
  rcases (h1.trans h2).eq_or_lt with h | h
  · exact ⟨0, by simp, by linarith⟩
  · refine ⟨(u - a) / (b - a), ⟨by apply div_nonneg <;> linarith, (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
    field_simp [(sub_pos.2 h).ne']
    ring

lemma ratio_mem {a b r : ℝ} (h : a ≤ b) (hr : r ∈ Icc (0 : ℝ) 1) :
    a ≤ (1 - r) * a + r * b ∧ (1 - r) * a + r * b ≤ b := by
  constructor <;> nlinarith [hr.1, hr.2, mul_nonneg hr.1 (sub_nonneg.2 h),
    mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h)]

end CriticalFK.P142

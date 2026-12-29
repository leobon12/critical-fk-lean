import CriticalFK.P593Clock

/-! P593: cuts of a ring. The slices of one ring tile it; a cut at a mark u stands at the slot ⌊L u⌋. In the limit the slices tile [0,1], each
slice begins at 0 or where a fixed other one ends, and the length of a slice is its axis. So two runs with equal axes have equal cuts. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P593
open I01 S08 P1153 P1163 P560 P1695

/-- The two cuts of a slice; a whole ring is cut at 0 and 1. -/
def leftCut : MosaicRequest → MosaicTime
  | .chunk _ _ y _ | .central y _ => y
  | _ => .start
def rightCut : MosaicRequest → MosaicTime
  | .chunk _ _ _ z | .central _ z => z
  | _ => .stop
def lc (q : MosaicRequests) (i : ℕ) : MosaicTime := (q[i]?.map leftCut).getD .start
def rc (q : MosaicRequests) (i : ℕ) : MosaicTime := (q[i]?.map rightCut).getD .stop

def Ok : MosaicTime → Prop
  | .mark lo hi _ => lo < hi
  | .start | .stop => True
  | _ => False

/-- One finite ring of length L with the slices R. -/
def Sliced (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (R : Finset ℕ) (L : ℕ) : Prop :=
  ∀ i ∈ R, Ok (lc q i) ∧ Ok (rc q i) ∧ 0 ≤ mosaicTime m (lc q i) ∧ mosaicTime m (rc q i) ≤ 1 ∧
    ⌊(L : ℝ) * mosaicTime m (lc q i)⌋₊ < ⌊(L : ℝ) * mosaicTime m (rc q i)⌋₊ ∧
    P865.outerAt x P m q i = (⌊(L : ℝ) * mosaicTime m (rc q i)⌋₊ : ℤ) - ⌊(L : ℝ) * mosaicTime m (lc q i)⌋₊ ∧
    (0 < ⌊(L : ℝ) * mosaicTime m (lc q i)⌋₊ → ∃ j ∈ R, ⌊(L : ℝ) * mosaicTime m (rc q j)⌋₊ = ⌊(L : ℝ) * mosaicTime m (lc q i)⌋₊)

/-- A sequence of rings with marks which tend to u. -/
structure Rings (x : ℕ → PalmSample) (P : ℕ → ℝ) (m : ℕ → MosaicMarks) (t : S12.PrimaryInput) (u : MosaicMarks) (q : MosaicRequests)
    (R : Finset ℕ) (L : ℕ → ℕ) (Λ : ℝ) (ax : ℕ → ℝ) : Prop where
  sliced : ∀ᶠ n in atTop, Sliced (x n) (P n) (m n) q R (L n)
  marks : Tendsto (fun n => (m n).1) atTop (𝓝 u.1)
  tame : Tame t u
  scale : Tendsto P atTop atTop
  pos : 0 < Λ
  size : Tendsto (fun n => (L n : ℝ) / P n) atTop (𝓝 Λ)
  axis : ∀ i ∈ R, Tendsto (fun n => (P865.outerAt (x n) (P n) (m n) q i : ℝ) / P n) atTop (𝓝 (ax i))

variable {x x' : ℕ → PalmSample} {P P' : ℕ → ℝ} {m m' : ℕ → MosaicMarks} {t t' : S12.PrimaryInput} {u u' : MosaicMarks} {q : MosaicRequests}
  {R : Finset ℕ} {L L' : ℕ → ℕ} {Λ : ℝ} {ax : ℕ → ℝ}

theorem Rings.long (A : Rings x P m t u q R L Λ ax) : Tendsto (fun n => (L n : ℝ)) atTop atTop := by
  refine (A.size.pos_mul_atTop A.pos A.scale).congr' ?_
  filter_upwards [A.scale.eventually_gt_atTop 0] with n hn using div_mul_cancel₀ _ hn.ne'

/-- Values of two legal cuts are equal only for equal cuts. -/
theorem Rings.apart (A : Rings x P m t u q R L Λ ax) {y z : MosaicTime} (hy : Ok y) (hz : Ok z) (h : mosaicTime u y = mosaicTime u z) : y = z := by
  cases y with
  | beforeJump | afterJump => cases hy
  | start => cases z with
    | beforeJump | afterJump => cases hz
    | start => rfl
    | stop => simp [mosaicTime] at h
    | mark lo hi k => exact absurd h.symm (A.tame.inner lo hi k hz).1
  | stop => cases z with
    | beforeJump | afterJump => cases hz
    | stop => rfl
    | start => simp [mosaicTime] at h
    | mark lo hi k => exact absurd h.symm (A.tame.inner lo hi k hz).2
  | mark lo hi k => cases z with
    | beforeJump | afterJump => cases hz
    | start => exact absurd h (A.tame.inner lo hi k hy).1
    | stop => exact absurd h (A.tame.inner lo hi k hy).2
    | mark lo' hi' k' => obtain ⟨rfl, rfl, rfl⟩ := A.tame.apart _ _ _ _ _ _ hy hz h; rfl

theorem Rings.floor (A : Rings x P m t u q R L Λ ax) (y : MosaicTime) (h0 : ∀ᶠ n in atTop, 0 ≤ mosaicTime (m n) y) :
    Tendsto (fun n => (⌊(L n : ℝ) * mosaicTime (m n) y⌋₊ : ℝ) / P n) atTop (𝓝 (Λ * mosaicTime u y)) := by
  have h1 : Tendsto (fun n => (L n : ℝ) / P n * mosaicTime (m n) y) atTop (𝓝 (Λ * mosaicTime u y)) := A.size.mul (time_lim A.marks y)
  have h2 : Tendsto (fun n => 1 / P n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop A.scale
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h1.sub h2) h1 ?_ ?_
  · filter_upwards [A.scale.eventually_gt_atTop 0] with n hn
    rw [div_mul_eq_mul_div, ← one_div, ← sub_div, div_le_div_iff_of_pos_right hn]
    linarith [Nat.lt_floor_add_one ((L n : ℝ) * mosaicTime (m n) y)]
  · filter_upwards [A.scale.eventually_gt_atTop 0, h0] with n hn h3
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) h3)

/-- The limit of one ring. -/
theorem Rings.limit (A : Rings x P m t u q R L Λ ax) {i : ℕ} (hi : i ∈ R) :
    mosaicTime u (lc q i) < mosaicTime u (rc q i) ∧ Λ * (mosaicTime u (rc q i) - mosaicTime u (lc q i)) = ax i ∧
      (lc q i = .start ∨ ∃ j ∈ R, rc q j = lc q i) := by
  have hs := A.sliced.mono fun n h => h i hi
  obtain ⟨n₀, k1, k2, -⟩ := hs.exists
  have order : ∀ᶠ n in atTop, mosaicTime (m n) (lc q i) < mosaicTime (m n) (rc q i) := by
    filter_upwards [hs] with n hn
    by_contra hc
    exact absurd hn.2.2.2.2.1 (not_lt.2 (Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hc) (Nat.cast_nonneg _))))
  have h0 : ∀ᶠ n in atTop, 0 ≤ mosaicTime (m n) (lc q i) := hs.mono fun n h => h.2.2.1
  have h1 : ∀ᶠ n in atTop, 0 ≤ mosaicTime (m n) (rc q i) := (h0.and order).mono fun n h => h.1.trans h.2.le
  have lt : mosaicTime u (lc q i) < mosaicTime u (rc q i) := by
    refine (le_of_tendsto_of_tendsto (time_lim A.marks _) (time_lim A.marks _) (order.mono fun n h => h.le)).lt_of_ne fun h => ?_
    obtain ⟨n, hn⟩ := order.exists
    rw [A.apart k1 k2 h] at hn
    exact lt_irrefl _ hn
  refine ⟨lt, ?_, ?_⟩
  · rw [mul_sub]
    refine tendsto_nhds_unique (((A.floor _ h1).sub (A.floor _ h0)).congr' ?_) (A.axis i hi)
    filter_upwards [hs] with n hn
    rw [hn.2.2.2.2.2.1, ← sub_div]; push_cast; rfl
  · by_cases hc : lc q i = .start
    · exact .inl hc
    right
    have pos : 0 < mosaicTime u (lc q i) := by
      refine (ge_of_tendsto (time_lim A.marks _) h0).lt_of_ne fun h => hc (A.apart k1 (z := .start) trivial h.symm)
    let F : Finset MosaicTime := R.image (rc q) ∪ {lc q i}
    have near := near_marks A.marks (tendsto_const_nhds.div_atTop (a := (1 : ℝ)) A.long) F
    have big : ∀ᶠ n in atTop, 1 ≤ (L n : ℝ) * mosaicTime (m n) (lc q i) :=
      (A.long.atTop_mul_pos pos (time_lim A.marks _)).eventually_ge_atTop 1
    obtain ⟨n, a1, a2, a3, a4⟩ := (A.sliced.and (near.and (big.and (A.long.eventually_gt_atTop 0)))).exists
    obtain ⟨j, hj, hf⟩ := (a1 i hi).2.2.2.2.2.2 (Nat.floor_pos.2 a3)
    obtain ⟨b1, b2, b3, -, b4, -⟩ := a1 j hj
    refine ⟨j, hj, A.apart b2 k1 (a2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj)) _ (by simp [F]) ?_)⟩
    have c0 : 0 ≤ (L n : ℝ) * mosaicTime (m n) (rc q j) := by
      by_contra h
      rw [Nat.floor_of_nonpos (not_le.1 h).le] at b4
      exact absurd b4 (Nat.not_lt_zero _)
    have c1 := Nat.floor_le c0
    have c2 := Nat.lt_floor_add_one ((L n : ℝ) * mosaicTime (m n) (rc q j))
    have c3 := Nat.floor_le (zero_le_one.trans a3)
    have c4 := Nat.lt_floor_add_one ((L n : ℝ) * mosaicTime (m n) (lc q i))
    rw [hf] at c1 c2
    rw [abs_le, neg_le, le_div_iff₀ a4, le_div_iff₀ a4]
    constructor <;> nlinarith

/-- **Two sequences of rings with equal axes have equal cuts.** -/
theorem cuts_eq (A : Rings x P m t u q R L Λ ax) (A' : Rings x' P' m' t' u' q R L' Λ ax) :
    ∀ i ∈ R, mosaicTime u (lc q i) = mosaicTime u' (lc q i) ∧ mosaicTime u (rc q i) = mosaicTime u' (rc q i) := by
  refine tile_eq (fun i hi => (A.limit hi).1) (fun i hi => mul_left_cancel₀ A.pos.ne' ((A.limit hi).2.1.trans (A'.limit hi).2.1.symm)) fun i hi => ?_
  rcases (A.limit hi).2.2 with h | ⟨j, hj, h⟩
  · left; rw [h]; exact ⟨rfl, rfl⟩
  · exact .inr ⟨j, hj, by rw [h], by rw [h]⟩

end CriticalFK.P593

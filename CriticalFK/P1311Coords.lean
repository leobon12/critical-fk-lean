import CriticalFK.P1311Birth
import CriticalFK.P1311Times

/-! P1311: at a good sample the first coordinates of a stable chart converge in the unit of perimeter
and the discrepancies of its chunks vanish. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S08 I01 P1153

/-! ## The piece with a given rank has a fixed request -/

theorem piece_at (h : ℕ) (n : ℕ) : (∀ x P m, (finiteMosaicPieces x P h m)[n]? = none) ∨
    ∃ r, (mosaicRequests h)[n]? = some r ∧ ∀ x P m,
      (finiteMosaicPieces x P h m)[n]? = some (readMosaicPiece x P (mosaicRequests h) m n r) := by
  cases hr : (mosaicRequests h)[n]? with
  | none => exact .inl fun x P m => by simp [finiteMosaicPieces, List.getElem?_zipIdx, hr]
  | some r => exact .inr ⟨r, rfl, fun x P m => by simp [finiteMosaicPieces, List.getElem?_zipIdx, hr]⟩

theorem ranked (h : ℕ) (f : MosaicRequest → Bool) (i : ℕ) :
    (∀ x P m, ((finiteMosaicPieces x P h m).filter fun p => f p.request)[i]? = none) ∨
    ∃ n r, (mosaicRequests h)[n]? = some r ∧ f r = true ∧ ∀ x P m,
      ((finiteMosaicPieces x P h m).filter fun p => f p.request)[i]? =
        some (readMosaicPiece x P (mosaicRequests h) m n r) := by
  have e : ∀ x P m, (finiteMosaicPieces x P h m).filter (fun p => f p.request) =
      ((mosaicRequests h).zipIdx.filter fun q => f q.1).map
        fun q => readMosaicPiece x P (mosaicRequests h) m q.2 q.1 := by
    intro x P m
    unfold finiteMosaicPieces
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun q _ => ?_
    simp only [Function.comp, P562.readMosaicPiece_request]
  cases hr : ((mosaicRequests h).zipIdx.filter fun q => f q.1)[i]? with
  | none => exact .inl fun x P m => by rw [e, List.getElem?_map, hr]; rfl
  | some q =>
    obtain ⟨h1, h2⟩ := List.mem_filter.mp (List.mem_of_getElem? hr)
    have h3 := List.mem_zipIdx_iff_getElem?.mp h1
    exact .inr ⟨q.2, q.1, h3, h2, fun x P m => by rw [e, List.getElem?_map, hr]; rfl⟩

theorem piece_mem {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r) :
    readMosaicPiece x P (mosaicRequests h) m n r ∈ finiteMosaicPieces x P h m :=
  List.mem_map.mpr ⟨(r, n), List.mem_zipIdx_iff_getElem?.mpr hr, rfl⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- The chart is legal from some size on. -/
def Legal (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) : Prop :=
  ∀ᶠ j in atTop, ∀ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m,
    q.Valid (p.scale j) (mosaicRequests h) m

theorem Legal.at (hl : Legal p ω m h) {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r) :
    ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).Valid (p.scale j)
      (mosaicRequests h) m := hl.mono fun _ hj => hj _ (piece_mem hr)

theorem Legal.positive (hl : Legal p ω m h) : Positive (mosaicRequests h) := by
  intro r hr b ε hk
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hr
  obtain ⟨j, -, -, -, hj⟩ := (hl.at hn).exists
  rw [P562.readMosaicPiece_request] at hj
  rcases hk with rfl | rfl | ⟨t, u, rfl⟩
  · exact hj.1
  · exact hj.1
  · exact hj.1

theorem state_caller {x : PalmSample} {n : S12.Address} {i : ℕ} (h : (mosaicState x n i).isSome) :
    ∃ c, mosaicCaller x n = some c := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
  exact ⟨c, hc⟩

/-! ## Jumps -/

/-- The jump of a request which asks for one. -/
theorem jump_piece {x : PalmSample} {P : ℝ} {q : MosaicRequests} {n : ℕ} {r b ε f} (ha : asks r = some (b, ε, f))
    (hv : (readMosaicPiece x P q m n r).Valid P q m) :
    (mosaicJump x b P ε f (m.2[n]?.getD 0)).isSome := by
  have h1 := hv.2.1
  cases r <;> simp only [asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
    obtain ⟨rfl, rfl, rfl⟩ := ha
  all_goals
    simp only [readMosaicPiece, MosaicRequest.address] at h1
    split at h1
    · simp at h1
    · rename_i h2
      rw [h2]; rfl

theorem jump_event (g : Good p ω) (hl : Legal p ω m h) {n : ℕ} {r b ε f} (hr : (mosaicRequests h)[n]? = some r)
    (ha : asks r = some (b, ε, f)) : ∃ a, ∃ y : ℝ, ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∃ i e,
      mosaicJump (p.finite j ω) b (p.scale j) ε f (m.2[n]?.getD 0) = some (i, e) ∧
      e ∈ requestTrace (p.finite j ω) a ∧ isFace e.step = f ∧ |(stepSize e.step : ℝ) / p.scale j - y| ≤ η := by
  have h1 := (hl.at hr).mono fun j hj => jump_piece ha hj
  have h2 : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) b = some c := h1.mono fun j hj => by
    by_contra h0
    have h3 : mosaicCaller (p.finite j ω) b = none := by
      by_contra h4; exact h0 (Option.ne_none_iff_exists'.mp h4)
    simp [mosaicJump, mosaicJumpIndices, mosaicTrace, h3] at hj
  obtain ⟨a, v, hv, hf⟩ := follow g b h2
  exact ⟨a, event_limit g hv hf (hl.positive.asks (List.mem_of_getElem? hr) ha) h1⟩

/-- The runs of a face step. -/
def runsOf : F14.Step → List ℕ
  | .face _ v => v
  | _ => []

/-- The ring of a face or chunk request: its outer length converges, its slices are balanced. -/
theorem ring_limit (g : Good p ω) (hl : Legal p ω m h) {n : ℕ} {r b ε} (hr : (mosaicRequests h)[n]? = some r)
    (ha : asks r = some (b, ε, true)) : ∃ R : ℕ → List ℕ,
      (∀ᶠ j in atTop, ∃ i e side, mosaicJump (p.finite j ω) b (p.scale j) ε true (m.2[n]?.getD 0) = some (i, e) ∧
        e.step = .face side (R j)) ∧
      (∃ y, Tendsto (fun j => ((R j).length : ℝ) / p.scale j) atTop (𝓝 y)) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ lo hi : ℕ, lo ≤ hi → hi ≤ (R j).length →
        |((((R j).drop lo).take (hi - lo)).sum : ℝ) - ((hi : ℝ) - lo)| < η * p.scale j := by
  obtain ⟨a, y, hy⟩ := jump_event g hl hr ha
  let R : ℕ → List ℕ := fun j =>
    ((mosaicJump (p.finite j ω) b (p.scale j) ε true (m.2[n]?.getD 0)).map fun e => runsOf e.2.step).getD []
  have key : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∃ i e side,
      mosaicJump (p.finite j ω) b (p.scale j) ε true (m.2[n]?.getD 0) = some (i, e) ∧
      e ∈ requestTrace (p.finite j ω) a ∧ e.step = .face side (R j) ∧
      |((max (R j).length (R j).sum : ℕ) : ℝ) / p.scale j - y| ≤ η := by
    intro η hη
    filter_upwards [hy η hη] with j ⟨i, e, h1, h2, h3, h4⟩
    have hR : R j = runsOf e.step := by simp only [R, h1]; rfl
    cases hs : e.step with
    | bridge s k => rw [hs] at h3; simp [isFace] at h3
    | face s v =>
      rw [hs] at hR h4
      exact ⟨i, e, s, h1, h2, by rw [hs, hR]; rfl, by rw [hR]; exact h4⟩
  refine ⟨R, (key 1 one_pos).mono fun j ⟨i, e, s, h1, _, h3, _⟩ => ⟨i, e, s, h1, h3⟩, ⟨y, ?_⟩, ?_⟩
  · refine tendsto_of_close fun η hη => ?_
    filter_upwards [key (η / 2) (by positivity), g.ring a (η / 2) (by positivity), g.scale.eventually_gt_atTop 0]
      with j ⟨i, e, s, _, h2, h3, h4⟩ h5 hP
    have h6 := h5 e h2 s _ h3
    have h7 : |((max (R j).length (R j).sum : ℕ) : ℝ) - (R j).length| ≤ |((R j).length : ℝ) - (R j).sum| := by
      rw [Nat.cast_max]
      rcases le_total ((R j).length : ℝ) (R j).sum with h | h
      · rw [max_eq_right h, abs_sub_comm]
      · rw [max_eq_left h]; simp
    have h8 : |((max (R j).length (R j).sum : ℕ) : ℝ) / p.scale j - ((R j).length : ℝ) / p.scale j| ≤ η / 2 := by
      rw [← sub_div, abs_div, abs_of_pos hP, div_le_iff₀ hP]
      exact h7.trans h6.le
    rw [abs_sub_comm] at h8
    calc _ ≤ |((R j).length : ℝ) / p.scale j - ((max (R j).length (R j).sum : ℕ) : ℝ) / p.scale j| +
          |((max (R j).length (R j).sum : ℕ) : ℝ) / p.scale j - y| := abs_sub_le _ _ _
      _ ≤ η := by linarith
  · intro η hη
    filter_upwards [key 1 one_pos, (g.slice η hη).2 a] with j ⟨i, e, s, _, h2, h3, _⟩ h5 lo hi h6 h7
    exact h5 e h2 s _ h3 lo hi h6 h7

/-! ## Outer lengths and discrepancies of the chunks -/

/-- Outer number of bases and discrepancy of a chunk piece. -/
theorem chunk_limit (g : Good p ω) (hl : Legal p ω m h) {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r)
    (hc : r.isChunk = true) :
    (∃ y, Tendsto (fun j => ((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).outerCount : ℝ) /
      p.scale j) atTop (𝓝 y)) ∧
    Tendsto (fun j => (((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).innerCount : ℝ) -
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).outerCount) / p.scale j) atTop (𝓝 0) := by
  have small : ∀ f : ℕ → ℝ, (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, |f j| ≤ η * p.scale j) →
      Tendsto (fun j => f j / p.scale j) atTop (𝓝 0) := fun f hf => tendsto_of_close fun η hη => by
    filter_upwards [hf η hη, g.scale.eventually_gt_atTop 0] with j h1 hP
    rwa [sub_zero, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | central t u =>
    have fl : ∀ t, Tendsto (fun j => (⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℝ) / p.scale j) atTop
        (𝓝 (max ((p.limit ω).perimeter [] * mosaicTime m t) 0)) := fun t =>
      floor_limit g.scale ((g.blue.mul_const _).congr fun j => by ring)
    refine ⟨⟨_, natsub_limit g.scale (fl u) (fl t)⟩, small _ fun η hη => ?_⟩
    filter_upwards [hl.at hr, (g.slice η hη).1] with j hj h1
    obtain ⟨-, -, -, -, -, -, -, -, -, h2, h3⟩ := hj
    set q := readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.central t u) with hq
    have h4 := h1 q.outerStart q.outerStop h2.le h3
    have e1 : q.innerCount = ((List.finRange (centralPanel (p.finite j ω)).length).filter fun i =>
          q.outerStart ≤ (centralPanel (p.finite j ω)).baseIndex i ∧
            (centralPanel (p.finite j ω)).baseIndex i < q.outerStop).length - q.outerCount := rfl
    rw [e1]
    set N := ((List.finRange (centralPanel (p.finite j ω)).length).filter fun i =>
          q.outerStart ≤ (centralPanel (p.finite j ω)).baseIndex i ∧
            (centralPanel (p.finite j ω)).baseIndex i < q.outerStop).length
    have e2 : (q.outerCount : ℝ) = (q.outerStop : ℝ) - q.outerStart := by
      unfold MosaicPiece.outerCount; rw [Nat.cast_sub h2.le]
    rw [← e2] at h4
    have h5 := abs_lt.mp h4
    have hηP : 0 < η * p.scale j := (abs_nonneg _).trans_lt h4
    rcases le_total q.outerCount N with h6 | h6
    · rw [Nat.cast_sub h6, abs_le]; constructor <;> linarith
    · have h7 : (N : ℝ) ≤ q.outerCount := by exact_mod_cast h6
      rw [Nat.sub_eq_zero_of_le h6, abs_le]; push_cast; constructor <;> linarith [(Nat.cast_nonneg q.outerCount : (0:ℝ) ≤ _)]
  | face b ε =>
    obtain ⟨R, h1, ⟨y, hy⟩, h3⟩ := ring_limit g hl hr rfl
    have e : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.face b ε)).outerCount =
        (R j).length ∧ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.face b ε)).innerCount =
        (((R j).drop 0).take ((R j).length - 0)).sum := by
      filter_upwards [h1] with j ⟨i, e, s, q1, q2⟩
      simp [readMosaicPiece, MosaicRequest.address, q1, q2, MosaicPiece.outerCount, MosaicPiece.innerCount]
    refine ⟨⟨y, hy.congr' (e.mono fun j hj => by simp only [hj.1])⟩, small _ fun η hη => ?_⟩
    filter_upwards [e, h3 η hη] with j ⟨e1, e2⟩ h4
    have := h4 0 (R j).length (Nat.zero_le _) le_rfl
    rw [e1, e2]
    simpa using this.le
  | chunk b ε t u =>
    obtain ⟨R, h1, ⟨y, hy⟩, h3⟩ := ring_limit g hl hr rfl
    have fl : ∀ t, Tendsto (fun j => (⌊((R j).length : ℝ) * mosaicTime m t⌋₊ : ℝ) / p.scale j) atTop
        (𝓝 (max (y * mosaicTime m t) 0)) := fun t =>
      floor_limit g.scale ((hy.mul_const _).congr fun j => by ring)
    have e : ∀ᶠ j in atTop, ∃ lo hi, lo = ⌊((R j).length : ℝ) * mosaicTime m t⌋₊ ∧
        hi = ⌊((R j).length : ℝ) * mosaicTime m u⌋₊ ∧ lo < hi ∧ hi ≤ (R j).length ∧
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.chunk b ε t u)).outerCount = hi - lo ∧
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.chunk b ε t u)).innerCount =
        (((R j).drop lo).take (hi - lo)).sum := by
      filter_upwards [h1, hl.at hr] with j ⟨i, e, s, q1, q2⟩ hj
      replace hj := hj.2.2.2
      rw [P562.readMosaicPiece_request] at hj
      obtain ⟨-, -, -, -, -, -, -, h5, -, e', he', s', v, h6, h7⟩ := hj
      simp only [readMosaicPiece, MosaicRequest.address, q1, q2, List.mem_singleton] at h5 he' h7
      subst he'
      cases q2.symm.trans h6
      refine ⟨_, _, rfl, rfl, h5, h7, ?_, ?_⟩ <;>
      simp [readMosaicPiece, MosaicRequest.address, q1, q2, MosaicPiece.outerCount, MosaicPiece.innerCount]
    refine ⟨⟨_, (natsub_limit g.scale (fl u) (fl t)).congr' ?_⟩, small _ fun η hη => ?_⟩
    · filter_upwards [e] with j ⟨lo, hi, q1, q2, _, _, q3, _⟩
      simp only [q3, q1, q2]
    · filter_upwards [e, h3 η hη] with j ⟨lo, hi, _, _, q1, q2, q3, q4⟩ h4
      rw [q3, q4, Nat.cast_sub q1.le]
      exact (h4 lo hi q1.le q2).le

end CriticalFK.P1311

import CriticalFK.P1311Chart
import CriticalFK.P1819Marks

/-! P1819: `P1311Coords` and the sweeps, bridges and neutral marks of `P1311Chart` at a sample which is only `Fit`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1311

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

theorem jump_event (g : Fit p ω m) (hl : Legal p ω m h) {n : ℕ} {r b ε f} (hr : (mosaicRequests h)[n]? = some r)
    (ha : asks r = some (b, ε, f)) : ∃ a, ∃ y : ℝ, ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∃ i e,
      mosaicJump (p.finite j ω) b (p.scale j) ε f (m.2[n]?.getD 0) = some (i, e) ∧
      e ∈ requestTrace (p.finite j ω) a ∧ isFace e.step = f ∧ |(stepSize e.step : ℝ) / p.scale j - y| ≤ η := by
  have h1 := (hl.at hr).mono fun j hj => jump_piece ha hj
  have h2 : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) b = some c := h1.mono fun j hj => by
    by_contra h0
    have h3 : mosaicCaller (p.finite j ω) b = none := by
      by_contra h4; exact h0 (Option.ne_none_iff_exists'.mp h4)
    simp [mosaicJump, mosaicJumpIndices, mosaicTrace, h3] at hj
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g.base b h2
  exact ⟨a, event_limit g hv hf (hl.positive.asks (List.mem_of_getElem? hr) ha) h1⟩

/-- The ring of a face or chunk request: its outer length converges, its slices are balanced. -/
theorem ring_limit (g : Fit p ω m) (hl : Legal p ω m h) {n : ℕ} {r b ε} (hr : (mosaicRequests h)[n]? = some r)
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
    filter_upwards [key (η / 2) (by positivity), g.base.ring a (η / 2) (by positivity), g.base.scale.eventually_gt_atTop 0]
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

/-- Outer number of bases and discrepancy of a chunk piece. -/
theorem chunk_limit (g : Fit p ω m) (hl : Legal p ω m h) {n : ℕ} {r} (hr : (mosaicRequests h)[n]? = some r)
    (hc : r.isChunk = true) :
    (∃ y, Tendsto (fun j => ((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).outerCount : ℝ) /
      p.scale j) atTop (𝓝 y)) ∧
    Tendsto (fun j => (((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).innerCount : ℝ) -
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n r).outerCount) / p.scale j) atTop (𝓝 0) := by
  have small : ∀ f : ℕ → ℝ, (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, |f j| ≤ η * p.scale j) →
      Tendsto (fun j => f j / p.scale j) atTop (𝓝 0) := fun f hf => tendsto_of_close fun η hη => by
    filter_upwards [hf η hη, g.base.scale.eventually_gt_atTop 0] with j h1 hP
    rwa [sub_zero, abs_div, abs_of_pos hP, div_le_iff₀ hP]
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | central t u =>
    have fl : ∀ t, Tendsto (fun j => (⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℝ) / p.scale j) atTop
        (𝓝 (max ((p.limit ω).perimeter [] * mosaicTime m t) 0)) := fun t =>
      floor_limit g.base.scale ((g.base.blue.mul_const _).congr fun j => by ring)
    refine ⟨⟨_, natsub_limit g.base.scale (fl u) (fl t)⟩, small _ fun η hη => ?_⟩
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
      floor_limit g.base.scale ((hy.mul_const _).congr fun j => by ring)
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
    refine ⟨⟨_, (natsub_limit g.base.scale (fl u) (fl t)).congr' ?_⟩, small _ fun η hη => ?_⟩
    · filter_upwards [e] with j ⟨lo, hi, q1, q2, _, _, q3, _⟩
      simp only [q3, q1, q2]
    · filter_upwards [e, h3 η hη] with j ⟨lo, hi, _, _, q1, q2, q3, q4⟩ h4
      rw [q3, q4, Nat.cast_sub q1.le]
      exact (h4 lo hi q1.le q2).le

/-- Side changes of a sweep. -/
theorem sweep_limit (g : Fit p ω m) (hl : Legal p ω m h) {n : ℕ} {b t u}
    (hr : (mosaicRequests h)[n]? = some (.sweep b t u)) :
    (∃ y, Tendsto (fun j => ((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n
      (.sweep b t u)).sideChange.1 : ℝ) / p.scale j) atTop (𝓝 y)) ∧
    ∃ y, Tendsto (fun j => ((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n
      (.sweep b t u)).sideChange.2 : ℝ) / p.scale j) atTop (𝓝 y) := by
  have h0 := hl.at hr
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) b = some c :=
    h0.mono fun j hj => state_caller hj.2.1
  obtain ⟨a, v, hv, hf⟩ := P1374.follow g.base b hc
  have hT : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m b t ∧
      ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m b u := h0.mono fun j hj => by
    replace hj := hj.2.2.2
    rw [P562.readMosaicPiece_request] at hj
    exact ⟨hj.1, hj.2.1⟩
  have key : ∀ᶠ j in atTop, ∀ s : Fin 2, ((if s = 0 then
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).sideChange.1 else
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).sideChange.2 : ℤ) : ℝ) =
      (sd (fs (p.finite j ω) a (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b u)) s : ℝ) -
      sd (fs (p.finite j ω) a (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b t)) s := by
    filter_upwards [h0, hf] with j hj h1 s
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hj.2.1
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hj.2.2.1
    have hz' : mosaicState (p.finite j ω) b
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b t) = some z := hz
    have hw' : mosaicState (p.finite j ω) b
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m b u) = some w := hw
    rw [← state_sides h1 hz', ← state_sides h1 hw']
    simp only [MosaicPiece.sideChange, hz, hw, Option.map_some, Option.getD_some]
    fin_cases s <;> simp [sd]
  have lim : ∀ s : Fin 2, ∃ y, Tendsto (fun j => ((if s = 0 then
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).sideChange.1 else
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.sweep b t u)).sideChange.2 : ℤ) : ℝ) /
      p.scale j) atTop (𝓝 y) := fun s => by
    obtain ⟨y₁, h1⟩ := time_limit g hv hf hl.positive (hT.mono fun _ h => h.1) s
    obtain ⟨y₂, h2⟩ := time_limit g hv hf hl.positive (hT.mono fun _ h => h.2) s
    refine ⟨_, (h2.sub h1).congr' ?_⟩
    filter_upwards [key] with j hj
    rw [hj s, sub_div]
  exact ⟨by simpa using lim 0, by simpa using lim 1⟩

/-- Size of a designated bridge. -/
theorem bridge_limit (g : Fit p ω m) (hl : Legal p ω m h) {n : ℕ} {b ε}
    (hr : (mosaicRequests h)[n]? = some (.bridge b ε)) :
    ∃ y, Tendsto (fun j => (mosaicFirstValue (p.finite j ω) (p.scale j) h m (.bridge n) : ℝ) / p.scale j)
      atTop (𝓝 y) := by
  obtain ⟨a, y, hy⟩ := jump_event g hl hr rfl
  refine ⟨y, tendsto_of_close fun η hη => ?_⟩
  filter_upwards [hy η hη] with j ⟨i, e, h1, _, h3, h4⟩
  have e1 : (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[n]? =
      some (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.bridge b ε)) := by
    simp [finiteMosaicPieces, List.getElem?_zipIdx, hr]
  have e2 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.bridge b ε)).events = [e] := by
    simp [readMosaicPiece, MosaicRequest.address, h1]
  have e3 : mosaicFirstValue (p.finite j ω) (p.scale j) h m (.bridge n) = (stepSize e.step : ℕ) := by
    simp only [mosaicFirstValue, e1, Option.bind_some, e2, List.head?_cons, Option.map_some]
    cases hs : e.step with
    | bridge s k => rfl
    | face s v => rw [hs] at h3; simp [isFace] at h3
  rw [e3, Int.cast_natCast]
  exact h4

/-- The first coordinates of the ordinary requests. -/
theorem first_limit (g : Fit p ω m) (hl : Legal p ω m h) {key : S12.CoordinateKey}
    (hk : key ∈ (mosaicSchema (mosaicRequests h)).first) (hf : ∀ b i, key ≠ .freshMark b i) :
    ∃ y, Tendsto (fun j => (mosaicFirstValue (p.finite j ω) (p.scale j) h m key : ℝ) / p.scale j) atTop (𝓝 y) := by
  cases key with
  | freshMark b i => exact absurd rfl (hf b i)
  | outer i =>
    rcases ranked h MosaicRequest.isChunk i with h1 | ⟨n, r, h1, h2, h3⟩
    · exact ⟨0, tendsto_const_nhds.congr fun j => by simp [mosaicFirstValue, pieceWithChunk, h1]⟩
    · obtain ⟨⟨y, hy⟩, -⟩ := chunk_limit g hl h1 h2
      exact ⟨y, hy.congr fun j => by simp [mosaicFirstValue, pieceWithChunk, h3]⟩
  | bridge i =>
    obtain ⟨⟨r, n⟩, h1, h2⟩ := List.mem_flatMap.mp hk
    have h3 := List.mem_zipIdx_iff_getElem?.mp h1
    cases r <;> simp [requestCoordinates] at h2
    subst h2
    exact bridge_limit g hl h3
  | sweepLeft i =>
    rcases ranked h MosaicRequest.isSweep i with h1 | ⟨n, r, h1, h2, h3⟩
    · exact ⟨0, tendsto_const_nhds.congr fun j => by simp [mosaicFirstValue, pieceWithSweep, h1]⟩
    · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
      obtain ⟨y, hy⟩ := (sweep_limit g hl h1).1
      exact ⟨y, hy.congr fun j => by simp [mosaicFirstValue, pieceWithSweep, h3]⟩
  | sweepRight i =>
    rcases ranked h MosaicRequest.isSweep i with h1 | ⟨n, r, h1, h2, h3⟩
    · exact ⟨0, tendsto_const_nhds.congr fun j => by simp [mosaicFirstValue, pieceWithSweep, h1]⟩
    · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
      obtain ⟨y, hy⟩ := (sweep_limit g hl h1).2
      exact ⟨y, hy.congr fun j => by simp [mosaicFirstValue, pieceWithSweep, h3]⟩

/-- A mark of a stable chart is a mark of one complete birth. -/
theorem mark_limit (g : Fit p ω m) (hl : Legal p ω m h) {key : BirthMark}
    (hk : ∀ᶠ j in atTop, key ∈ chartMarkKeys (p.finite j ω) h) :
    ∃ y, Tendsto (fun j => (birthMarkValue (p.finite j ω) key : ℝ) / p.scale j) atTop (𝓝 y) := by
  obtain ⟨b, i⟩ := key
  refine birth_limit g i ?_
  filter_upwards [hk, hl] with j h1 h2
  obtain ⟨r, hr, h3⟩ := List.mem_flatMap.mp (List.mem_dedup.mp h1)
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hr
  have h4 := (h2 _ (piece_mem hn)).2.1
  have hc : ∃ c, mosaicCaller (p.finite j ω) r.address = some c := by
    cases r with
    | bridge a ε | face a ε | chunk a ε t u =>
      by_contra h0
      have h5 : mosaicCaller (p.finite j ω) a = none := by
        by_contra h6; exact h0 (Option.ne_none_iff_exists'.mp h6)
      simp [readMosaicPiece, MosaicRequest.address, mosaicJump, mosaicJumpIndices, mosaicTrace, h5] at h4
    | _ => exact state_caller h4
  obtain ⟨c, hc⟩ := hc
  have h5 : (b, i) ∈ callerMarkKeys (p.finite j ω) r.address := by
    split at h3
    · simp at h3
    · simp at h3
    · exact h3
  have h6 : b = poolBirth (p.finite j ω) r.address := by
    simp only [callerMarkKeys, List.mem_cons, Prod.mk.injEq, Option.mem_toList, Option.map_eq_some_iff] at h5
    rcases h5 with h5 | ⟨k, -, h5, -⟩
    · exact h5.1
    · exact h5.symm
  exact h6 ▸ birth_fresh hc

/-- **All first coordinates of a stable chart converge.** -/
theorem coordinate_limit (g : Fit p ω m) {c : FiniteChartCode}
    (hc : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (i : Fin c.key.schema.first.length) :
    Tendsto (fun j => ((chartCoordinates c.key (p.finite j ω) (p.scale j) m).Y i : ℝ) / p.scale j) atTop
      (𝓝 (limitCoordinate p c (ω, m) i)) := by
  have hl : Legal p ω m c.key.requests := hc.mono fun j hj => hj.1.2.1
  have hk : ∀ᶠ j in atTop, c.key.marks = chartMarkKeys (p.finite j ω) c.key.requests := hc.mono fun j hj =>
    (congrArg (fun d : FiniteChartCode => d.key.marks) hj.2).symm
  suffices H : ∃ y, Tendsto (fun j => ((chartCoordinates c.key (p.finite j ω) (p.scale j) m).Y i : ℝ) / p.scale j)
      atTop (𝓝 y) by
    obtain ⟨y, hy⟩ := H
    have e : limitCoordinate p c (ω, m) i = y := by
      refine Tendsto.liminf_eq (hy.congr fun j => ?_)
      simp [macroCoordinates, i.isLt]
    rwa [e]
  have hmem : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
  simp only [chartCoordinates]
  generalize c.key.schema.first[i] = key at hmem ⊢
  rcases List.mem_append.mp hmem with h1 | h1
  · obtain ⟨h2, h3⟩ := List.mem_filter.mp h1
    have h4 : ∀ b i, key ≠ .freshMark b i := by rintro b i rfl; simp at h3
    obtain ⟨y, hy⟩ := first_limit g hl h2 h4
    refine ⟨y, hy.congr fun j => ?_⟩
    cases key <;> first | rfl | exact absurd rfl (h4 _ _)
  · obtain ⟨⟨b, k⟩, h2, rfl⟩ := List.mem_map.mp h1
    obtain ⟨y, hy⟩ := mark_limit g hl (hk.mono fun j hj => hj ▸ h2)
    exact ⟨y, hy.congr fun j => by simp⟩

end CriticalFK.P1819

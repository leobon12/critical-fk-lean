import CriticalFK.P1681Words
import CriticalFK.P1645Caller
import CriticalFK.P1681Count

/-! P1681: the numbers which a mark cuts from a ring, outside and inside. In the unit of the scale both are the mark times the length of the ring. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1681
open I01 S08 P965 P1153 P1374 P1513

/-- The inner number at the ring of a caller. -/
def innerAt (x : PalmSample) (n : S12.Address) (st o : ℕ) : ℕ :=
  ((mosaicState x n st).bind fun z => ((mosaicTrace x n)[st]?).map fun e => innerBefore (facePanel x.2.1 z e) o).getD 0

/-- The number which the time `t` cuts from the ring of request number `i`: outer bases (`b = false`) or inner bases. -/
def ringNum (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (b : Bool) (i : ℕ) (t : MosaicTime) : ℕ :=
  let o := ⌊(ringLen x P h m i : ℝ) * mosaicTime m t⌋₊
  if b then
    match (mosaicRequests h)[i]? with
    | some (.central _ _) => innerBefore (centralPanel x) o
    | some (.chunk n _ _ _) => innerAt x n (requestStep x P (mosaicRequests h) m n (.beforeJump i)) o
    | _ => 0
  else o

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {n : S12.Address} {i : ℕ}

theorem ringLen_chunk {ε a b z e s runs} (hr : (mosaicRequests h)[i]? = some (.chunk n ε a b)) (hj : jumpAt x P h m n i z e)
    (hs : e.step = .face s runs) : ringLen x P h m i = runs.length := by
  unfold ringLen
  simp only [hr, hj.2, Option.map_some, Option.getD_some, hs]
  rfl

theorem ringLen_central {a b} (hr : (mosaicRequests h)[i]? = some (.central a b)) : ringLen x P h m i = palmBlue x := by
  unfold ringLen; simp only [hr]

theorem ringNum_chunk {ε a b z e s runs t} (hr : (mosaicRequests h)[i]? = some (.chunk n ε a b)) (hj : jumpAt x P h m n i z e)
    (hs : e.step = .face s runs) : ringNum x P h m true i t = innerBefore (facePanel x.2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ := by
  unfold ringNum innerAt
  simp only [hr, ringLen_chunk hr hj hs, hj.1, hj.2, Option.bind_some, Option.map_some, Option.getD_some, ite_true]

theorem ringNum_central {a b t} (hr : (mosaicRequests h)[i]? = some (.central a b)) :
    ringNum x P h m true i t = innerBefore (centralPanel x) ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ := by
  unfold ringNum
  simp only [hr, ringLen_central hr, ite_true]

/-- Requests on one axis have the same ring. -/
theorem ringNum_axis {i' : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hr' : (mosaicRequests h)[i']? = some r')
    (hc : (∃ a b, r = .central a b) ∨ ∃ n ε a b, r = .chunk n ε a b) (hax : markAxis (m.2[i]?.getD 0) r = markAxis (m.2[i']?.getD 0) r')
    (b : Bool) (t : MosaicTime) : ringLen x P h m i = ringLen x P h m i' ∧ ringNum x P h m b i t = ringNum x P h m b i' t := by
  have key : ringLen x P h m i = ringLen x P h m i' ∧ ∀ o,
      (match (mosaicRequests h)[i]? with
        | some (.central _ _) => innerBefore (centralPanel x) o
        | some (.chunk n _ _ _) => innerAt x n (requestStep x P (mosaicRequests h) m n (.beforeJump i)) o
        | _ => 0) =
      (match (mosaicRequests h)[i']? with
        | some (.central _ _) => innerBefore (centralPanel x) o
        | some (.chunk n _ _ _) => innerAt x n (requestStep x P (mosaicRequests h) m n (.beforeJump i')) o
        | _ => 0) := by
    rcases hc with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩
    · cases r' <;> simp [markAxis] at hax
      exact ⟨by rw [ringLen_central hr, ringLen_central hr'], fun o => by simp only [hr, hr']⟩
    · cases r' <;> simp [markAxis] at hax
      obtain ⟨rfl, rfl, hk⟩ := hax
      have e : requestStep x P (mosaicRequests h) m n (.beforeJump i) = requestStep x P (mosaicRequests h) m n (.beforeJump i') := by
        simp only [requestStep, designatedStep, hr, hr', hk]
      exact ⟨by unfold ringLen; simp only [hr, hr', e], fun o => by simp only [hr, hr', e]⟩
  refine ⟨key.1, ?_⟩
  unfold ringNum
  rw [key.1]
  split_ifs
  · exact key.2 _
  · rfl

/-! ## Limits -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- A request which cuts a ring. -/
def Cuts (r : MosaicRequest) : Prop := (∃ a b, r = .central a b) ∨ ∃ n ε a b, r = .chunk n ε a b

/-- The ring of an admissible chunk request: its length has the order of the scale; its step belongs to a fixed primary caller. -/
theorem chunk_ring (g : Ready p ω m) (hl : P1311.Legal p ω m h) {ε a b} (hr : (mosaicRequests h)[i]? = some (.chunk n ε a b)) :
    ∃ (A : S12.Address) (y : ℝ), 0 < y ∧ Tendsto (fun j => (ringLen (p.finite j ω) (p.scale j) h m i : ℝ) / p.scale j) atTop (𝓝 y) ∧
      ∀ᶠ j in atTop, ∃ z e s runs, jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .face s runs ∧ e ∈ requestTrace (p.finite j ω) A := by
  have hsome := (hl.at hr).mono fun j hj => P1311.jump_piece rfl hj
  have hε : 0 < ε := hl.positive _ (List.mem_of_getElem? hr) n ε (.inr (.inr ⟨a, b, rfl⟩))
  obtain ⟨η, hη, hp⟩ := jump_persist g hε hsome.frequently
  have hcall : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := hp.mono fun j ⟨i, e, _, hz, _⟩ => P1311.state_caller hz
  obtain ⟨A, v, hv, hf⟩ := follow g.base n hcall
  have hidx : ∀ᶠ j in atTop, ((jumpIndices (p.finite j ω) A (p.scale j) ε true)[m.2[i]?.getD 0]?).isSome := by
    filter_upwards [hsome, hf] with j h1 h2
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨k, h3, -⟩ := Option.bind_eq_some_iff.1 hq
    rw [← P1374.jumps_same h2, h3]; rfl
  obtain ⟨I, τ, -, h0, hI, hsel⟩ := jump_selected g.base hv hε hidx.frequently
  have ev : ∀ᶠ j in atTop, ∃ z e s runs, jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .face s runs ∧
      e ∈ requestTrace (p.finite j ω) A ∧ (requestTrace (p.finite j ω) A)[I j]? = some e := by
    filter_upwards [hp, hsel, hf] with j ⟨k, e, h1, h2, h3⟩ h4 h5
    obtain ⟨s, runs, h6, -⟩ := h3 rfl
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨k', h7, h8⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨e', h8, h9⟩ := Option.bind_eq_some_iff.1 h8
    cases h9
    have h10 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.beforeJump i) = k := by
      simp only [requestStep, designatedStep, hr, ite_true, h7, Option.getD_some]
    rw [P1374.jumps_same h5, h4] at h7
    cases h7
    have h11 := h8
    rw [P1374.trace_same h5] at h11
    exact ⟨z, e, s, runs, ⟨by rw [h10]; exact hz, by rw [h10]; exact h8⟩, h6, List.mem_of_getElem? h11, h11⟩
  refine ⟨A, |G (path v) τ|, abs_pos.2 h0, ?_, ev.mono fun j ⟨z, e, s, runs, h1, h2, h3, _⟩ => ⟨z, e, s, runs, h1, h2, h3⟩⟩
  refine P1311.tendsto_of_close fun δ hδ => ?_
  filter_upwards [ev, hI.size g.base hv (half_pos hδ), g.base.ring A (δ / 2) (half_pos hδ), g.base.scale.eventually_gt_atTop 0]
    with j ⟨z, e, s, runs, h1, h2, h3, h4⟩ h5 h6 hP
  have h7 := h5 e h4
  have h8 := h6 e h3 s runs h2
  rw [ringLen_chunk hr h1 h2]
  rw [h2] at h7
  simp only [stepSize, Nat.cast_max] at h7
  have h9 : |max (runs.length : ℝ) runs.sum / p.scale j - (runs.length : ℝ) / p.scale j| ≤ δ / 2 := by
    rw [← sub_div, abs_div, abs_of_pos hP, div_le_iff₀ hP]
    refine le_trans ?_ h8.le
    rcases le_total (runs.length : ℝ) runs.sum with h | h
    · rw [max_eq_right h, abs_sub_comm]
    · rw [max_eq_left h]; simp
  rw [abs_sub_comm] at h9
  calc _ ≤ _ := abs_sub_le _ (max (runs.length : ℝ) runs.sum / p.scale j) _
    _ ≤ δ := by linarith

/-- **Both numbers of a ring cut**, in the unit of the scale, tend to the mark times the limit of the length of the ring. -/
theorem ring_limits (g : Ready p ω m) (hb : SliceBalance p ω) (hl : P1311.Legal p ω m h) {r} (hr : (mosaicRequests h)[i]? = some r) (hc : Cuts r) :
    ∃ y : ℝ, 0 < y ∧ Tendsto (fun j => (ringLen (p.finite j ω) (p.scale j) h m i : ℝ) / p.scale j) atTop (𝓝 y) ∧
      ∀ b t, 0 ≤ mosaicTime m t → mosaicTime m t ≤ 1 →
        Tendsto (fun j => (ringNum (p.finite j ω) (p.scale j) h m b i t : ℝ) / p.scale j) atTop (𝓝 (y * mosaicTime m t)) := by
  suffices H : ∃ y : ℝ, 0 < y ∧ Tendsto (fun j => (ringLen (p.finite j ω) (p.scale j) h m i : ℝ) / p.scale j) atTop (𝓝 y) ∧
      ∀ t, 0 ≤ mosaicTime m t → mosaicTime m t ≤ 1 → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop,
        |(ringNum (p.finite j ω) (p.scale j) h m true i t : ℝ) - ringNum (p.finite j ω) (p.scale j) h m false i t| < δ * p.scale j by
    obtain ⟨y, hy, hy', H⟩ := H
    refine ⟨y, hy, hy', fun b t h0 h1 => ?_⟩
    have hout : Tendsto (fun j => (ringNum (p.finite j ω) (p.scale j) h m false i t : ℝ) / p.scale j) atTop (𝓝 (y * mosaicTime m t)) := by
      have := P1311.floor_limit g.base.scale ((hy'.mul_const (mosaicTime m t)).congr fun j => by ring :
        Tendsto (fun j => ((ringLen (p.finite j ω) (p.scale j) h m i : ℝ) * mosaicTime m t) / p.scale j) atTop (𝓝 (y * mosaicTime m t)))
      rw [max_eq_left (mul_nonneg hy.le h0)] at this
      exact this
    cases b with
    | false => exact hout
    | true =>
      have h2 : Tendsto (fun j => ((ringNum (p.finite j ω) (p.scale j) h m true i t : ℝ) - ringNum (p.finite j ω) (p.scale j) h m false i t) / p.scale j)
          atTop (𝓝 0) := P1311.tendsto_of_close fun δ hδ => by
        filter_upwards [H t h0 h1 δ hδ, g.base.scale.eventually_gt_atTop 0] with j h3 hP
        rw [sub_zero, abs_div, abs_of_pos hP, div_le_iff₀ hP]
        exact h3.le
      have h3 := h2.add hout
      rw [zero_add] at h3
      exact h3.congr fun j => by ring
  have cut : ∀ (N : ℕ) (t), 0 ≤ mosaicTime m t → mosaicTime m t ≤ 1 → ⌊(N : ℝ) * mosaicTime m t⌋₊ ≤ N := fun N t h0 h1 =>
    Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) h1)
  rcases hc with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩
  · refine ⟨_, g.base.len, g.base.blue.congr fun j => by rw [ringLen_central hr], fun t h0 h1 δ hδ => ?_⟩
    filter_upwards [(hb δ hδ).1, g.conv.caller []] with j h2 ⟨c, hc, _⟩
    obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp hc
    have h3 := h2 0 _ (Nat.zero_le _) (cut _ t h0 h1)
    rw [inner_central hp (cut _ t h0 h1)] at h3
    rw [ringNum_central hr]
    simp only [ringNum, ringLen_central hr, Bool.false_eq_true, ite_false]
    push_cast at h3
    convert h3 using 2
    ring
  · obtain ⟨A, y, hy, hlim, hev⟩ := chunk_ring g hl hr
    refine ⟨y, hy, hlim, fun t h0 h1 δ hδ => ?_⟩
    filter_upwards [(hb δ hδ).2 A, hev] with j h2 ⟨z, e, s, runs, h3, h4, h5⟩
    have h6 := h2 e h5 s runs h4 0 _ (Nat.zero_le _) (cut _ t h0 h1)
    rw [ringNum_chunk hr h3 h4, inner_face h4 ((P1645.step_lengths h3.1 h3.2).2 s runs h4).2.2 (cut _ t h0 h1)]
    simp only [ringNum, ringLen_chunk hr h3 h4, Bool.false_eq_true, ite_false]
    simpa using h6

end CriticalFK.P1681
#print axioms CriticalFK.P1681.ring_limits

import CriticalFK.P2132Prob
import CriticalFK.P536Pieces
import CriticalFK.P1338Rim
import CriticalFK.P1469

/-! P2132: a sweep or a terminal of one chart has at most K P slots, with large probability (`short_likely`). The number of slots is at most the length of the boundary in front of
the piece, which is a sum of two lengths of sides at a listed cut; these converge in the unit of the scale (`P1680.Site.lows`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2132
open I01 P1856 P2051 P965 P1645 P1647

/-- Length of the boundary in front of a sweep, and of a terminal. -/
def room {x : PalmSample} (p : MosaicPiece x) : ℕ := match p.request with
  | .sweep _ _ _ => (p.before.map (·.disk.boundary.length)).getD 0
  | .terminal _ _ => (p.after.map (·.disk.boundary.length)).getD 0
  | _ => 0

/-- The sum over the pieces of a chart. -/
def rooms (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : ℕ := ((finiteMosaicPieces x P h m).map room).sum

theorem room_base (x : PalmSample) (p : MosaicPiece x) : room (P536.toBase x p) = room p := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := p
  cases r <;> rfl

theorem rooms_measurable (P : ℝ) (h : ℕ) : Measurable fun z : PalmSample × MosaicMarks => rooms z.1 P h z.2 := by
  have : (fun z : PalmSample × MosaicMarks => rooms z.1 P h z.2) = (fun d : P536.Code => (d.2.2.2.map room).sum) ∘ fun z => P536.codeOf P h z.1 z.2 := by
    funext z
    simp only [rooms, P536.codeOf, Function.comp_apply, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun p _ => (room_base _ p).symm)
  rw [this]
  exact (measurable_of_countable _).comp (P536.codeOf_measurable P h)

theorem side_le {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (hz : z.Valid) (s : F14.Side) : (z.frame.sideList s).length + 1 ≤ z.disk.boundary.length := by
  obtain ⟨-, -, i, hi⟩ := hz
  have := congrArg List.length hi
  simp only [S08.SlotFrame.slots, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this
  cases s <;> simp only [S08.SlotFrame.sideList] <;> omega

theorem piece_req {S : Scene} {i : ℕ} {p : MosaicPiece S.real.sample} (h : S.piece i = some p) : request S i = some p.request := by
  obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  refine Option.bind_eq_some_iff.2 ⟨n, h1, ?_⟩
  simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h2
  obtain ⟨⟨r, k⟩, ⟨r', h3, h4⟩, rfl⟩ := h2
  cases h4
  rw [h3, P865.request_eq]

/-- The state in front of a sweep. -/
theorem before_valid {S : Scene} {k : ℕ} {p : MosaicPiece S.real.sample} (hk : S.piece k = some p) {a t u} (hr : p.request = .sweep a t u)
    (hv : p.Valid S.real.scale (mosaicRequests S.code.key.requests) S.real.marks) : ∃ z, p.before = some z ∧ z.Valid := by
  obtain ⟨n, -, h2⟩ := Option.bind_eq_some_iff.1 hk
  simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, Option.map_eq_some_iff] at h2
  obtain ⟨⟨r, i⟩, -, rfl⟩ := h2
  rw [P865.request_eq] at hr
  dsimp only at hr
  subst hr
  obtain ⟨-, h1, -, h3⟩ := hv
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h1
  refine ⟨z, hz, ?_⟩
  have hz' : mosaicState S.real.sample a (requestStep S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks a t) = some z := hz
  obtain ⟨-, -, h4, h5⟩ := h3
  change (List.take _ (List.drop _ (mosaicTrace S.real.sample a))).length = _ at h5
  simp only [List.length_take, List.length_drop] at h5
  cases hc : mosaicCaller S.real.sample a with
  | none => simp [mosaicState, hc] at hz'
  | some c =>
    dsimp only at h4 h5
    exact valid_state hc (by omega) hz'

theorem slot_room {S : Scene} (hF : S.Fit) {k y n v : ℕ} (h : Slot S k y n v) : n ≤ rooms S.real.sample S.real.scale S.code.key.requests S.real.marks := by
  obtain ⟨hadm, -⟩ := hF.2
  have mem : ∀ p, S.piece k = some p → p ∈ finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks := fun p hp => by
    obtain ⟨i, -, h2⟩ := Option.bind_eq_some_iff.1 hp
    exact List.mem_of_getElem? h2
  have up : ∀ p, S.piece k = some p → n ≤ room p → n ≤ rooms S.real.sample S.real.scale S.code.key.requests S.real.marks := fun p hp hn =>
    hn.trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (mem p hp)))
  unfold Slot at h
  cases e : request S k with
  | none => simp [e] at h
  | some r =>
    cases r with
    | sweep a t u =>
      simp only [e] at h
      obtain ⟨-, i, hi, h1⟩ := port_mem h
      rw [h1] at h
      unfold chartInterface at h
      cases hp : (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? with
      | none => simp [hp] at h
      | some p =>
        have hk : S.piece k = some p := Option.bind_eq_some_iff.2 ⟨i, hi, hp⟩
        have hr : p.request = .sweep a t u := Option.some.inj ((piece_req hk).symm.trans e)
        refine up p hk ?_
        have hv := hadm.2.1 p (mem p hk)
        obtain ⟨z, hz, hzv⟩ := before_valid hk hr hv
        simp only [hp, Bool.false_eq_true, ite_false, MosaicPiece.inputs, hr, hz] at h
        cases hw : p.after with
        | none => simp [hw] at h
        | some w =>
          simp only [hw, PeelState.freshSides] at h
          have key : ∀ s : F14.Side, (v,n) ∈ (sideLabels z.frame s).filter (fun a => a.1 ∉ w.disk.boundary) → n ≤ room p := fun s hs => by
            have h2 := (List.mem_filter.1 hs).1
            have h3 := List.snd_lt_of_mem_zipIdx h2
            have h4 := side_le hzv s
            simp only [List.length_cons, List.length_reverse] at h3
            simp only [room, hr, hz, Option.map_some, Option.getD_some]
            omega
          rcases y with - | - | y
          · exact key .left (by simpa using h)
          · exact key .right (by simpa using h)
          · simp at h
    | terminal a t =>
      simp only [e] at h
      obtain ⟨-, p, D, hk, hD, h⟩ := h
      have hr : p.request = .terminal a t := Option.some.inj ((piece_req hk).symm.trans e)
      refine up p hk ?_
      have h1 := (List.getElem?_eq_some_iff.1 h).1
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hD
      simp only [room, hr, hz, Option.map_some, Option.getD_some]
      have h2 : z.pointedDisk.boundary.length = z.disk.boundary.length := by
        rw [P656.boundary_length, P656.boundary_length]
        unfold PeelState.pointedDisk EmbeddedDisk.rerootAt
        split <;> rfl
      split at h1
      · omega
      · omega
    | _ => simp [e] at h

/-- **The rooms of one good sample** are at most K P. -/
theorem rooms_bound {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ} (G : P1338.Good p ω h m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop, (rooms (p.finite j ω) (p.scale j) h m : ℝ) ≤ K * p.scale j := by
  have hP : ∀ᶠ j in atTop, 0 < p.scale j := G.line.ready.base.scale.eventually_gt_atTop 0
  -- one listed cut
  have cut : ∀ n t, IsCut h n t → (∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length) → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop,
      ((((mosaicState (p.finite j ω) n (stp p ω h m n t j)).map (·.disk.boundary.length)).getD 0 : ℕ) : ℝ) ≤ K * p.scale j := by
    intro n t ht hc
    obtain ⟨a, v, hv, hf⟩ := G.node (hc.mono fun j ⟨c, h, _⟩ => ⟨c, h⟩)
    have l := (G.line.lows n a v hv hf).2
    have l1 := l .left t t ht ht
    have l2 := l .right t t ht ht
    have n1 := G.low_nonneg hv hf ht ht .left
    have n2 := G.low_nonneg hv hf ht ht .right
    refine ⟨limLow h m (P1153.path v) .left t t + limLow h m (P1153.path v) .right t t + 3, by linarith, ?_⟩
    filter_upwards [(l1.add l2).eventually (gt_mem_nhds (lt_add_one _)), hP, G.line.ready.base.scale.eventually_ge_atTop 1, hc] with j h1 h2 h3 ⟨c, h4, h5⟩
    rw [← add_div, div_lt_iff₀ h2] at h1
    cases hz : mosaicState (p.finite j ω) n (stp p ω h m n t j) with
    | none => simp only [Option.map_none, Option.getD_none, Nat.cast_zero]; positivity
    | some z =>
      obtain ⟨-, -, i, hi⟩ := valid_state h4 h5 hz
      have e := congrArg List.length hi
      simp only [S08.SlotFrame.slots, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at e
      have e1 : ∀ s, lowAt (fun j => p.finite j ω) p.scale h m n t t s j = ((z.frame.sideList s).length : ℤ) := fun s => by
        simp only [lowAt]; rw [low_self]; unfold sideLen
        rw [show mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) = some z from hz]; rfl
      rw [e1, e1] at h1
      simp only [Option.map_some, Option.getD_some, ← e]
      simp only [S08.SlotFrame.sideList] at h1
      push_cast at h1 ⊢
      nlinarith
  have all : ∀ L : List (MosaicRequest × ℕ), (∀ a ∈ L, (mosaicRequests h)[a.2]? = some a.1) → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop,
      (((L.map fun a => room (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m a.2 a.1)).sum : ℕ) : ℝ) ≤ K * p.scale j := by
    intro L
    induction L with
    | nil => intro _; exact ⟨0, le_rfl, by simp⟩
    | cons a L ih =>
      intro hL
      obtain ⟨K, hK, h1⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
      obtain ⟨K', hK', h2⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop, (room (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m a.2 a.1) : ℝ) ≤ K * p.scale j := by
        have hi := hL a List.mem_cons_self
        obtain ⟨r, i⟩ := a
        dsimp only at hi ⊢
        have zero : (∀ j, room (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) = 0) → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop,
            (room (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r) : ℝ) ≤ K * p.scale j := fun h => ⟨0, le_rfl, .of_forall fun j => by simp [h]⟩
        cases r with
        | sweep n t u =>
          exact cut n t (.sweep_first (List.mem_of_getElem? hi)) (trace_pos G.env (P1514.named_of_occurs (P1514.occurs_of hi (by rintro ⟨_, _, h⟩; cases h))))
        | terminal n t =>
          exact cut n t (.stop (List.mem_of_getElem? hi)) (trace_pos G.env (P1514.named_of_occurs (P1514.occurs_of hi (by rintro ⟨_, _, h⟩; cases h))))
        | _ => exact zero fun j => by unfold room; rw [P865.request_eq]
      refine ⟨K' + K, by positivity, ?_⟩
      filter_upwards [h1, h2] with j a b
      simp only [List.map_cons, List.sum_cons]
      push_cast at a ⊢
      linarith
  obtain ⟨K, hK, h1⟩ := all (mosaicRequests h).zipIdx fun a ha => by simpa using List.mem_zipIdx_iff_getElem?.1 ha
  refine ⟨K, hK, h1.mono fun j hj => ?_⟩
  have : rooms (p.finite j ω) (p.scale j) h m = ((mosaicRequests h).zipIdx.map fun a => room (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m a.2 a.1)).sum := by
    simp only [rooms, finiteMosaicPieces, List.map_map]; rfl
  rw [this]; exact hj

/-- Almost every sample of a stable chart is good. -/
theorem good_ae (h : Base) (C : Case) (bound : ℕ) : ∀ᵐ s ∂C.law, s ∈ stableChartEvent C.x.primary C.c bound →
    P1338.Good C.x.primary s.1 C.c.key.requests s.2 := by
  obtain ⟨h1, h2⟩ := P1469.extraction_of (P599.marked_of_surface C.kind C.x C.blocks.1)
  filter_upwards [P1338.good_ae h.1 h.2.1 h1 h2 C.c.key.requests] with s hs h3
  have h3 : ∀ᶠ j in atTop, s ∈ finiteChartEvent C.x.primary C.c bound j := h3
  exact hs (h3.mono fun j hj => hj.2.1)

/-- **A piece of a chart has at most K P slots**, on most charts of one large size. -/
theorem short_likely (h : Base) (C : Case) (bound : ℕ) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop, C.stage bound j {s | (C.scene j s).Fit ∧ ¬ ShortSlots (C.scene j s) K} ≤ θ := by
  let B : ℕ → ℕ → Set (C.Ω × MosaicMarks) := fun N j =>
    {s | 0 ≤ C.x.primary.scale j ∧ (N : ℝ) * C.x.primary.scale j < rooms (C.x.primary.finite j s.1) (C.x.primary.scale j) C.c.key.requests s.2}
  have mf := (P865.Products.surface_measurable C.blocks.1).1
  have hS := P2046.case_stable C bound
  have mB : ∀ N j, MeasurableSet (B N j) := fun N j => (MeasurableSet.const _).inter (measurableSet_lt measurable_const
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp ((rooms_measurable (C.x.primary.scale j) C.c.key.requests).comp ((mf j).prodMap measurable_id))))
  obtain ⟨N, hN⟩ := up_to C bound (B := B) mB (fun j N N' hle s hs => ⟨hs.1, (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hs.1).trans_lt hs.2⟩) (by
    filter_upwards [ae_restrict_of_ae (good_ae h C bound), ae_restrict_mem₀ hS.null] with s h1 h2
    obtain ⟨K, hK, h3⟩ := rooms_bound (h1 h2)
    obtain ⟨N, hN⟩ := exists_nat_ge K
    exact ⟨N, h3.mono fun j hj hs => absurd hs.2 (not_lt.2 (hj.trans (mul_le_mul_of_nonneg_right hN hs.1)))⟩) hθ
  refine ⟨N, Nat.cast_nonneg _, ?_⟩
  filter_upwards [hN, (scale_tendsto C).eventually_ge_atTop 0] with j a b
  refine (measure_mono fun s hs => ?_).trans a
  obtain ⟨hF, hn⟩ := hs
  by_contra hs
  refine hn fun k y n v hv => ?_
  have h1 : (n : ℝ) ≤ rooms (C.x.primary.finite j s.1) (C.x.primary.scale j) C.c.key.requests s.2 := by exact_mod_cast slot_room hF hv
  exact h1.trans (not_lt.1 fun h2 => hs ⟨b, h2⟩)

end CriticalFK.P2132

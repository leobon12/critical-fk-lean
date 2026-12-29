import CriticalFK.P966Runs

/-! P966: detached perimeters and terminal degrees of a realized chart are at most a constant times the scale at a good sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P966
open S08 I01 P1153 P1374

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h n : ℕ}

theorem mosaic_child {x : PalmSample} {b : S12.Address} {e} (he : e ∈ mosaicTrace x b) :
    (e.child.filling.1 : ℝ) ≤ stepSize e.step := by
  cases hc : mosaicCaller x b with
  | none => simp [mosaicTrace, hc] at he
  | some c =>
    have he' : e ∈ callerTrace x.2.1 c := by simpa [mosaicTrace, hc] using he
    obtain ⟨h1, h2⟩ := child_length he'
    cases hs : e.step with
    | bridge s j => rw [← h1 s j hs]; exact le_rfl
    | face s runs => rw [← h2 s runs hs]; exact_mod_cast le_max_right _ _

/-- The detached perimeters of a sweep. -/
theorem child_bound (g : Fine p ω m) (i : ℕ) : ∃ C : ℝ, ∀ᶠ j in atTop,
    ∀ e ∈ actualSweep (p.finite j ω) (p.scale j) h m i, |(e.2.2.1 : ℝ) / p.scale j| ≤ C := by
  rcases P1311.ranked h MosaicRequest.isSweep i with h1 | ⟨n, r, h1, h2, h3⟩
  · exact ⟨0, .of_forall fun j e he => by rw [sweep_of_none (h1 _ _ _)] at he; simp at he⟩
  cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h2
  rename_i b y z
  obtain ⟨C, hC⟩ := (tame_of g.good).mosaic b
  refine ⟨C, ?_⟩
  filter_upwards [hC, g.good.scale.eventually_gt_atTop 0] with j h4 hP e he
  unfold actualSweep pieceWithSweep at he
  rw [h3] at he
  obtain ⟨e', h5, rfl⟩ := List.mem_map.1 he
  have h6 : e' ∈ mosaicTrace (p.finite j ω) b := List.mem_of_mem_drop (List.mem_of_mem_take h5)
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hP]
  exact (mosaic_child h6).trans (h4 _ h6)

/-! ### Terminal degrees -/

theorem frameAt_perimeter (l : List ℕ) (s t : ℕ) : l.length ≤ (frameAt l s t).lengths.perimeter := by
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · omega
  have hs := Nat.mod_lt (s + l.length - t % l.length) h0
  simp only [frameAt, SlotFrame.lengths, SideLengths.perimeter, List.length_reverse, List.length_drop, List.length_take,
    List.length_rotate]
  omega

/-- The disk of a state is not longer than its frame. -/
theorem state_degree {x : PalmSample} {b : S12.Address} {l : ℕ} {z} (hz : mosaicState x b l = some z) :
    z.disk.filling.1 ≤ z.frame.lengths.perimeter := by
  obtain ⟨c, hc⟩ := P1117.caller_of_state hz
  rcases l with - | l
  · rw [P874.requestState_zero hc] at hz
    cases hz
    rw [← P656.boundary_length]
    exact frameAt_perimeter _ _ _
  · rw [P874.requestState_eq hc] at hz
    cases he : (mosaicTrace x b)[l]? with
    | none => simp [P874.stateAt, he] at hz
    | some e =>
      have h1 := P874.requestState_succ hc he
      rw [P874.requestState_eq hc, hz] at h1
      cases h1
      obtain ⟨y, -, h2⟩ := P874.request_event hc he
      exact (P656.valid_perimeter h2.2.1).le

theorem state_length {x : PalmSample} {b : S12.Address} {l : ℕ} {z} (hz : mosaicState x b l = some z) :
    l ≤ (mosaicTrace x b).length := by
  obtain ⟨c, hc⟩ := P1117.caller_of_state hz
  rcases l with - | l
  · exact Nat.zero_le _
  · rw [P874.requestState_eq hc] at hz
    by_contra h
    simp [P874.stateAt, List.getElem?_eq_none (show (mosaicTrace x b).length ≤ l by omega)] at hz

/-- The disk after a piece is the disk of a state of its caller. -/
theorem piece_after {x : PalmSample} {P : ℝ} {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} {z}
    (hz : (readMosaicPiece x P q m i r).after = some z) : ∃ l, mosaicState x r.address l = some z := by
  have jump : ∀ b ε f, P1311.asks r = some (b, ε, f) → ∃ l, mosaicState x r.address l = some z := by
    intro b ε f ha
    cases hj : mosaicJump x b P ε f (m.2[i]?.getD 0) with
    | none => cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
        obtain ⟨rfl, rfl, rfl⟩ := ha <;> simp [readMosaicPiece, MosaicRequest.address, hj] at hz
    | some je =>
      obtain ⟨j, e⟩ := je
      have he := (P1117.jump_spec hj).1
      obtain ⟨y, hy, -⟩ := P1117.jump_event hj
      obtain ⟨c, hc⟩ := P1117.caller_of_state hy
      have h1 := P874.requestState_succ hc he
      cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;>
        obtain ⟨rfl, rfl, rfl⟩ := ha <;> simp only [readMosaicPiece, MosaicRequest.address, hj] at hz <;>
        exact ⟨j + 1, h1.trans hz⟩
  cases r with
  | bridge b ε => exact jump _ _ _ rfl
  | face b ε => exact jump _ _ _ rfl
  | chunk b ε t u => exact jump _ _ _ rfl
  | _ => exact ⟨_, hz⟩

theorem reroot_degree {k : ℕ+} {M : ST1.Decorated k} (D : EmbeddedDisk M) (i : ℕ) : (D.rerootAt i).filling.1 = D.filling.1 := by
  unfold EmbeddedDisk.rerootAt
  split_ifs <;> rfl

theorem piece_degree {x : PalmSample} {P : ℝ} {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} :
    ((readMosaicPiece x P q m i r).terminalDisk.getD ⟨0, S03.pointDisk⟩).1 = 0 ∨ ∃ l z, mosaicState x r.address l = some z ∧
      ((readMosaicPiece x P q m i r).terminalDisk.getD ⟨0, S03.pointDisk⟩).1 = z.disk.filling.1 := by
  cases hz : (readMosaicPiece x P q m i r).after with
  | none => left; simp [MosaicPiece.terminalDisk, MosaicPiece.terminalCell, hz]
  | some z =>
    obtain ⟨l, hl⟩ := piece_after hz
    refine .inr ⟨l, z, hl, ?_⟩
    simp only [MosaicPiece.terminalDisk, MosaicPiece.terminalCell, hz, Option.map_some, Option.getD_some]
    split_ifs
    · rfl
    · exact reroot_degree _ _

/-- The side lengths of a node are bounded up to the end of its trace. -/
theorem sides_bound (g : Fine p ω m) {a v} (hv : (p.limit ω).tree a = .inr v) : ∃ B : ℝ, ∀ᶠ j in atTop,
    ∀ l ≤ (requestTrace (p.finite j ω) a).length, ∀ s, (P1311.sd (P1311.fs (p.finite j ω) a l) s : ℝ) ≤ B * p.scale j := by
  have g0 := base_of g.good
  obtain ⟨h1, h2, h3⟩ := node_parts g0.scale hv (g0.node a) (g0.life a v hv)
  obtain ⟨B, hB⟩ := (isBounded_image_of_isCadlag_of_isCompact (path v).cadlag
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := top v))).exists_norm_le
  refine ⟨B + 1, ?_⟩
  filter_upwards [h1, h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 by linarith), h3 1 one_pos (top v),
    g0.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ h4 h5 hP l hl s
  obtain ⟨e, l1, l2⟩ := h5 c hc
  have hT := P163.clock_pos hP
  set u : ℝ≥0 := l * P163.clockMesh (p.scale j)
  have hu : (u : ℝ) ≤ (life v).toReal + 1 := by
    rw [mesh_mul hP]
    exact ((div_le_div_iff_of_pos_right hT).2 (by exact_mod_cast hl)).trans h4.le
  have hr : e.symm u ≤ top v := by
    have h6 := l1 (e.symm u)
    rw [e.apply_symm_apply] at h6
    rw [← NNReal.coe_le_coe, top, Real.coe_toNNReal _ (by positivity)]
    linarith [(abs_le.1 h6).1]
  have h7 := l2 _ hr
  rw [e.apply_symm_apply] at h7
  have h8 : callerPath (p.finite j ω).2.1 c (p.scale j) u s = (P1311.sd (P1311.fs (p.finite j ω) a l) s : ℝ) / p.scale j := by
    have := P1311.sides_cd hP (P661.callerSides (p.finite j ω).2.1 c) s u
    rw [← P661.callerPath_eq] at this
    rw [P1311.fs_some hc]
    refine Eq.trans this ?_
    have hm := (P163.clockMesh_pos hP).ne'
    simp [u, mul_div_cancel_right₀ _ hm]
  have h9 := (coord_dist _ _ s).trans h7
  rw [h8] at h9
  have h10 : |path v (e.symm u) s| ≤ B := (by simpa using PiLp.norm_apply_le (path v (e.symm u)) s : _ ≤ _).trans
    (hB _ ⟨_, ⟨bot_le, hr⟩, rfl⟩)
  rw [← div_le_iff₀ (by linarith)]
  linarith [(abs_le.1 h9).2, (abs_le.1 h10).2]

theorem degree_bound (g : Fine p ω m) (hc : Adm p ω m h) (i : ℕ) : ∃ B : ℝ, ∀ᶠ j in atTop,
    |(pieceDegree (p.finite j ω) (p.scale j) h m i : ℝ) / p.scale j| ≤ B := by
  rcases P1311.piece_at h i with h1 | ⟨r, hr, h1⟩
  · exact ⟨0, .of_forall fun j => by simp [pieceDegree, h1]⟩
  have hv : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) r.address = some c := hc.mono fun j hj => by
    obtain ⟨-, -, h3, -⟩ := hj.2.1 _ (P1311.piece_mem hr)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h3
    obtain ⟨l, hl⟩ := piece_after hz
    exact P1117.caller_of_state hl
  obtain ⟨a, v, ha, hf⟩ := P1374.follow (base_of g.good) r.address hv
  obtain ⟨B, hB⟩ := sides_bound g ha
  refine ⟨2 * |B| + 2, ?_⟩
  filter_upwards [hB, hf, g.good.scale.eventually_gt_atTop 1] with j h2 h3 hP
  have h4 : (pieceDegree (p.finite j ω) (p.scale j) h m i) = ((readMosaicPiece (p.finite j ω) (p.scale j)
      (mosaicRequests h) m i r).terminalDisk.getD ⟨0, S03.pointDisk⟩).1 := by simp [pieceDegree, h1]
  rw [h4, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
  have hB0 : B * p.scale j ≤ |B| * p.scale j := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  rcases piece_degree (x := p.finite j ω) (P := p.scale j) (q := mosaicRequests h) (m := m) (i := i) (r := r)
    with h5 | ⟨l, z, hz, h5⟩
  · rw [h5]; push_cast; positivity
  · rw [h5]
    have h6 := state_degree hz
    rw [P1311.state_sides h3 hz] at h6
    have h7 := h2 l (by rw [← P1374.trace_same h3]; exact state_length hz)
    have h8 := h7 0
    have h9 := h7 1
    simp only [P1311.sd] at h8 h9
    have h10 : (z.disk.filling.1 : ℝ) ≤ (P1311.fs (p.finite j ω) a l).left + (P1311.fs (p.finite j ω) a l).right + 2 := by
      exact_mod_cast h6
    simp at h8 h9
    nlinarith
end CriticalFK.P966

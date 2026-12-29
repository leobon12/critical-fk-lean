import CriticalFK.P1160Law
import CriticalFK.P1484

/-! P1160: a sweep or a terminal of a chart contains from some size on the disk which is cut off at a fixed jump
of the limit path. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1160
open S07 S08 I01 P1153 P1374

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

/-- The neutral marks are no jump times and no lifetimes. -/
def Quiet (L : PrimaryLimit) (m : MosaicMarks) : Prop :=
  ∀ (lo hi : ℚ) (k : ℕ), lo < hi → ∀ a v, L.tree a = .inr v →
    G (path v) (mosaicTime m (.mark lo hi k)).toNNReal = 0 ∧ mosaicTime m (.mark lo hi k) ≠ (life v).toReal

theorem node_good (hG : ∀ A, Good (val (p.limit ω) A)) {a v} (hv : (p.limit ω).tree a = .inr v) :
    Good ((p.limit ω).perimeter [], part v) := by
  have := hG a
  unfold val at this
  rwa [hv] at this

/-- A requested time is an end of a window and not the lifetime. -/
theorem end_of (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    {n : S12.Address} (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) (hm : Quiet (p.limit ω) m) {t : MosaicTime}
    (h : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) :
    ∃ f s, End p ω a v f s ∧ (s : ℝ) ≠ (life v).toReal ∧
      ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t = f j := by
  have G0 := node_good hG hv
  cases t with
  | start =>
    refine ⟨fun _ => 0, 0, Or.inl ⟨G_zero _, fun j => by simp⟩, ?_, Eventually.of_forall fun j => rfl⟩
    exact (ENNReal.toReal_pos G0.life_pos.ne' G0.life_top).ne
  | stop => obtain ⟨j, hj⟩ := h.exists; exact absurd rfl hj.2.1
  | mark lo hi k =>
    obtain ⟨j, hj⟩ := h.exists
    obtain ⟨h1, h0, h2, -⟩ := hj.1
    obtain ⟨h3, h4⟩ := hm lo hi k h0 a v hv
    have e : ((mosaicTime m (.mark lo hi k)).toNNReal : ℝ) = mosaicTime m (.mark lo hi k) := Real.coe_toNNReal _ (h1.trans h2.le)
    refine ⟨_, _, Or.inl ⟨h3, fun j => rfl⟩, by rw [e]; exact h4, Eventually.of_forall fun j => ?_⟩
    rw [e]
    rfl
  | beforeJump i =>
    obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inl rfl))
    refine ⟨I, τ, Or.inr ⟨h1, I, 0, zero_le_one, h2, Eventually.of_forall fun j => rfl⟩, (G0.last τ h1).ne, h3.mono fun j hj => ?_⟩
    simp only [requestStep, hj, Option.getD_some]
  | afterJump i =>
    obtain ⟨I, τ, -, h1, h2, h3⟩ := designated_limit g hv hf hq (i := i) (h.mono fun j hj => hj.2.2 i (Or.inr rfl))
    refine ⟨fun j => I j + 1, τ, Or.inr ⟨h1, I, 1, le_rfl, h2, Eventually.of_forall fun j => rfl⟩, (G0.last τ h1).ne, h3.mono fun j hj => ?_⟩
    simp only [requestStep, hj, Option.map_some, Option.getD_some]

theorem top_of {v : S12.PrimaryNode} {τ : ℝ≥0} (h : (τ : ℝ) ≤ (life v).toReal) : τ ≤ top v := by
  rw [top, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]; linarith

/-- An existing state has a time before the end of the life. -/
theorem end_life (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {n : S12.Address} (hf : P873.Follows p ω n a)
    {f : ℕ → ℕ} {s : ℝ≥0} (hs : End p ω a v f s) (h : ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n (f j)).isSome) :
    (s : ℝ) ≤ (life v).toReal := by
  refine le_of_tendsto_of_tendsto (hs.tendsto g hv) (node_parts g.scale hv (g.node a) (g.life a v hv)).2.1 ?_
  filter_upwards [h, hf, (T_atTop g.scale).eventually_gt_atTop 0] with j h2 h3 h4
  have h5 := state_length h2
  rw [trace_same h3] at h5
  exact (div_le_div_iff_of_pos_right h4).2 (by exact_mod_cast h5)

theorem jump_at (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {σ : ℝ≥0} (h1 : σ ≤ top v)
    (h0 : G (path v) σ ≠ 0) : ∃ I, At p ω a v I σ := by
  obtain ⟨I, n, h, -⟩ := jump_kid g hv h1 h0
  exact ⟨I, h⟩

/-- **A jump inside of a sweep.** -/
theorem sweep_step (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hm : Quiet (p.limit ω) m) (hl : P1311.Legal p ω m h)
    {i : ℕ} {n : S12.Address} {t u : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) :
    ∃ a v σ I, (p.limit ω).tree a = .inr v ∧ σ ≤ top v ∧ G (path v) σ ≠ 0 ∧ At p ω a v I σ ∧
      ∀ᶠ j in atTop, ∀ e, (requestTrace (p.finite j ω) a)[I j]? = some e →
        range e.child.dart ⊆ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)).ownedDarts ∧
        e.child.cell ⊆ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)).cell := by
  have hq := hl.positive
  have hV := hl.at hr
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  have G0 := node_good hG ha
  obtain ⟨f, s, hf1, -, hf2⟩ := end_of g hG ha hf hq hm (hV.mono fun j hj => hj.2.2.2.1)
  obtain ⟨k, τ, hk1, -, hk2⟩ := end_of g hG ha hf hq hm (hV.mono fun j hj => hj.2.2.2.2.1)
  have hτ : (τ : ℝ) ≤ (life v).toReal := end_life g ha hf hk1 (by
    filter_upwards [hV, hk2] with j h1 h2
    rw [← h2]; exact h1.2.2.1)
  have hlt : ∀ᶠ j in atTop, f j < k j := by
    filter_upwards [hV, hf2, hk2] with j h1 h2 h3
    rw [← h2, ← h3]; exact h1.2.2.2.2.2.1
  have hst : s ≤ τ := by
    rw [← NNReal.coe_le_coe]
    refine le_of_tendsto_of_tendsto (hf1.tendsto g ha) (hk1.tendsto g ha) ?_
    filter_upwards [hlt, (T_atTop g.scale).eventually_gt_atTop 0] with j h1 h2
    exact (div_le_div_iff_of_pos_right h2).2 (by exact_mod_cast h1.le)
  obtain ⟨σ, I, h1, h2, h3, h4⟩ : ∃ σ I, σ ≤ top v ∧ G (path v) σ ≠ 0 ∧ At p ω a v I σ ∧ ∀ᶠ j in atTop, f j ≤ I j ∧ I j < k j := by
    rcases hst.lt_or_eq with h1 | rfl
    · obtain ⟨σ, ⟨h2, h3⟩, h4⟩ := G0.jumps h1 hτ
      have h5 : σ ≤ top v := top_of ((NNReal.coe_le_coe.2 h3.le).trans hτ)
      obtain ⟨I, hI⟩ := jump_at g ha h5 h4
      refine ⟨σ, I, h5, h4, hI, ?_⟩
      filter_upwards [lt_ev g tendsto_id (hf1.tendsto g ha) (at_tendsto g ha hI) (NNReal.coe_lt_coe.2 h2),
        lt_ev g tendsto_id (at_tendsto g ha hI) (hk1.tendsto g ha) (NNReal.coe_lt_coe.2 h3)] with j q1 q2
      exact ⟨q1.le, q2⟩
    · by_cases h0 : G (path v) s = 0
      · obtain ⟨-, q1⟩ := hf1.resolve_right fun h => h.1 h0
        obtain ⟨-, q2⟩ := hk1.resolve_right fun h => h.1 h0
        obtain ⟨j, hj⟩ := hlt.exists
        rw [q1, q2] at hj; omega
      · obtain ⟨-, I, c, hc, q1, q2⟩ := hf1.resolve_left fun h => h0 h.1
        obtain ⟨-, I', c', hc', q1', q2'⟩ := hk1.resolve_left fun h => h0 h.1
        refine ⟨s, I, top_of hτ, h0, q1, ?_⟩
        filter_upwards [q2, q2', q1.same g ha q1', hlt] with j w1 w2 w3 w4
        omega
  refine ⟨a, v, σ, I, ha, h1, h2, h3, ?_⟩
  filter_upwards [h4, hf2, hk2, hf] with j q1 q2 q3 q4 e he
  constructor
  · intro d hd
    refine ⟨e, ?_, hd⟩
    change e ∈ ((mosaicTrace (p.finite j ω) n).drop (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).take
      (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u - requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)
    rw [q2, q3, trace_same q4]
    refine List.mem_of_getElem? (i := I j - f j) ?_
    rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' q1.1]
    exact he
  · rw [sweep_eq q4, q2, q3]
    exact fun y hy => ⟨I j, e, q1.1, q1.2, he, Or.inl hy⟩

/-- **A jump after a stop.** -/
theorem terminal_step (g : Base p ω) (hG : ∀ A, Good (val (p.limit ω) A)) (hm : Quiet (p.limit ω) m) (hl : P1311.Legal p ω m h)
    {i : ℕ} {n : S12.Address} {t : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.terminal n t)) :
    ∃ a v σ I, (p.limit ω).tree a = .inr v ∧ σ ≤ top v ∧ G (path v) σ ≠ 0 ∧ At p ω a v I σ ∧
      ∀ᶠ j in atTop, ∀ e, (requestTrace (p.finite j ω) a)[I j]? = some e →
        range e.child.dart ⊆ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)).ownedDarts ∧
        e.child.cell ⊆ (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)).cell := by
  have hq := hl.positive
  have hV := hl.at hr
  obtain ⟨a, v, ha, hf⟩ := follow g n (hV.mono fun j hj => P1311.state_caller hj.2.1)
  have G0 := node_good hG ha
  obtain ⟨f, s, hf1, hne, hf2⟩ := end_of g hG ha hf hq hm (hV.mono fun j hj => hj.2.2.2.1)
  have hst : ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n (f j)).isSome := by
    filter_upwards [hV, hf2] with j h1 h2
    rw [← h2]; exact h1.2.1
  have hs : (s : ℝ) < (life v).toReal := (end_life g ha hf hf1 hst).lt_of_ne hne
  have hs' : s < (life v).toNNReal := NNReal.coe_lt_coe.1 hs
  obtain ⟨σ, ⟨h2, h3⟩, h4⟩ := G0.jumps hs' le_rfl
  have h5 : σ ≤ top v := top_of (NNReal.coe_le_coe.2 h3.le)
  obtain ⟨I, hI⟩ := jump_at g ha h5 h4
  refine ⟨a, v, σ, I, ha, h5, h4, hI, ?_⟩
  filter_upwards [lt_ev g tendsto_id (hf1.tendsto g ha) (at_tendsto g ha hI) (NNReal.coe_lt_coe.2 h2), hf2, hf, hst] with j q1 q2 q3 q4 e he
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 q4
  obtain ⟨c, hc⟩ := P1311.state_caller q4
  have he' : (mosaicTrace (p.finite j ω) n)[I j]? = some e := by rw [trace_same q3]; exact he
  constructor
  · change _ ⊆ ((mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).map fun z => range z.disk.dart).getD ∅
    rw [q2, hy]
    obtain ⟨w, hw, hw'⟩ : ∃ w, mosaicState (p.finite j ω) n (I j) = some w ∧ range e.child.dart ⊆ range w.disk.dart := by
      obtain ⟨z, hz, -, -, hsp, -⟩ := P872.step_data hc he'
      exact ⟨z, hz, hsp.child⟩
    exact hw'.trans (P872.state_anti hc q1.le hy hw).2
  · change _ ⊆ ((mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).map (fun z : PeelState (ST1.representative (p.finite j ω).2.1.1.1) => z.disk.cell)).getD ∅
    rw [q2, hy]
    have hy' := hy
    rw [P873.state_same q3] at hy'
    obtain ⟨w, -, h6, h7⟩ := P1484.child_sub q3 q1.le hy' he
    exact h6.trans h7

end CriticalFK.P1160

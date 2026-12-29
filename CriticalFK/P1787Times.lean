import CriticalFK.P1787Path
import CriticalFK.P1692Parts
import CriticalFK.P1693Dense

/-! P1787: the limiting times of the requests of a named caller of a repaired run; which symbols stand at the ends; side lengths at the ends. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1787
open S08 I01 P1153 P1159 P1163 P560 P1695 P1694

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {val : MosaicTime → ℝ≥0}

/-- The step of a request at the size j. -/
abbrev at_ (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (e : S12.Address) (y : MosaicTime) (j : ℕ) : ℕ :=
  requestStep (x j) (P j) (reqs c) (m j) e y

theorem clock (S : Spot c P x m t C e a v) : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  exact T_atTop (p := seqData P x t H) g.scale

theorem desig (S : Spot c P x m t C e a v) {i : ℕ} (hs : ∀ n, (designatedStep (x n) (P n) (reqs c) (m n) e i).isSome) :
    ∃ τ : ℝ≥0, Tendsto (fun n => (((designatedStep (x n) (P n) (reqs c) (m n) e i).getD 0 : ℕ) : ℝ) / F05.peelingTime (P n)) atTop (𝓝 τ) := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  obtain ⟨u, hu, -, -⟩ := S.run.marks
  obtain ⟨I, τ, -, h1, h2, h3⟩ := P1374.designated_limit (p := seqData P x t H) (ω := ()) g (n := e) S.node S.spot
    (positive_of S.run.run.real) (m := u) (i := i) (by
      filter_upwards [hu] with n hn
      have := hs n
      rwa [designated_congr hn] at this)
  refine ⟨τ, (P1374.at_tendsto g S.node h2 : Tendsto (fun j => (I j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (τ : ℝ))).congr' ?_⟩
  filter_upwards [hu, h3] with n hn h5
  have h5 : designatedStep (x n) (P n) (reqs c) u e i = some (I n) := h5
  rw [designated_congr hn, h5]; rfl

/-- The step whose limit is taken: a cut after a jump is replaced by the cut before it. -/
def base (y : MosaicTime) : MosaicTime := match y with
  | .afterJump i => .beforeJump i
  | y => y

/-- The limiting time, 0 if there is none. -/
def lim (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (e : S12.Address) (y : MosaicTime) : ℝ≥0 :=
  if h : ∃ τ : ℝ≥0, Tendsto (fun j => (at_ c P x m e (base y) j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 τ) then h.choose else 0

theorem lim_spec {y : MosaicTime} (h : ∃ τ : ℝ≥0, Tendsto (fun j => (at_ c P x m e (base y) j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 τ)) :
    Tendsto (fun j => (at_ c P x m e (base y) j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (lim c P x m e y)) := by
  unfold lim; rw [dite_eq_left h]; exact h.choose_spec

theorem lim_start : lim c P x m e .start = 0 := by
  have h : Tendsto (fun j => (at_ c P x m e (base .start) j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 ((0 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr fun j => by simp [at_, base, requestStep]
  exact time_unique (lim_spec ⟨0, h⟩) h

theorem lim_cut (i : ℕ) : lim c P x m e (.beforeJump i) = lim c P x m e (.afterJump i) := rfl

/-- **All times converge.** -/
theorem times (S : Spot c P x m t C e a v) : Times c P x m e (lim c P x m e) := by
  intro y hy
  have hv := fun n => uses_valid (S.run.run.real n) hy
  have hT := clock S
  cases y with
  | stop => exact absurd rfl (hv 0).2.1
  | start =>
    rw [lim_start]
    exact tendsto_const_nhds.congr fun j => by simp [requestStep]
  | beforeJump i => exact lim_spec (y := .beforeJump i) (desig S fun n => (hv n).2.2 i (.inl rfl))
  | afterJump i =>
    have h1 := lim_spec (y := .afterJump i) (desig S fun n => (hv n).2.2 i (.inr rfl))
    have h2 := h1.add (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hT)
    rw [add_zero] at h2
    refine h2.congr fun n => ?_
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 ((hv n).2.2 i (.inr rfl))
    simp only [at_, base, requestStep, hs, Option.map_some, Option.getD_some]
    push_cast; ring
  | mark lo hi k =>
    obtain ⟨u, -, hu, -⟩ := S.run.marks
    have h1 := time_lim hu (.mark lo hi k)
    have h0 : 0 ≤ mosaicTime u (.mark lo hi k) := ge_of_tendsto' h1 fun n => ((hv n).1.1.trans (hv n).1.2.2.1.le)
    refine lim_spec (y := .mark lo hi k) ⟨⟨_, h0⟩, ?_⟩
    have h2 : Tendsto (fun n => 1 / F05.peelingTime (P n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hT
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by have h3 := h1.sub h2; rw [sub_zero] at h3; exact h3) h1 ?_ ?_
    · filter_upwards [hT.eventually_gt_atTop 0] with n hn
      simp only [at_, base, requestStep]
      have h3 := Nat.lt_floor_add_one (F05.peelingTime (P n) * mosaicTime (m n) (.mark lo hi k))
      rw [le_div_iff₀ hn, sub_mul, one_div, inv_mul_cancel₀ hn.ne']
      linarith
    · filter_upwards [hT.eventually_gt_atTop 0] with n hn
      simp only [at_, base, requestStep]
      rw [div_le_iff₀ hn]
      exact (Nat.floor_le (mul_nonneg hn.le ((hv n).1.1.trans (hv n).1.2.2.1.le))).trans_eq (mul_comm _ _)

/-! Symbols at the ends, for one map. -/
section one
variable {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem apart_of (h : c.Realized x P m) {i i' : ℕ} {r r'} (hi : (reqs c)[i]? = some r) (hi' : (reqs c)[i']? = some r') (hne : i ≠ i') :
    MosaicPiece.Separate (readMosaicPiece x P (reqs c) m i r) (readMosaicPiece x P (reqs c) m i' r') :=
  (P865.adm_of h.1).separate i r i' r' hi hi' hne

theorem apart_sweeps (h : c.Realized x P m) {i i' : ℕ} {y z y' z'} (hi : (reqs c)[i]? = some (.sweep e y z))
    (hi' : (reqs c)[i']? = some (.sweep e y' z')) (hne : i ≠ i') :
    requestStep x P (reqs c) m e z ≤ requestStep x P (reqs c) m e y' ∨ requestStep x P (reqs c) m e z' ≤ requestStep x P (reqs c) m e y := by
  have := apart_of h hi hi' hne
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
  rcases this rfl with h | h | ⟨h, -⟩
  exacts [.inl h, .inr h, absurd h (by simp [MosaicRequest.isJump])]

theorem apart_terminal (h : c.Realized x P m) {i i' : ℕ} {y z s} (hi : (reqs c)[i]? = some (.sweep e y z))
    (hi' : (reqs c)[i']? = some (.terminal e s)) : requestStep x P (reqs c) m e z ≤ requestStep x P (reqs c) m e s := by
  have := apart_of h hi hi' (by rintro rfl; rw [hi] at hi'; cases hi')
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
  exact this rfl

theorem one_terminal (h : c.Realized x P m) {i i' : ℕ} {s s'} (hi : (reqs c)[i]? = some (.terminal e s))
    (hi' : (reqs c)[i']? = some (.terminal e s')) : i = i' := by
  by_contra hne
  have := apart_of h hi hi' hne
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at this
  exact this rfl

theorem apart_jump (h : c.Realized x P m) {i k s : ℕ} {y z} (hi : (reqs c)[i]? = some (.sweep e y z))
    (hd : designatedStep x P (reqs c) m e k = some s) :
    requestStep x P (reqs c) m e z ≤ s ∨ s + 1 ≤ requestStep x P (reqs c) m e y := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := P1692.designated_piece hd
  have := apart_of h hi h1 (by rintro rfl; rw [hi] at h1; cases h1; cases h3)
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request, h4, h5] at this
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at h3 <;>
    simp only [MosaicRequest.isJump, MosaicRequest.address, Bool.false_eq_true, false_and, or_false] at this h2 <;> exact this h2.symm

theorem stop_jump (h : c.Realized x P m) {i k s : ℕ} {y} (hi : (reqs c)[i]? = some (.terminal e y))
    (hd : designatedStep x P (reqs c) m e k = some s) : s + 1 ≤ requestStep x P (reqs c) m e y := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := P1692.designated_piece hd
  have := apart_of h hi h1 (by rintro rfl; rw [hi] at h1; cases h1; cases h3)
  unfold MosaicPiece.Separate at this
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request, h5] at this
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at h3 <;>
    simp only [MosaicRequest.address] at this h2 <;> exact this h2

theorem sweep_lt (h : c.Realized x P m) {i : ℕ} {y z} (hi : (reqs c)[i]? = some (.sweep e y z)) :
    requestStep x P (reqs c) m e y < requestStep x P (reqs c) m e z ∧ requestStep x P (reqs c) m e z ≤ (mosaicTrace x e).length := by
  have hv := h.1.2.1 _ (List.mem_of_getElem? (piece_at (x := x) (P := P) (m := m) hi))
  exact ⟨hv.2.2.2.2.2.1, P1693.state_le hv.2.2.1⟩

theorem sweep_begins (h : c.Realized x P m) {i : ℕ} {y z} (hi : (reqs c)[i]? = some (.sweep e y z)) : Begins y ∧ Ends z := by
  have h1 := (sweep_lt h hi).1
  have v1 := uses_valid h (uses_left hi)
  have v2 := uses_valid h (uses_right hi)
  constructor
  · cases y with
    | stop => exact v1.2.1 rfl
    | beforeJump k =>
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (v1.2.2 k (.inl rfl))
      have h2 := apart_jump h hi hs
      simp only [requestStep, hs, Option.getD_some] at h1 h2
      omega
    | _ => trivial
  · cases z with
    | stop => exact v2.2.1 rfl
    | start => simp [requestStep] at h1
    | afterJump k =>
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (v2.2.2 k (.inr rfl))
      have h2 := apart_jump h hi hs
      simp only [requestStep, hs, Option.map_some, Option.getD_some] at h1 h2
      omega
    | _ => trivial

theorem stop_begins (h : c.Realized x P m) {i : ℕ} {y} (hi : (reqs c)[i]? = some (.terminal e y)) : Begins y := by
  have v1 := uses_valid h (.inr (.inr (List.mem_of_getElem? hi)) : Uses (reqs c) e y)
  cases y with
  | stop => exact v1.2.1 rfl
  | beforeJump k =>
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (v1.2.2 k (.inl rfl))
    have h2 := stop_jump h hi hs
    simp only [requestStep, hs, Option.getD_some] at h2
    omega
  | _ => trivial

theorem designated_lt {i s : ℕ} (h : designatedStep x P (reqs c) m e i = some s) : s < (mosaicTrace x e).length := by
  have key : ∀ ε f k, (mosaicJumpIndices x e P ε f)[k]? = some s → s < (mosaicTrace x e).length := fun ε f k hs =>
    List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? hs)).1
  unfold designatedStep at h
  split at h
  · split_ifs at h; exact key _ _ _ h
  · split_ifs at h; exact key _ _ _ h
  · split_ifs at h; exact key _ _ _ h
  · cases h
end one

/-! Side lengths along the run. -/

/-- The side lengths of the caller at a. -/
def sides (x : ℕ → PalmSample) (a : S12.Address) (j n : ℕ) : SideLengths :=
  ((finiteCaller (x j) a).map fun d => P661.callerSides (x j).2.1 d n).getD ⟨0, 0⟩

theorem quiet_lim (S : Spot c P x m t C e a v) {θ : ℝ≥0} (h0 : G (path v) θ = 0) {n : ℕ → ℕ}
    (hn : Tendsto (fun j => (n j : ℝ) / F05.peelingTime (P j)) atTop (𝓝 θ)) :
    Tendsto (fun j => vec (P j) (sides x a j (n j))) atTop (𝓝 (path v θ)) := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, h⟩ := quiet_state g S.node h0 (half_pos hε)
  filter_upwards [h, Metric.tendsto_nhds.1 hn ρ hρ, P1374.call_ev g (a := a) (v := v) S.node] with j h1 h2 ⟨d, hd⟩
  have hd : finiteCaller (x j) a = some d := hd
  have h3 := h1 d hd _ h2
  simp only [sides, hd]
  exact h3.trans_lt (half_lt_self hε)

theorem jump_lim (S : Spot c P x m t C e a v) (T : Times c P x m e val) {i : ℕ} {y} (hy : Uses (reqs c) e y)
    (hi : y = .beforeJump i ∨ y = .afterJump i) : Tendsto (fun j => vec (P j) (sides x a j (at_ c P x m e y j))) atTop
      (𝓝 (if y = .beforeJump i then Function.leftLim (fun s => path v s) (val y) else path v (val y))) := by
  obtain ⟨H, I, hA, h0, hd⟩ := jump_time S T hy hi
  obtain ⟨-, g, -⟩ := (⟨H, SeqBase_of P x t H S.run.run.fine.good S.run.run.seq⟩ : ∃ H, P1374.Base (seqData P x t H) () ∧ _)
  have g : P1374.Base (seqData P x t H) () := (SeqBase_of P x t H S.run.run.fine.good S.run.run.seq).1
  have hev : ∀ᶠ j in atTop, ∃ e, (requestTrace (x j) a)[I j]? = some e := by
    filter_upwards [hd, S.spot] with j h1 h2
    have := designated_lt h1
    rw [P1374.trace_same h2] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ρ, hρ, h⟩ := jump_state g S.node h0 hA hev (half_pos hε)
  filter_upwards [h, Metric.tendsto_nhds.1 (T y hy) ρ hρ, P1374.call_ev g (a := a) (v := v) S.node, hd] with j h1 h2 ⟨d, hd⟩ h4
  have hd : finiteCaller (x j) a = some d := hd
  have h3 := h1 d hd _ h2
  simp only [sides, hd]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rcases hi with rfl | rfl
  · rw [ite_eq_left rfl]; exact h3.1 (by simp [requestStep, h4])
  · rw [ite_eq_right (by simp)]; exact h3.2 (by simp [requestStep, h4])

theorem mark_quiet (S : Spot c P x m t C e a v) (T : Times c P x m e val) {lo hi : ℚ} {k : ℕ} (hy : Uses (reqs c) e (.mark lo hi k)) :
    G (path v) (val (.mark lo hi k)) = 0 ∧ 0 < val (.mark lo hi k) := by
  obtain ⟨u, -, hu, hq⟩ := S.run.marks
  obtain ⟨h1, h2⟩ := mark_time S T hu hy
  have h3 := (hq.quiet lo hi k h2 a v S.node).1
  rw [← h1, Real.toNNReal_coe] at h3
  refine ⟨h3, pos_iff_ne_zero.2 fun h => (hq.inner lo hi k h2).1 ?_⟩
  rw [← h1, h]; rfl

theorem start_zero (T : Times c P x m e val) (hy : Uses (reqs c) e .start) : val .start = 0 :=
  time_unique (T _ hy) (tendsto_const_nhds.congr fun j => by simp [requestStep])

/-- **At a beginning the sides tend to the value of the route.** -/
theorem begin_lim (S : Spot c P x m t C e a v) (T : Times c P x m e val) {y} (hy : Uses (reqs c) e y) (hb : Begins y) :
    Tendsto (fun j => vec (P j) (sides x a j (at_ c P x m e y j))) atTop (𝓝 (path v (val y))) := by
  cases y with
  | stop | beforeJump => cases hb
  | start => exact quiet_lim S (by rw [start_zero T hy]; exact G_zero _) (T _ hy)
  | mark lo hi k => exact quiet_lim S (mark_quiet S T hy).1 (T _ hy)
  | afterJump i => simpa using jump_lim S T hy (.inr rfl)

/-- **At an end the sides tend to the left limit of the route.** -/
theorem end_lim (S : Spot c P x m t C e a v) (T : Times c P x m e val) {y} (hy : Uses (reqs c) e y) (hb : Ends y) :
    Tendsto (fun j => vec (P j) (sides x a j (at_ c P x m e y j))) atTop (𝓝 (Function.leftLim (fun s => path v s) (val y))) := by
  cases y with
  | stop | start | afterJump => cases hb
  | mark lo hi k =>
    obtain ⟨H, g, -⟩ := S.run.run.base
    rw [no_hidden g S.node (mark_quiet S T hy).1]
    exact quiet_lim S (mark_quiet S T hy).1 (T _ hy)
  | beforeJump i => simpa using jump_lim S T hy (.inl rfl)

theorem time_pos (S : Spot c P x m t C e a v) (T : Times c P x m e val) {y} (hy : Uses (reqs c) e y) (h1 : y ≠ .start) (h2 : y ≠ .stop) :
    0 < val y := by
  cases y with
  | stop => exact absurd rfl h2
  | start => exact absurd rfl h1
  | mark lo hi k => exact (mark_quiet S T hy).2
  | beforeJump i | afterJump i =>
    obtain ⟨-, -, -, h0, -⟩ := jump_time S T hy (by first | exact .inl rfl | exact .inr rfl)
    exact pos_iff_ne_zero.2 fun h => h0 (by rw [h]; exact G_zero _)

/-- No requested time is the lifetime. -/
theorem time_life (S : Spot c P x m t C e a v) (T : Times c P x m e val) {y} (hy : Uses (reqs c) e y)
    (hle : (val y : ℝ) ≤ (life v).toReal) (hG : P1160.Good (P1311.start (t []), P1160.part v)) : (val y : ℝ) < (life v).toReal := by
  refine hle.lt_of_ne fun h => ?_
  cases y with
  | stop => exact (uses_valid (S.run.run.real 0) hy).2.1 rfl
  | start =>
    rw [start_zero T hy] at h
    exact (ENNReal.toReal_pos hG.life_pos.ne' hG.life_top).ne h
  | mark lo hi k =>
    obtain ⟨u, -, hu, hq⟩ := S.run.marks
    obtain ⟨h1, h2⟩ := mark_time S T hu hy
    exact (hq.quiet lo hi k h2 a v S.node).2 (h1.symm.trans h)
  | beforeJump i | afterJump i =>
    obtain ⟨-, -, -, h0, -⟩ := jump_time S T hy (by first | exact .inl rfl | exact .inr rfl)
    exact (hG.last _ h0).ne h

end CriticalFK.P1787
#print axioms CriticalFK.P1787.times
#print axioms CriticalFK.P1787.begin_lim
#print axioms CriticalFK.P1787.end_lim
#print axioms CriticalFK.P1787.time_life

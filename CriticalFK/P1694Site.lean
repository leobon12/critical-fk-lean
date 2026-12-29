import CriticalFK.P1694Eval
import CriticalFK.P1693Mode
import CriticalFK.P1579

/-! P1694: the entry of a terminal along one run. The entry is a stopped caller (`Site`), or the fresh caller itself (`P1694Fresh`).
The first node of the entry: birth, signs, source, duration. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

section
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem sign_block (b : Fin c.blocks) {k i : ℕ} {n t} (hk : (compiledLayout c b).terminals[k]? = some i)
    (hr : (reqs c)[i]? = some (.terminal n t)) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    cutSign c x P m (some b) k = terminalSign x (piece c x P m i (.terminal n t)) := by
  obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hk
  have h0 : (blockDisks (actualBlockAtom c b x P m))[k]? = some ((actualBlockAtom c b x P m).2 ⟨k, hl⟩, (false, k, 0)) := by
    unfold blockDisks
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hl), List.getElem?_ofFn, dite_eq_left hl]
  have h1 := (List.getElem?_eq_some_iff.1 h0).1
  have h2 : blockDiskAt (actualBlockAtom c b x P m) k = ((actualBlockAtom c b x P m).2 ⟨k, hl⟩, (false, k, 0)) := by
    unfold blockDiskAt; rw [h0]; rfl
  unfold cutSign
  dsimp only
  rw [ite_eq_right (not_le.2 h1)]
  simp only [h2, Bool.false_eq_true, ite_false, hk, P1159.piece_at hr, Option.bind_eq_bind, Option.bind_some]

theorem sign_none {i ι : ℕ} {n t} (hi : ι.unpair.1 = i) (h2 : ι.unpair.2 = 0) (hg : ∀ g ∈ c.groups, i ∉ g)
    (hr : (reqs c)[i]? = some (.terminal n t)) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    cutSign c x P m none ι = terminalSign x (piece c x P m i (.terminal n t)) := by
  unfold cutSign
  dsimp only
  rw [hi, h2, ite_eq_right (by push Not; exact ⟨hg, rfl⟩), P1159.piece_at hr]
  rfl

/-- Entry and signs of a terminal index belong to one request. -/
theorem read_both (hx : c.Realized x P m) {b : Option (Fin c.blocks)} {ι : ℕ} (h : TermIndex c b ι) :
    ∃ i n t, (reqs c)[i]? = some (.terminal n t) ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal n t)) ∧
        cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal n t)) := by
  cases b with
  | some b =>
    have hk : (compiledLayout c b).terminals[ι]? = some ((compiledLayout c b).terminals[ι]'h) := List.getElem?_eq_getElem h
    obtain ⟨-, h1⟩ := P1118.terminal_group hx (P1118.layout_terminal (List.getElem_mem h))
    unfold retainedTerminal at h1
    split at h1
    · rename_i n t hr
      exact ⟨_, n, t, hr, fun x P m => ⟨term_block b hk hr x P m, sign_block b hk hr x P m⟩⟩
    · cases h1
  | none =>
    obtain ⟨h2, hg, n, t, hr⟩ := h
    exact ⟨_, n, t, hr, fun x P m => ⟨term_none rfl h2 hg hr x P m, sign_none rfl h2 hg hr x P m⟩⟩
end

/-- The entry number (b, ι) is the caller ca stopped in the state z. -/
def Stops (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (e : S12.Address) (s : MosaicTime)
    (b : Option (Fin c.blocks)) (ι j : ℕ) (ca : FanCaller (ST1.representative (x j).2.1.1.1)) (z : PeelState (ST1.representative (x j).2.1.1.1)) :
    Prop :=
  mosaicCaller (x j) e = some ca ∧ P872.before (P872.start (x j).2.1 ca) (callerTrace (x j).2.1 ca) (stp c P x m e s j) = some z ∧
    cutEntry c (x j) (P j) (m j) b ι = some (P1291.stopped (x := (x j).2.1) ca z)

/-- One run; the entry (b, ι) is the caller at the address a of the limit tree, stopped at the limiting time θ. -/
structure Site (c : FiniteChartCode) (P : ℕ → ℝ) (x : ℕ → PalmSample) (m : ℕ → MosaicMarks) (t : S12.PrimaryInput) (C : ChartCut c)
    (i : ℕ) (e : S12.Address) (s : MosaicTime) (a : S12.Address) (v : S12.PrimaryNode) (b : Option (Fin c.blocks)) (ι : ℕ) (θ : ℝ≥0) : Prop where
  ctx : Ctx c P x m t C i e s a v
  idx : TermIndex c b ι
  time : Tendsto (fun j => (stp c P x m e s j : ℝ) / F05.peelingTime (P j)) V (𝓝 θ)
  early : (θ : ℝ) < (life v).toReal
  stops : ∀ᶠ j in (V : Filter ℕ), ∃ ca z, Stops c P x m e s b ι j ca z

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

theorem Stops.valid (h : Run c P x m t C) {j : ℕ} {ca z} (hs : Stops c P x m e s b ι j ca z) : CriticalFK.P656.CallerValid ca :=
  (P1291.mosaic_good (P1696.Run.bit h j) hs.1).1

/-- The first node of the entry, for finite maps. -/
def rootAt (P : ℕ → ℝ) (x : ℕ → PalmSample) (j : ℕ) (d : FanCaller (ST1.representative (x j).2.1.1.1)) : S12.PrimaryNode :=
  callerNode (x j).2.1 d (Encodable.encode ([] : S12.Address)) (P j) (pairAreaUnit (P j))

/-- **The first node of the entry is there, and is the limit of the finite ones.** -/
theorem Site.root (K : Site c P x m t C i e s a v b ι θ) : ∃ w, C.2.2 b ι [] = .inr w ∧
    ∀ (n : ℕ → S12.PrimaryNode), (∀ᶠ j in (V : Filter ℕ), ∀ ca z, Stops c P x m e s b ι j ca z → n j = rootAt P x j (P1291.stopped (x := (x j).2.1) ca z)) →
      Tendsto n V (𝓝 w) := by
  have h1 := (tendsto_pi_nhds.1 (entry_lim K.ctx.run b ι)) []
  have h2 : ∀ᶠ j in (V : Filter ℕ), ∃ ca z, Stops c P x m e s b ι j ca z ∧ (((cutEntry c (x j) (P j) (m j) b ι).map
      fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary) [] = .inr (rootAt P x j (P1291.stopped (x := (x j).2.1) ca z)) := by
    filter_upwards [K.stops] with j ⟨ca, z, hs⟩
    exact ⟨ca, z, hs, by rw [hs.2.2]; rfl⟩
  cases hw : C.2.2 b ι [] with
  | inl u =>
    rw [hw] at h1
    obtain ⟨j, h3, ca, z, -, h4⟩ := ((h1.eventually (isOpen_range_inl.mem_nhds ⟨u, rfl⟩)).and h2).exists
    obtain ⟨u', h3⟩ := h3
    rw [h4] at h3; cases h3
  | inr w =>
    refine ⟨w, rfl, fun n hn => ?_⟩
    rw [hw] at h1
    refine (Topology.IsOpenEmbedding.inr.toIsEmbedding.tendsto_nhds_iff).2 (h1.congr' ?_)
    filter_upwards [hn, h2] with j h3 ⟨ca, z, hs, h4⟩
    rw [Function.comp, h3 ca z hs]; exact h4

/-- A choice of the finite nodes. -/
theorem Site.nodes (K : Site c P x m t C i e s a v b ι θ) : ∃ (ca : ∀ j, FanCaller (ST1.representative (x j).2.1.1.1))
    (z : ∀ j, PeelState (ST1.representative (x j).2.1.1.1)), (∀ᶠ j in (V : Filter ℕ), Stops c P x m e s b ι j (ca j) (z j)) ∧
      ∀ w, C.2.2 b ι [] = .inr w → Tendsto (fun j => rootAt P x j (P1291.stopped (x := (x j).2.1) (ca j) (z j))) V (𝓝 w) := by
  have hne : ∀ j, Nonempty (FanCaller (ST1.representative (x j).2.1.1.1) × PeelState (ST1.representative (x j).2.1.1.1)) := fun j => by
    obtain ⟨d, hd⟩ := P1159.caller_at K.ctx.run.real K.ctx.req j
    exact ⟨d, P872.start (x j).2.1 d⟩
  have hf : ∀ j, ∃ q : FanCaller (ST1.representative (x j).2.1.1.1) × PeelState (ST1.representative (x j).2.1.1.1),
      (∃ ca z, Stops c P x m e s b ι j ca z) → Stops c P x m e s b ι j q.1 q.2 := fun j => by
    by_cases h : ∃ ca z, Stops c P x m e s b ι j ca z
    · obtain ⟨ca, z, h⟩ := h; exact ⟨(ca, z), fun _ => h⟩
    · exact ⟨(hne j).some, fun h' => absurd h' h⟩
  choose q hq using hf
  refine ⟨fun j => (q j).1, fun j => (q j).2, K.stops.mono hq, fun w hw => ?_⟩
  obtain ⟨w', hw', h1⟩ := K.root
  cases hw.symm.trans hw'
  refine h1 _ ?_
  filter_upwards [K.stops.mono hq] with j hj ca z hs
  cases hj.1.symm.trans hs.1
  cases hj.2.1.symm.trans hs.2.1
  rfl

/-- **Birth, signs, source, duration of the first node of the entry.** -/
theorem Site.head (K : Site c P x m t C i e s a v b ι θ) {w} (hw : C.2.2 b ι [] = .inr w) :
    w.1 = Encodable.encode ([] : S12.Address) ∧ w.2.1 = false ∧ w.2.2.1 = false ∧ w.2.2.2.1 = 0 ∧ life w = ENNReal.ofReal ((life v).toReal - θ) := by
  obtain ⟨ca, z, hs, hl⟩ := K.nodes
  have hl := hl w hw
  have disc : ∀ {A : Type} [TopologicalSpace A] [T2Space A] (f : S12.PrimaryNode → A) (y : A), Continuous f →
      (∀ᶠ j in (V : Filter ℕ), f (rootAt P x j (P1291.stopped (x := (x j).2.1) (ca j) (z j))) = y) → f w = y := fun f y hf h =>
    tendsto_nhds_unique ((hf.tendsto w).comp hl) (tendsto_const_nhds.congr' (h.mono fun j hj => hj.symm))
  refine ⟨disc (fun w => w.1) _ (by fun_prop) (.of_forall fun _ => rfl), disc (fun w => w.2.1) _ (by fun_prop) (.of_forall fun _ => rfl),
    disc (fun w => w.2.2.1) _ (by fun_prop) (.of_forall fun _ => rfl), disc (fun w => w.2.2.2.1) _ (by fun_prop) (.of_forall fun _ => ?_), ?_⟩
  · simp [rootAt, callerNode, P1291.stopped]
  · obtain ⟨H, g, -⟩ := K.ctx.run.base
    obtain ⟨-, hlen, -⟩ := node_parts (p := seqData P x t H) (ω := ()) g.scale K.ctx.node (g.node a) (g.life a v K.ctx.node)
    have hlen : Tendsto (fun j => ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (life v).toReal) := hlen
    have h1 := ENNReal.tendsto_ofReal ((hlen.mono_left V_le).sub K.time)
    have h2 : Tendsto (fun j => life (rootAt P x j (P1291.stopped (x := (x j).2.1) (ca j) (z j)))) V (𝓝 (life w)) :=
      ((show Continuous fun w : S12.PrimaryNode => life w by fun_prop).tendsto w).comp hl
    refine tendsto_nhds_unique h2 (h1.congr' ?_)
    obtain ⟨δ, hδ, ht⟩ := tail_ev K.ctx
    filter_upwards [hs, along K.ctx.spot, along ht] with j hj hsp ⟨d, hd, hd', hle⟩
    cases hj.1.symm.trans hd'
    have hP := P163.clock_pos (K.ctx.run.big j)
    have hle' : stp c P x m e s j ≤ (callerTrace (x j).2.1 (ca j)).length := by
      have h3 : (stp c P x m e s j : ℝ) / F05.peelingTime (P j) ≤ (callerTrace (x j).2.1 (ca j)).length / F05.peelingTime (P j) := by linarith
      exact_mod_cast (div_le_div_iff_of_pos_right hP).1 h3
    change _ = ENNReal.ofReal (((callerTrace (x j).2.1 (P1291.stopped (x := (x j).2.1) (ca j) (z j))).length : ℝ) / F05.peelingTime (P j))
    rw [(P1579.stopped_all (hj.valid K.ctx.run) hj.2.1).2.1, Nat.cast_sub hle', sub_div, trace_mosaic hsp hj.1]

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.Site.head
#print axioms CriticalFK.P1694.read_both

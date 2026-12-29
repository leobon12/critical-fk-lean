import CriticalFK.P1787Cover

/-! P1787: the entry of the terminal of a named caller: its index, signs, duration, and its route, which is the route of the caller after the stop.
`P1694.route` is the same fact for trees with one more property (`Proper`), which is not needed here. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1787
open S08 I01 P1153 P1159 P1163 P560 P1695 P1694
open P1696 hiding reqs

/-- A terminal request has an index, for the entry and for the signs. -/
theorem spot_both {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {i : ℕ} {n t}
    (hr : (P1695.reqs c)[i]? = some (.terminal n t)) : ∃ b ι, TermIndex c b ι ∧ ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
      cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal n t)) ∧
        cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal n t)) := by
  by_cases hg : ∃ g ∈ c.groups, i ∈ g
  · obtain ⟨g, hg, hi⟩ := hg
    obtain ⟨b, hb⟩ := row_mem hx hg hi (q := .terminal i) (by
      unfold pieceRows retainedTerminal; rw [hr]; simp [MosaicRequest.isChunk, MosaicRequest.isSweep])
    have h1 : i ∈ (compiledLayout c b).terminals := by
      simp only [compiledLayout, List.mem_dedup, List.mem_filterMap]
      exact ⟨_, hb, rfl⟩
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h1
    exact ⟨some b, k, (List.getElem?_eq_some_iff.1 hk).1, fun x P m => ⟨term_block b hk hr x P m, sign_block b hk hr x P m⟩⟩
  · push Not at hg
    exact ⟨none, Nat.pair i 0, ⟨by simp, by simpa using hg, n, t, by simpa using hr⟩, fun x P m =>
      ⟨term_none (by simp) (by simp) hg hr x P m, sign_none (by simp) (by simp) hg hr x P m⟩⟩

/-- The entry has the sides of the caller after the stop. -/
theorem entry_sides {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hbit : x.2.2.2 = false) {i : ℕ} {n s} {d}
    (hd : terminalEntry x (piece c x P m i (.terminal n s)) = some d) (hne : callerTrace x.2.1 d ≠ []) :
    ∃ ca, mosaicCaller x n = some ca ∧ requestStep x P (P1695.reqs c) m n s < (callerTrace x.2.1 ca).length ∧
      (callerTrace x.2.1 d).length = (callerTrace x.2.1 ca).length - requestStep x P (P1695.reqs c) m n s ∧
      ∀ k, P661.callerSides x.2.1 d k = P661.callerSides x.2.1 ca (requestStep x P (P1695.reqs c) m n s + k) := by
  obtain ⟨ca, hc, h1, h2, -⟩ := entry_tail hbit hd hne
  refine ⟨ca, hc, h1, by rw [h2, List.length_drop], fun k => ?_⟩
  obtain ⟨ca', z, hc', hz, ⟨rfl, h0⟩ | rfl⟩ := P1665.entry_cases hd
  · cases hc.symm.trans hc'
    have h0 : requestStep x P (P1695.reqs c) m n s = 0 := h0
    rw [h0, Nat.zero_add]
  · cases hc.symm.trans hc'
    have hcv := (P1291.mosaic_good hbit hc).1
    have hz' : P872.before (P872.start x.2.1 ca) (callerTrace x.2.1 ca) (requestStep x P (P1695.reqs c) m n s) = some z := by
      rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz; exact hz
    obtain ⟨t', ht'⟩ : ∃ t', (P1291.stopped (x := x.2.1) ca z).target x.2.1 = some t' := by
      cases h2 : (P1291.stopped (x := x.2.1) ca z).target x.2.1 with
      | none => exact (hne (by simp [callerTrace, h2])).elim
      | some t' => exact ⟨t', rfl⟩
    exact P1291.stopped_sides hcv hz' ht' k

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {e a : S12.Address} {v : S12.PrimaryNode} {val : MosaicTime → ℝ≥0} {i : ℕ} {s : MosaicTime} {b : Option (Fin c.blocks)} {ι : ℕ}

/-- The entry of the terminal from some size on. -/
theorem entry_ev (S : Spot c P x m t C e a v) (hb : TermIndex c b ι)
    (hr : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e s))) :
    ∀ᶠ j in atTop, ∃ d ca, cutEntry c (x j) (P j) (m j) b ι = some d ∧ finiteCaller (x j) a = some ca ∧
      at_ c P x m e s j < (callerTrace (x j).2.1 ca).length ∧
      (callerTrace (x j).2.1 d).length = (callerTrace (x j).2.1 ca).length - at_ c P x m e s j ∧
      ∀ k, P661.callerSides (x j).2.1 d k = sides x a j (at_ c P x m e s j + k) := by
  obtain ⟨δ, hδ, hlong⟩ := S.run.run.long
  filter_upwards [hlong, S.spot] with j hl hj
  obtain ⟨d, hd, hlen⟩ := entry_long (S.run.run.big j) hδ (hl.2 b ι hb)
  have hne : callerTrace (x j).2.1 d ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; linarith
  obtain ⟨ca, hc, h1, h2, h3⟩ := entry_sides (P1696.Run.bit S.run.run j) ((hr _ _ _).symm.trans hd) hne
  have hc' : finiteCaller (x j) a = some ca := hj.symm.trans hc
  exact ⟨d, ca, hd, hc', h1, h2, fun k => by simp only [sides, hc', Option.map_some, Option.getD_some]; exact h3 k⟩

theorem entry_tree (S : Spot c P x m t C e a v) (b) (ι : ℕ) : Tendsto (fun j => (((cutEntry c (x j) (P j) (m j) b ι).map
    fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary) []) atTop (𝓝 (C.2.2 b ι [])) :=
  tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 S.run.run.cut.snd_nhds.snd_nhds b) ι) []

theorem len_lim (S : Spot c P x m t C e a v) :
    Tendsto (fun j => ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (life v).toReal) := by
  obtain ⟨H, g, -⟩ := S.run.run.base
  exact (node_parts (p := seqData P x t H) (ω := ()) g.scale S.node (g.node a) (g.life a v S.node)).2.1

/-- **The route after the stop.** -/
theorem tail_path (S : Spot c P x m t C e a v) (T : Times c P x m e val) (hi : (P1695.reqs c)[i]? = some (.terminal e s)) (hb : TermIndex c b ι)
    (hr : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e s))) (w : ℝ≥0) :
    path v (val s + w) = P1163.pathOf (C.2.2 b ι) w := by
  let φ : Unit ⊕ S12.PrimaryNode → S12.SidePath := Sum.elim (fun _ => stepWordPath 0 []) fun v => v.2.2.2.2.2.2.1
  have hφ : Continuous φ := continuous_const.sumElim (by fun_prop)
  have hW : Tendsto _ atTop (𝓝 (P1163.pathOf (C.2.2 b ι))) := (hφ.tendsto _).comp (entry_tree S b ι)
  have hB : {r | G (path v) (val s + r) ≠ 0}.Countable := (P1291.jump_times (path v)).preimage (add_right_injective (val s))
  refine (right_value hW hB (lt_add_one w) (right_shift (path v) (val s) w) fun r _ _ h3 => ?_).symm
  have h4 : G (path v) (val s + r) = 0 := by simpa using h3
  refine (quiet_lim S h4 (shift_lim S.run.run.big (clock S) (T s (.inr (.inr (List.mem_of_getElem? hi)))) r)).congr' ?_
  filter_upwards [entry_ev S hb hr] with j ⟨d, ca, h5, _, _, _, h6⟩
  have h7 : φ ((((cutEntry c (x j) (P j) (m j) b ι).map
      fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary) []) = P661.sidesPath (P j) (P661.callerSides (x j).2.1 d) := by
    rw [h5]; rfl
  rw [Function.comp, h7, P661.sidesPath_apply (S.run.run.big j), h6]; rfl

/-- The stop lies before the lifetime, and the entry has the rest of the duration. -/
theorem tail_life (S : Spot c P x m t C e a v) (T : Times c P x m e val) (hi : (P1695.reqs c)[i]? = some (.terminal e s)) (hb : TermIndex c b ι)
    (hr : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e s))) :
    (val s : ℝ) ≤ (life v).toReal ∧ life v = val s + rootDuration (C.2.2 b ι) := by
  have hy : Uses (P1695.reqs c) e s := .inr (.inr (List.mem_of_getElem? hi))
  have hev := entry_ev S hb hr
  have h1 : (val s : ℝ) ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto (T s hy) (len_lim S) ?_
    filter_upwards [hev, (clock S).eventually_gt_atTop 0] with j ⟨d, ca, _, h2, h3, _⟩ h4
    refine div_le_div_of_nonneg_right ?_ h4.le
    rw [show requestTrace (x j) a = callerTrace (x j).2.1 ca by simp [requestTrace, h2]]
    exact_mod_cast h3.le
  refine ⟨h1, ?_⟩
  let φ : Unit ⊕ S12.PrimaryNode → ℝ≥0∞ := Sum.elim (fun _ => 0) fun v => v.2.2.2.2.1
  have hφ : Continuous φ := continuous_const.sumElim (by fun_prop)
  have e1 : ∀ X : S12.PrimaryInput, rootDuration X = φ (X []) := fun X => by unfold rootDuration; cases X [] <;> rfl
  have h2 : Tendsto _ atTop (𝓝 (φ (C.2.2 b ι []))) := (hφ.tendsto _).comp (entry_tree S b ι)
  have h3 := ENNReal.tendsto_ofReal ((len_lim S).sub (T s hy))
  have h4 : rootDuration (C.2.2 b ι) = ENNReal.ofReal ((life v).toReal - val s) := by
    rw [e1]
    refine tendsto_nhds_unique h2 (h3.congr' ?_)
    filter_upwards [hev] with j ⟨d, ca, h5, h6, h7, h8, _⟩
    have h9 : φ ((((cutEntry c (x j) (P j) (m j) b ι).map
        fun d => callerTree (x j).2.1 d (P j) (pairAreaUnit (P j))).getD S12.emptyPrimary) []) =
          ENNReal.ofReal (((callerTrace (x j).2.1 d).length : ℝ) / F05.peelingTime (P j)) := by rw [h5]; rfl
    rw [Function.comp, h9, h8, Nat.cast_sub h7.le, sub_div, show requestTrace (x j) a = callerTrace (x j).2.1 ca by simp [requestTrace, h6]]
  rw [h4, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (val s).coe_nonneg (sub_nonneg.2 h1), add_sub_cancel]
  exact (ENNReal.ofReal_toReal (good S).life_top).symm

/-- **The signs in the mode of the entry.** -/
theorem tail_signs (S : Spot c P x m t C e a v) (hb : TermIndex c b ι)
    (hr : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e s)))
    (hg : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal e s))) :
    (C.2.1 b ι).2.1 = (v.2.1, v.2.2.1) := by
  let f : Unit ⊕ S12.PrimaryNode → Bool × Bool := Sum.elim (fun _ => (false, false)) fun v => (v.2.1, v.2.2.1)
  have hf : Continuous f := Continuous.sumElim continuous_const (by fun_prop)
  have h1 := (hf.tendsto _).comp (S.run.run.seq.node a)
  rw [S.node] at h1
  have h2 : Continuous fun q : EntryMode => q.2.1 := by fun_prop
  have h3 := (h2.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 S.run.run.cut.snd_nhds.fst_nhds b) ι)
  refine tendsto_nhds_unique h3 (h1.congr' ?_)
  filter_upwards [S.spot, entry_ev S hb hr] with j q1 ⟨d, ca, _, q2, _⟩
  have hc : mosaicCaller (x j) e = some ca := q1.trans q2
  have e1 : terminalSign (x j) (piece c (x j) (P j) (m j) i (.terminal e s)) =
      (mosaicCaller (x j) e).map fun c => (c.positive, callerDirection (x j).2.1 c) := rfl
  simp only [Function.comp, finiteChartCut, signedMode, hg, e1, hc, Option.map_some, Option.getD_some, finitePrimary, q2]
  rfl

end
end CriticalFK.P1787
#print axioms CriticalFK.P1787.tail_path
#print axioms CriticalFK.P1787.tail_life
#print axioms CriticalFK.P1787.tail_signs

import CriticalFK.P1694Site

/-! P1694: the two kinds of entries of a terminal. A fresh caller stopped at its start is its own entry; in all other cases the entry is a
stopped caller (`Site`). The modes in both cases. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {i : ℕ} {e a : S12.Address} {s : MosaicTime} {v : S12.PrimaryNode} {b : Option (Fin c.blocks)} {ι : ℕ} {θ : ℝ≥0}

/-- The entry for finite maps. -/
theorem entry_split (K : Ctx c P x m t C i e s a v)
    (hr : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e s))) (j : ℕ) :
    ∃ ca z, mosaicCaller (x j) e = some ca ∧ ((stp c P x m e s j = 0 ∧ ca.fresh = true ∧ cutEntry c (x j) (P j) (m j) b ι = some ca) ∨
      (¬ (stp c P x m e s j = 0 ∧ ca.fresh = true) ∧ Stops c P x m e s b ι j ca z)) := by
  obtain ⟨ca, hc⟩ := P1159.caller_at K.run.real K.req j
  have hc : mosaicCaller (x j) e = some ca := hc
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (valid_at K.run.real K.req j).2.2.1
  have hz : mosaicState (x j) e (stp c P x m e s j) = some z := hz
  have hz' := hz
  rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz'
  have h1 : terminalEntry (x j) (piece c (x j) (P j) (m j) i (.terminal e s)) =
      if stp c P x m e s j = 0 ∧ ca.fresh = true then some ca else some (P1291.stopped (x := (x j).2.1) ca z) := by
    have e1 : (piece c (x j) (P j) (m j) i (.terminal e s)).request.address = e := rfl
    have e2 : (piece c (x j) (P j) (m j) i (.terminal e s)).last = stp c P x m e s j := rfl
    have e3 : (piece c (x j) (P j) (m j) i (.terminal e s)).after = some z := hz
    unfold terminalEntry MosaicPiece.terminalCell
    simp only [e1, e2, e3, hc, Option.map_some, Option.getD_some, Option.bind_eq_bind, Option.bind_some]
    split_ifs <;> rfl
  refine ⟨ca, z, hc, ?_⟩
  by_cases h : stp c P x m e s j = 0 ∧ ca.fresh = true
  · exact .inl ⟨h.1, h.2, by rw [hr, h1, ite_eq_left h]⟩
  · exact .inr ⟨h, hc, hz', by rw [hr, h1, ite_eq_right h]⟩

/-- The source shows whether the caller is fresh. -/
theorem fresh_iff (K : Ctx c P x m t C i e s a v) : ∀ᶠ j in atTop, ∀ ca, mosaicCaller (x j) e = some ca →
    (ca.fresh = true ↔ sourceOf (t a) ≠ 0) := by
  have hs : Tendsto (fun j => sourceOf (finitePrimary (x j) (P j) (pairAreaUnit (P j)) a)) atTop (𝓝 (sourceOf (t a))) :=
    (P1693.source_continuous.tendsto _).comp (K.run.seq.node a)
  by_cases h0 : sourceOf (t a) = 0
  · obtain ⟨δ, hδ, hgap⟩ := K.run.seeds a
    rw [h0] at hs
    filter_upwards [K.spot, K.full a, hgap, hs.eventually_lt_const hδ] with j q1 ⟨d, q3, q4⟩ q5 q6 ca hca
    cases q3.symm.trans (q1.symm.trans hca)
    refine ⟨fun hf => ?_, fun h => absurd h0 h⟩
    have q7 := q5 d q3 hf
    simp only [sourceOf, finitePrimary, q3, Sum.elim_inr, callerNode, hf, true_and, ite_eq_left q4] at q6
    linarith
  · filter_upwards [K.spot, hs.eventually_ne h0] with j q1 q6 ca hca
    refine ⟨fun _ => h0, fun _ => ?_⟩
    by_contra hf
    refine q6 ?_
    simp only [sourceOf, finitePrimary, q1.symm.trans hca, Sum.elim_inr, callerNode, hf, false_and, ite_false]

/-- **All entries but the ones of fresh callers at their start are stopped callers.** -/
theorem site_of (K : Ctx c P x m t C i e s a v) (hb : TermIndex c b ι)
    (hr : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e s)))
    (h : ¬ (s = .start ∧ sourceOf (t a) ≠ 0)) : ∃ θ, Site c P x m t C i e s a v b ι θ := by
  obtain ⟨θ, h1, h2⟩ := stop_time K
  refine ⟨θ, K, hb, h2, h1, ?_⟩
  filter_upwards [along (fresh_iff K)] with j hj
  obtain ⟨ca, z, hc, ⟨h3, h4, -⟩ | ⟨-, h3⟩⟩ := entry_split K hr j
  · refine absurd ⟨?_, (hj ca hc).1 h4⟩ h
    by_contra hs
    have h5 : 0 < stp c P x m e s j := (valid_at K.run.real K.req j).2.2.2.2 hs
    omega
  · exact ⟨ca, z, h3⟩

/-- The signs of the entry are those of the node at a. -/
theorem signs_ev (K : Ctx c P x m t C i e s a v)
    (hg : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal e s))) :
    ∀ᶠ j in atTop, cutSign c (x j) (P j) (m j) b ι = some (v.2.1, v.2.2.1) := by
  let f : Unit ⊕ S12.PrimaryNode → Bool × Bool := Sum.elim (fun _ => (false, false)) fun v => (v.2.1, v.2.2.1)
  have hf : Continuous f := Continuous.sumElim continuous_const (by fun_prop)
  have h1 := (hf.tendsto _).comp (K.run.seq.node a)
  rw [K.node] at h1
  have h2 := h1.eventually (IsOpen.mem_nhds (isOpen_discrete {(v.2.1, v.2.2.1)}) rfl)
  filter_upwards [K.spot, h2] with j q1 q2
  obtain ⟨ca, hc⟩ := P1159.caller_at K.run.real K.req j
  have hc : mosaicCaller (x j) e = some ca := hc
  rw [hg]
  have e1 : terminalSign (x j) (piece c (x j) (P j) (m j) i (.terminal e s)) =
      (mosaicCaller (x j) e).map fun c => (c.positive, callerDirection (x j).2.1 c) := rfl
  rw [e1, hc]
  have q2 : f (finitePrimary (x j) (P j) (pairAreaUnit (P j)) a) = (v.2.1, v.2.2.1) := q2
  simp only [finitePrimary, q1.symm.trans hc] at q2
  exact congrArg some q2

/-- **A fresh caller stopped at its start.** -/
theorem fresh_entry (K : Ctx c P x m t C i e s a v)
    (hr : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutEntry c x P m b ι = terminalEntry x (piece c x P m i (.terminal e s)))
    (hg : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal e s)))
    (h1 : s = .start) (h2 : sourceOf (t a) ≠ 0) :
    C.2.1 b ι = (true, (v.2.1, v.2.2.1), freshMode.2.2) ∧ C.2.2 b ι = subtree a t := by
  have key : ∀ᶠ j in atTop, ∃ ca, finiteCaller (x j) a = some ca ∧ ca.fresh = true ∧ cutEntry c (x j) (P j) (m j) b ι = some ca := by
    filter_upwards [K.spot, fresh_iff K] with j q1 q2
    obtain ⟨ca, z, hc, ⟨h3, h4, h5⟩ | ⟨h3, -⟩⟩ := entry_split K hr j
    · exact ⟨ca, q1.symm.trans hc, h4, h5⟩
    · exact absurd ⟨by subst h1; rfl, (q2 ca hc).2 h2⟩ h3
  constructor
  · refine tendsto_nhds_unique (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 K.run.cut.snd_nhds.fst_nhds b) ι) (tendsto_const_nhds.congr' ?_)
    filter_upwards [key, signs_ev K hg] with j ⟨ca, _, q2, q3⟩ q4
    simp only [finiteChartCut, q3, q4, Option.map_some, Option.getD_some, signedMode, callerMode, ite_eq_left q2]
  · obtain ⟨H, g, -⟩ := K.run.base
    refine lim_sub g ?_ (entry_lim K.run b ι)
    filter_upwards [along key] with j ⟨ca, q1, _, q3⟩
    exact ⟨ca, q1, by rw [q3]; rfl⟩

/-- **The mode of a stopped caller**: labels and orders of its first node. -/
theorem Site.mode (K : Site c P x m t C i e s a v b ι θ)
    (hg : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), cutSign c x P m b ι = terminalSign x (piece c x P m i (.terminal e s))) {w}
    (hw : C.2.2 b ι [] = .inr w) : C.2.1 b ι = (false, (v.2.1, v.2.2.1), w.2.2.2.2.2.2.2) := by
  obtain ⟨ca, z, hs, hl⟩ := K.nodes
  have h1 : Continuous fun w : S12.PrimaryNode => ((false, (v.2.1, v.2.2.1), w.2.2.2.2.2.2.2) : EntryMode) := by fun_prop
  refine tendsto_nhds_unique ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 K.ctx.run.cut.snd_nhds.fst_nhds b) ι).mono_left V_le)
    (((h1.tendsto w).comp (hl w hw)).congr' ?_)
  filter_upwards [hs, along (signs_ev K.ctx hg)] with j q1 q2
  simp only [Function.comp, finiteChartCut, q1.2.2, q2, Option.map_some, Option.getD_some, signedMode]
  rfl

end
end CriticalFK.P1694
#print axioms CriticalFK.P1694.site_of
#print axioms CriticalFK.P1694.fresh_entry
#print axioms CriticalFK.P1694.Site.mode

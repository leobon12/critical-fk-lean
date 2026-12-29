import CriticalFK.P1696Index
import CriticalFK.P1578

/-! P1696: a window of steps of positive length cuts off a child with triangles; so every named caller of a run holds a flag, which `Tiling`
asks for. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1696
open S08 I01 P1153 P1159 P1163 P560

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}

/-- What is known of the step `I j` which cuts off the child number k of a. -/
def Cuts (x : ℕ → PalmSample) (a : S12.Address) (k : ℕ) (I : ℕ → ℕ) : Prop :=
  ∀ᶠ j in atTop, ∃ e c, (requestTrace (x j) a)[I j]? = some e ∧ finiteCaller (x j) a = some c ∧
    finiteCaller (x j) (P873.child a k) = some (detachedCaller (x j).2.1 c e)

/-- **A window of positive length** contains the step of a jump. -/
theorem window_cut (g : P1374.Base (seqData P x t H) ()) (ht : Fine t) {a : S12.Address} {v} (hv : t a = .inr v)
    {l₁ l₂ : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ) (h : ∀ᶠ j in (V : Filter ℕ), (l₁ j : ℝ) / F05.peelingTime (P j) + δ ≤ l₂ j / F05.peelingTime (P j) ∧
      l₂ j ≤ (requestTrace (x j) a).length) :
    ∃ k I, Cuts x a k I ∧ ∀ᶠ j in (V : Filter ℕ), l₁ j ≤ I j ∧ I j < l₂ j := by
  have hT : Tendsto (fun j => F05.peelingTime (P j)) atTop atTop := T_atTop (p := seqData P x t H) g.scale
  obtain ⟨-, hlen, -⟩ := node_parts (p := seqData P x t H) (ω := ()) g.scale hv (g.node a) (g.life a v hv)
  have hlen : Tendsto (fun j => ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j)) atTop (𝓝 (life v).toReal) := hlen
  have hin : ∀ᶠ j in (V : Filter ℕ), (l₁ j : ℝ) / F05.peelingTime (P j) ∈ Icc (0 : ℝ) ((life v).toReal + 1) := by
    filter_upwards [h, along (hT.eventually_gt_atTop 0), along (hlen.eventually_lt_const (lt_add_one _))] with j ⟨h1, h2⟩ h3 h4
    refine ⟨by positivity, ?_⟩
    have h5 : (l₂ j : ℝ) / F05.peelingTime (P j) ≤ ((requestTrace (x j) a).length : ℝ) / F05.peelingTime (P j) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) h3.le
    linarith
  obtain ⟨σ, ⟨hσ0, -⟩, hσ⟩ := isCompact_Icc.ultrafilter_le_nhds' (V.map fun j => (l₁ j : ℝ) / F05.peelingTime (P j)) hin
  have hσ : Tendsto (fun j => (l₁ j : ℝ) / F05.peelingTime (P j)) V (𝓝 σ) := hσ
  have hle : σ + δ ≤ (life v).toReal := by
    refine le_of_tendsto_of_tendsto (hσ.add_const δ) (hlen.mono_left V_le) ?_
    filter_upwards [h, along (hT.eventually_gt_atTop 0)] with j ⟨h1, h2⟩ h3
    exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) h3.le)
  have hG : P1160.Good (niceVal t a) := (ht.nice a).good
  have hpart : (niceVal t a).2 = P1160.part v := by unfold niceVal; rw [hv]; rfl
  have hlife : (niceVal t a).2.1 = life v := by rw [hpart]; rfl
  have hpath : (niceVal t a).2.2.2 = path v := by rw [hpart]; rfl
  obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := hG.jumps (u := ⟨σ, hσ0⟩) (τ := ⟨σ + δ, by positivity⟩)
    (NNReal.coe_lt_coe.1 (show σ < σ + δ by linarith)) (by rw [hlife]; exact hle)
  rw [hpath] at h3
  have h1 : σ < τ := NNReal.coe_lt_coe.2 h1
  have h2 : (τ : ℝ) < σ + δ := NNReal.coe_lt_coe.2 h2
  obtain ⟨I, k, hI, hk⟩ := P1374.jump_kid g hv (τ := τ) (by
    rw [← NNReal.coe_le_coe, P1374.top, Real.coe_toNNReal _ (by positivity)]; linarith) h3
  refine ⟨k, I, hk, ?_⟩
  have h4 : Tendsto (fun j => (I j : ℝ) / F05.peelingTime (P j)) V (𝓝 τ) := (P1374.at_tendsto g hv hI).mono_left V_le
  filter_upwards [h, along (hT.eventually_gt_atTop 0), hσ.eventually_lt h4 h1, h4.eventually_lt (hσ.add_const δ) h2] with j ⟨h5, _⟩ h6 h7 h8
  exact ⟨by exact_mod_cast ((div_lt_div_iff_of_pos_right h6).1 h7).le, by
    exact_mod_cast (div_lt_div_iff_of_pos_right h6).1 (h8.trans_le h5)⟩

theorem areaUnit_tendsto : Tendsto pairAreaUnit atTop (𝓝 0) := by
  have h1 : Tendsto (fun P : ℝ => Real.log P ^ 2 / P ^ 2) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).pow 2
    simpa [div_pow] using h
  have h2 := h1.const_mul (Real.pi ^ 2 / 8)⁻¹
  rw [mul_zero] at h2
  exact h2.congr fun P => by unfold pairAreaUnit; ring

/-- **The disk at a fixed address has many triangles.** -/
theorem volume_big (g : P1374.Base (seqData P x t H) ()) (ht : Fine t) (b : S12.Address) (K : ℕ) :
    ∀ᶠ j in atTop, ∀ d, finiteCaller (x j) b = some d → K < S03.diskVolume d.disk.filling.2 := by
  obtain ⟨-, -, -, -, ha⟩ := ht.good.node b
  have hc : Continuous P594.nodeArea := continuous_const.sumElim (by fun_prop)
  have h1 : Tendsto (fun j => P594.nodeArea (finitePrimary (x j) (P j) (pairAreaUnit (P j)) b)) atTop (𝓝 (P594.nodeArea (t b))) :=
    (hc.tendsto _).comp (g.node b)
  have h2 : Tendsto (fun j => ENNReal.ofReal (pairAreaUnit (P j) * K)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal ((areaUnit_tendsto.comp (show Tendsto P atTop atTop from g.scale)).mul_const (K : ℝ))
    simpa using this
  filter_upwards [h2.eventually_lt h1 ha] with j hj d hd
  by_contra hle
  refine absurd hj (not_lt.2 ?_)
  have e : P594.nodeArea (finitePrimary (x j) (P j) (pairAreaUnit (P j)) b) =
      ENNReal.ofReal (pairAreaUnit (P j) * (S03.diskVolume d.disk.filling.2 : ℝ)) := by
    unfold finitePrimary; rw [hd]; rfl
  rw [e]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by exact_mod_cast not_lt.1 hle) ?_)
  unfold pairAreaUnit; positivity

end

theorem sweepRank_lt {q : MosaicRequests} {i : ℕ} {r} (h : q[i]? = some r) (hr : r.isSweep = true) :
    sweepRank q i < (mosaicSchema q).sweeps := by
  change ((q.take i).filter MosaicRequest.isSweep).length < (q.filter MosaicRequest.isSweep).length
  have h1 := ((List.take_sublist (i + 1) q).filter MosaicRequest.isSweep).length_le
  rw [List.take_add_one, h, List.filter_append, List.length_append] at h1
  simp only [Option.toList_some, List.filter_cons_of_pos hr, List.filter_nil, List.length_singleton] at h1
  omega

theorem slice_outer {k : ℕ} {y : FiniteSample k} {z : PeelState (ST1.representative y.1.1)} {e}
    {s : F14.Side} {runs : List ℕ} (hs : e.step = .face s runs) (lo hi : ℕ) :
    (facePanel y z e).slice lo hi ⊆ (facePanel y z e).slice 0 (facePanel y z e).outer := by
  intro y hy
  obtain ⟨t, ⟨i, -, -, h⟩, hq⟩ := mem_iUnion₂.mp hy
  exact mem_iUnion₂.mpr ⟨t, ⟨i, Nat.zero_le _, P872.panel_bound hs i, h⟩, hq⟩

/-- A designated ring, or a slice of it, holds a flag. -/
theorem ring_holds {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests} {i : ℕ} {r} (hr : P865.isRing r = true)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) : ∃ f, P1578.rng x f ⊆ (readMosaicPiece x P q m i r).cell := by
  obtain ⟨c, e, z, s, runs, hc, he, hz, -, -, hs, h1, h2, h3⟩ := P865.ring_read hr hv
  obtain ⟨z', hz', hev, hx, -, -⟩ := P872.step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨f, hf⟩ := P865.ring_letter hev hx hs (lt_of_lt_of_le h1 h2)
  refine ⟨f, hf.trans ?_⟩
  rcases h3 with h3 | ⟨-, -, h3⟩ <;> rw [h3]
  · exact P865.slice_mono _ le_rfl h1
  · exact slice_outer hs _ _

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

/-- The trace of the entry of a terminal is a tail of the trace of its caller. -/
theorem entry_tail {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hbit : x.2.2.2 = false) {i : ℕ} {n s} {d}
    (hd : terminalEntry x (piece c x P m i (.terminal n s)) = some d) (hne : callerTrace x.2.1 d ≠ []) :
    ∃ ca, mosaicCaller x n = some ca ∧ requestStep x P (reqs c) m n s < (callerTrace x.2.1 ca).length ∧
      callerTrace x.2.1 d = (callerTrace x.2.1 ca).drop (requestStep x P (reqs c) m n s) ∧
      (∀ e ∈ callerTrace x.2.1 d, detachedCaller x.2.1 d e = detachedCaller x.2.1 ca e) ∧
      ∀ b ∈ callerChildren x.2.1 d, b ∈ callerChildren x.2.1 ca := by
  obtain ⟨ca, z, hc, hz, ⟨rfl, h0⟩ | rfl⟩ := P1665.entry_cases hd
  · refine ⟨d, hc, ?_, by rw [h0, List.drop_zero], fun _ _ => rfl, fun _ h => h⟩
    rw [h0]; exact List.length_pos_iff.2 hne
  · have hcv := (P1291.mosaic_good hbit hc).1
    have hz' : P872.before (P872.start x.2.1 ca) (callerTrace x.2.1 ca) (requestStep x P (reqs c) m n s) = some z := by
      rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz; exact hz
    obtain ⟨t', ht'⟩ : ∃ t', (P1291.stopped (x := x.2.1) ca z).target x.2.1 = some t' := by
      cases h2 : (P1291.stopped (x := x.2.1) ca z).target x.2.1 with
      | none => exact (hne (by simp [callerTrace, h2])).elim
      | some t' => exact ⟨t', rfl⟩
    have h1 := (P1291.stopped_trace hcv hz' ht').1
    have hl : requestStep x P (reqs c) m n s < (callerTrace x.2.1 ca).length := by
      by_contra h
      exact hne (by rw [h1]; exact List.drop_eq_nil_of_le (not_lt.1 h))
    obtain ⟨k1, k2⟩ := P1665.stopped_children hc hcv hz hl
    exact ⟨ca, hc, hl, h1, k1, k2⟩

theorem Run.bit (h : Run c P x m t C) (j : ℕ) : (x j).2.2.2 = false := by
  by_contra hb
  exact h.weight j (by unfold palmWeight; rw [ite_eq_right (fun h => hb h.1)])

theorem trace_mosaic {x : PalmSample} {n a : S12.Address} (hf : mosaicCaller x n = finiteCaller x a) {ca}
    (hc : mosaicCaller x n = some ca) : requestTrace x a = callerTrace x.2.1 ca := by
  rw [← P1374.trace_same hf, P874.requestTrace_eq hc]

/-- The tree of a terminal entry has a duration at least δ. -/
theorem entry_long {x : PalmSample} {P δ : ℝ} (hP : 1 < P) (hδ : 0 < δ) {o : Option (FanCaller (ST1.representative x.2.1.1.1))}
    (h : ENNReal.ofReal δ ≤ rootDuration ((o.map fun d => callerTree x.2.1 d P (pairAreaUnit P)).getD S12.emptyPrimary)) :
    ∃ d, o = some d ∧ δ ≤ (callerTrace x.2.1 d).length / F05.peelingTime P := by
  cases o with
  | none =>
    have : rootDuration S12.emptyPrimary = 0 := rfl
    simp only [Option.map_none, Option.getD_none, this] at h
    exact absurd (ENNReal.ofReal_pos.2 hδ) (not_lt.2 h)
  | some d =>
    refine ⟨d, rfl, ?_⟩
    have e : rootDuration (callerTree x.2.1 d P (pairAreaUnit P)) = ENNReal.ofReal ((callerTrace x.2.1 d).length / F05.peelingTime P) := rfl
    simp only [Option.map_some, Option.getD_some, e] at h
    have hT : 0 < F05.peelingTime P := P163.clock_pos hP
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- **Every named caller of a run holds a flag.** -/
theorem holds_ev (h : Run c P x m t C) {e : S12.Address} (he : e ∈ names c) :
    ∀ᶠ j in (V : Filter ℕ), e = [] ∨ e = [0] ∨ Holds c (x j) (P j) (m j) e := by
  by_cases h0 : e = []
  · exact .of_forall fun _ => .inl h0
  by_cases h1 : e = [0]
  · exact .of_forall fun _ => .inr (.inl h1)
  simp only [names, List.mem_toFinset, List.mem_cons, h0, h1, false_or, List.mem_flatMap, List.mem_filter, List.mem_inits] at he
  obtain ⟨r, ⟨hr, hh⟩, hpre⟩ := he
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  have hv := fun j => valid_at h.real hi j
  suffices hs : ∀ᶠ j in (V : Filter ℕ), ∃ f, P1578.rng (x j) f ⊆ (piece c (x j) (P j) (m j) i r).cell by
    refine hs.mono fun j ⟨f, hf⟩ => .inr (.inr ⟨_, List.mem_of_getElem? (piece_at hi), ?_, ?_, f, hf⟩)
    · intro a b hq
      rw [P562.readMosaicPiece_request] at hq; subst hq; cases hh
    · rw [P562.readMosaicPiece_request]
      by_cases h2 : r.address = e
      · exact .inl h2
      · exact .inr (.inr ⟨h0, hpre, fun h => h2 h.symm⟩)
  obtain ⟨H, g, hF⟩ := h.base
  obtain ⟨a, v, hva, hf⟩ := follow_at g h.real hi
  have hT : ∀ j, 0 < F05.peelingTime (P j) := fun j => P163.clock_pos (h.big j)
  obtain ⟨δ, hδ, hlong⟩ := h.long
  -- a child with triangles in a window
  have flag : ∀ {k I}, Cuts x a k I → ∀ᶠ j in (V : Filter ℕ), ∃ e z f, (mosaicTrace (x j) r.address)[I j]? = some e ∧
      mosaicState (x j) r.address (I j) = some z ∧ .inl f ∈ range e.child.dart ∧ P1578.rng (x j) f ⊆ e.child.cell ∧
      range e.child.dart ⊆ range z.disk.dart := by
    intro k I hk
    filter_upwards [along hk, along hf, along (volume_big g h.fine (P873.child a k) 0)] with j ⟨e, ca, q1, q2, q3⟩ hj hvol
    have hc : mosaicCaller (x j) r.address = some ca := hj.trans q2
    have q1' : (mosaicTrace (x j) r.address)[I j]? = some e := by rw [P1374.trace_same hj]; exact q1
    obtain ⟨z, hz, hev, hx, hsp, -⟩ := P872.step_data hc q1'
    have hE := (P872.exact_event hx hev).1
    have hvol := hvol _ q3
    rw [P505.detachedCaller_disk] at hvol
    obtain ⟨f, hf⟩ := P1578.child_flag hE hvol.ne'
    exact ⟨e, z, f, q1', hz, hf, hE.good.range_subset hf, hsp.child⟩
  cases r with
  | central | fresh | bridge => cases hh
  | face | chunk => exact .of_forall fun j => ring_holds rfl (hv j)
  | sweep n s u =>
    have hn : sweepRank (reqs c) i < c.key.schema.sweeps := sweepRank_lt hi rfl
    obtain ⟨k, I, hk, hw⟩ := window_cut g h.fine hva hδ (l₁ := fun j => (piece c (x j) (P j) (m j) i (.sweep n s u)).first)
      (l₂ := fun j => (piece c (x j) (P j) (m j) i (.sweep n s u)).last) (by
        filter_upwards [along hlong, along hf] with j hl hj
        have h2 := hl.1 _ hn
        have h3 : (finiteChartCut c (x j) (P j) (m j)).1.2.1 (sweepRank (reqs c) i) =
            (((piece c (x j) (P j) (m j) i (.sweep n s u)).last - (piece c (x j) (P j) (m j) i (.sweep n s u)).first : ℕ) : ℝ) /
              F05.peelingTime (P j) := by
          change (if h : sweepRank (reqs c) i < c.key.schema.sweeps then
            ((chartCoordinates c.key (x j) (P j) (m j)).elapsed ⟨_, h⟩ : ℝ) / F05.peelingTime (P j) else 0) = _
          rw [dite_eq_left hn]
          congr 2
          change ((pieceWithSweep (finiteMosaicPieces (x j) (P j) c.key.requests (m j)) (sweepRank (reqs c) i)).map
            (fun p => p.last - p.first)).getD 0 = _
          rw [sweep_piece hi rfl]; rfl
        have h4 := (hv j).2.2
        rw [P562.readMosaicPiece_request] at h4
        have hlt := h4.2.2.2.1
        rw [h3, Nat.cast_sub hlt.le, sub_div] at h2
        refine ⟨by linarith, ?_⟩
        rw [← P1374.trace_same hj]
        exact P1374.state_length h4.1)
    filter_upwards [flag hk, hw, along hf] with j ⟨e, z, f, q1, q2, _, q3, _⟩ ⟨w1, w2⟩ hj
    obtain ⟨ca, hc⟩ := caller_at h.real hi j
    exact ⟨f, (q3.trans subset_union_left).trans (P872.sweep_covers hc _ _ _ _ _ _ w1 w2 q1 q2)⟩
  | terminal n s =>
    obtain ⟨b, ι, hb, hent⟩ := term_spot (h.real 0) hi
    have tail : ∀ᶠ j in atTop, ∃ ca, mosaicCaller (x j) n = some ca ∧
        ((piece c (x j) (P j) (m j) i (.terminal n s)).first : ℝ) / F05.peelingTime (P j) + δ ≤
          (callerTrace (x j).2.1 ca).length / F05.peelingTime (P j) := by
      filter_upwards [hlong] with j hl
      obtain ⟨d, hd, hlen⟩ := entry_long (h.big j) hδ (hl.2 b ι hb)
      rw [hent] at hd
      have hne : callerTrace (x j).2.1 d ≠ [] := by
        intro h0; rw [h0] at hlen; simp at hlen; linarith
      obtain ⟨ca, hc, h1, h2, -⟩ := entry_tail (Run.bit h j) hd hne
      refine ⟨ca, hc, ?_⟩
      rw [h2, List.length_drop, Nat.cast_sub h1.le, sub_div] at hlen
      change (requestStep (x j) (P j) (reqs c) (m j) n s : ℝ) / _ + δ ≤ _
      linarith
    obtain ⟨k, I, hk, hw⟩ := window_cut g h.fine hva hδ (l₁ := fun j => (piece c (x j) (P j) (m j) i (.terminal n s)).first)
      (l₂ := fun j => (requestTrace (x j) a).length) (by
        filter_upwards [along tail, along hf] with j ⟨ca, hc, h1⟩ hj
        rw [trace_mosaic hj hc]; exact ⟨h1, le_rfl⟩)
    filter_upwards [flag hk, hw, along hf] with j ⟨e, z, f, q1, q2, q3, _, q4⟩ ⟨w1, w2⟩ hj
    obtain ⟨ca, hc⟩ := caller_at h.real hi j
    refine ⟨f, ?_⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hv j).2.2.1
    have hy : mosaicState (x j) n (piece c (x j) (P j) (m j) i (.terminal n s)).first = some y := hy
    have h5 := (P872.state_anti hc w1 hy q2).2 (q4 q3)
    have h6 := (P872.state_anti hc (Nat.zero_le _) (P874.requestState_zero hc) hy).1.good.range_subset h5
    change P1578.rng (x j) f ⊆ ((mosaicState (x j) n (piece c (x j) (P j) (m j) i (.terminal n s)).first).map (·.disk.cell)).getD ∅
    rw [hy]; exact h6

end
end CriticalFK.P1696

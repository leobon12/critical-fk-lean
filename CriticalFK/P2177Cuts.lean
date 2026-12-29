import CriticalFK.P2135
import CriticalFK.P2136
import CriticalFK.P1819Paths
import CriticalFK.P1159Axes
import CriticalFK.P1117Final
import CriticalFK.P1457
import CriticalFK.P1696Flags
import CriticalFK.P966Sizes

/-! P2177, part 1: limits of one sweep and of one terminal at one good sample. The cuts of a request in the tree (`P2067.CutAt`) are the limit times of its steps, so duration, side path and side changes of a sweep tend to those of the window
(s,s') of the limit path of its caller, and the perimeter of a terminal tends to the sum of both sides at its cut. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2177
open S08 I01 P1153 P1374 P966
open P2036 (nd)
open P1995 (TreeName)
open P2067 (CutAt Alive)
open P1311 (fs sd cd)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks}

/-- What is used of one sample with marks. -/
structure Site (x : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) : Prop where
  fit : P1860.Fit x ω
  seen : P1867.Seen x.primary ω
  mark : P1819.Fit x.primary ω u
  quiet : P1160.Quiet (x.primary.limit ω) u
  fair : P1867.Fair u

section sample
variable (S : Site x ω u)
include S

theorem Site.node (b : S12.Address) : (x.primary.limit ω).tree b = .inr (nd (surfaceInput x ω) b) := (P2066.facts_of S.fit).tree.node b

variable {q : MosaicRequests} {A b : S12.Address} (hf : P873.Follows x.primary ω A b)
include hf

/-- The begin of a sweep or terminal. -/
theorem start_at {t : MosaicTime} {s : ℝ≥0} (h : CutAt (surfaceInput x ω) q u A b true t s) :
    StartAt x.primary ω b (nd (surfaceInput x ω) b) (fun j => requestStep (x.primary.finite j ω) (x.primary.scale j) q u A t) s := by
  have F := P2066.facts_of S.fit
  cases t with
  | start => obtain ⟨-, rfl⟩ := h; exact .inl ⟨P1153.G_zero _, fun j => by simp [requestStep]⟩
  | stop => exact h.elim
  | mark lo hi k =>
    obtain ⟨e, h0, hn⟩ := h
    refine .inl ⟨?_, fun j => by rw [e]; rfl⟩
    by_contra hG
    obtain ⟨n, hn'⟩ := F.tree.jump b s hG
    obtain ⟨k, hk⟩ := F.born_of hG hn'
    exact hn _ _ hk
  | beforeJump i => exact absurd h.1 (by simp)
  | afterJump i =>
    obtain ⟨-, n, k, hj⟩ := h
    obtain ⟨hb, I, hI, hd, -⟩ := P2136.jump_step S.fit hf hj
    refine .inr ⟨(F.jump_of hb).1, P966.At.congr hI ?_, ?_⟩ <;> filter_upwards [hd] with j hj <;> simp [requestStep, hj]

/-- The end of a sweep. -/
theorem stop_at {t : MosaicTime} {s : ℝ≥0} (h : CutAt (surfaceInput x ω) q u A b false t s) :
    StopAt x.primary ω b (nd (surfaceInput x ω) b) (fun j => requestStep (x.primary.finite j ω) (x.primary.scale j) q u A t) s := by
  have F := P2066.facts_of S.fit
  cases t with
  | start => exact absurd h.1 (by simp)
  | stop => exact h.elim
  | mark lo hi k =>
    obtain ⟨e, h0, hn⟩ := h
    refine .inl ⟨?_, fun j => by rw [e]; rfl⟩
    by_contra hG
    obtain ⟨n, hn'⟩ := F.tree.jump b s hG
    obtain ⟨k, hk⟩ := F.born_of hG hn'
    exact hn _ _ hk
  | afterJump i => exact absurd h.1 (by simp)
  | beforeJump i =>
    obtain ⟨-, n, k, hj⟩ := h
    obtain ⟨hb, I, hI, hd, -⟩ := P2136.jump_step S.fit hf hj
    refine .inr ⟨(F.jump_of hb).1, P966.At.congr hI ?_⟩
    filter_upwards [hd] with j hj; simp [requestStep, hj]

omit hf in
/-- Side lengths at the begin of a piece. -/
theorem start_sides {f : ℕ → ℕ} {s : ℝ≥0} (h : StartAt x.primary ω b (nd (surfaceInput x ω) b) f s) (k : Fin 2) :
    Tendsto (fun j => (sd (fs (x.primary.finite j ω) b (f j)) k : ℝ) / x.primary.scale j) atTop (𝓝 (path (nd (surfaceInput x ω) b) s k)) := by
  have g := S.mark
  have hv := S.node b
  rcases h with ⟨h0, h⟩ | ⟨-, ⟨e₀, he, hI⟩, hpos⟩
  · obtain ⟨q1, q2⟩ := P873.node_limit hv (g.base.node b)
    have hc1 : Continuous (fun v : S12.PrimaryNode => path v) := by fun_prop
    have h0' : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u k) := by fun_prop
    refine ((h0'.tendsto _).comp (P661.tendsto_eval ((hc1.tendsto _).comp q1) (P966.continuous_of_flat g.base hv h0))).congr' ?_
    filter_upwards [q2, g.base.scale.eventually_gt_atTop 1] with j ⟨c, hc⟩ hP
    have h6 := P1311.side_eval hP (x.primary.finite j ω) b k _ s rfl
    rw [← h j] at h6
    simp only [Function.comp, finitePrimary, hc, Sum.elim_inr, id] at h6 ⊢
    exact h6.symm
  · refine P1311.tendsto_of_close fun ε hε => ?_
    filter_upwards [P1819.linked_ev g hv (lt_min hε he), hI _ (min_le_right ε e₀), hpos, (P873.node_limit hv (g.base.node b)).2] with j ⟨R, M, hR⟩ h1 h2 ⟨c, hc⟩
    have h3 := (hR _ _ _ (h1 R M) hc k).1
    rw [Nat.sub_add_cancel h2, ← P1311.fs_some hc] at h3
    exact h3.trans (min_le_left _ _)

end sample

/-! ### Paths of words -/

/-- Late values of the path of a word: the whole sums. -/
theorem word_late {P : ℝ} (hP : 1 < P) (w : List RawMove) {r : ℝ≥0} (h : (w.length : ℝ) / F05.peelingTime P ≤ r) :
    stepWordPath P w r 0 = ((I01.wordEndpoint w).1 : ℝ) / P ∧ stepWordPath P w r 1 = ((I01.wordEndpoint w).2 : ℝ) / P := by
  have hT := P163.clock_pos hP
  have h0 : 0 < Real.toNNReal (1 / F05.peelingTime P) := Real.toNNReal_pos.2 (by positivity)
  have hk : w.length ≤ ⌊r / Real.toNNReal (1 / F05.peelingTime P)⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ h0, ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), NNReal.coe_natCast]
    rwa [mul_one_div]
  have e : stepWordPath P w r = WithLp.toLp 2 ![((I01.wordEndpoint w).1 : ℝ) / P, ((I01.wordEndpoint w).2 : ℝ) / P] := by
    unfold stepWordPath GMCTilings.stepPath
    rw [dite_eq_left h0]
    change GMCTilings.stepFun _ (fun k => WithLp.toLp 2 ![(((w.take k).map (fun z => if z.1 = .left then z.2 else 0)).sum : ℤ) / P, (((w.take k).map (fun z => if z.1 = .right then z.2 else 0)).sum : ℤ) / P]) r = _
    simp only [GMCTilings.stepFun]
    rw [List.take_of_length_le hk]; rfl
  rw [e]
  exact ⟨by simp, by simp⟩

/-- A window of a path does not move after its end. -/
theorem cut_late (w : S12.SidePath) {s t r : ℝ≥0} (h : t < s + r) : cutPath w s t r = lft w t - w s ∧ ContinuousAt (fun r => cutPath w s t r) r := by
  have e : ∀ r, t ≤ s + r → cutPath w s t r = lft w t - w s := fun r h => by
    change cutFun w s t r = _
    unfold cutFun; rw [ite_eq_right (not_lt.2 h)]
  refine ⟨e r h.le, (continuousAt_const (y := lft w t - w s)).congr ?_⟩
  have hc : ContinuousAt (fun r : ℝ≥0 => s + r) r := by fun_prop
  filter_upwards [hc.eventually_const_lt h] with r' h' using (e r' h'.le).symm

/-! ### Sweeps -/
section chart
variable (S : Site x ω u) {c : FiniteChartCode} (hc : ∀ᶠ j in atTop, c.Realized (x.primary.finite j ω) (x.primary.scale j) u)
include S hc

/-- **A sweep**: duration, side path and side changes. -/
theorem sweep_out {i : ℕ} {A b : S12.Address} {t t' : MosaicTime} (hr : (mosaicRequests c.key.requests)[i]? = some (.sweep A t t')) (hb : TreeName (surfaceInput x ω) A b) :
    ∃ s s', CutAt (surfaceInput x ω) (mosaicRequests c.key.requests) u A b true t s ∧ CutAt (surfaceInput x ω) (mosaicRequests c.key.requests) u A b false t' s' ∧ s < s' ∧ Alive (surfaceInput x ω) b s' ∧
      Tendsto (fun j => (finiteScales c (x.primary.finite j ω) (x.primary.scale j) u).2.1 (sweepRank (mosaicRequests c.key.requests) i)) atTop (𝓝 ((s' : ℝ) - s)) ∧
      Tendsto (fun j => (finiteScales c (x.primary.finite j ω) (x.primary.scale j) u).2.2 (sweepRank (mosaicRequests c.key.requests) i)) atTop (𝓝 (cutPath (path (nd (surfaceInput x ω) b)) s s')) ∧
      Tendsto (fun j => (((slotRowValue c.key (x.primary.finite j ω) (x.primary.scale j) u (.left (sweepRank (mosaicRequests c.key.requests) i))).getD 0 : ℤ) : ℝ) / x.primary.scale j) atTop
        (𝓝 (lft (path (nd (surfaceInput x ω) b)) s' 0 - path (nd (surfaceInput x ω) b) s 0)) ∧
      Tendsto (fun j => (((slotRowValue c.key (x.primary.finite j ω) (x.primary.scale j) u (.right (sweepRank (mosaicRequests c.key.requests) i))).getD 0 : ℤ) : ℝ) / x.primary.scale j) atTop
        (𝓝 (lft (path (nd (surfaceInput x ω) b)) s' 1 - path (nd (surfaceInput x ω) b) s 1)) := by
  have hl : P1311.Legal x.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  have hS : ∀ᶠ j in atTop, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests u).Pairwise MosaicPiece.Separate := hc.mono fun j hj => hj.1.2.2.1
  obtain ⟨s, s', c1, c2, hs, ha⟩ := P2135.sweep_shape S.fit hl hS S.quiet hr hb
  refine ⟨s, s', c1, c2, hs, ha, ?_⟩
  have g0 := S.mark.base
  have hv := S.node b
  have hf : P873.Follows x.primary ω A b := P2135.follows_of S.fit hl hr hb
  have q1 := start_at S hf c1
  have q2 := stop_at S hf c2
  set f := fun j => requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A t with hfd
  set k := fun j => requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A t' with hkd
  set n := sweepRank (mosaicRequests c.key.requests) i with hn
  have hV : ∀ᶠ j in atTop, f j < k j ∧ ((((mosaicTrace (x.primary.finite j ω) A).drop (f j)).take (k j - f j)).length = k j - f j) := (hl.at hr).mono fun j hj => ⟨hj.2.2.2.2.2.1, hj.2.2.2.2.2.2⟩
  have hp := fun j => P1159.sweep_piece (x := x.primary.finite j ω) (P := x.primary.scale j) (m := u) hr rfl
  have hw : ∀ j, actualSweep (x.primary.finite j ω) (x.primary.scale j) c.key.requests u n = (((mosaicTrace (x.primary.finite j ω) A).drop (f j)).take (k j - f j)).map eventDecoration := fun j => by
    unfold actualSweep; rw [hp]; rfl
  have hlt : n < c.key.schema.sweeps := P1696.sweepRank_lt hr rfl
  have dur : Tendsto (fun j => ((actualSweep (x.primary.finite j ω) (x.primary.scale j) c.key.requests u n).length : ℝ) / F05.peelingTime (x.primary.scale j)) atTop (𝓝 ((s' : ℝ) - s)) := by
    refine ((q2.tendsto g0 hv).sub (q1.tendsto g0 hv)).congr' ?_
    filter_upwards [hV] with j ⟨h4, h5⟩
    rw [hw, List.length_map, h5, Nat.cast_sub h4.le, sub_div]
  have way : Tendsto (fun j => stepWordPath (x.primary.scale j) ((actualSweep (x.primary.finite j ω) (x.primary.scale j) c.key.requests u n).map Prod.fst)) atTop (𝓝 (cutPath (path (nd (surfaceInput x ω) b)) s s')) := by
    refine window_limit g0 hv q1 q2 (hV.mono fun j hj => hj.1.le) ?_
    filter_upwards [hV, hf, g0.scale.eventually_gt_atTop 1] with j ⟨h4, h5⟩ h6 hP d hd r
    have e1 : mosaicTrace (x.primary.finite j ω) A = callerTrace (x.primary.finite j ω).2.1 d := by
      rw [P1374.trace_same h6]; simp [requestTrace, hd]
    have h7 : k j ≤ (callerTrace (x.primary.finite j ω).2.1 d).length := by
      rw [List.length_take, List.length_drop, e1] at h5
      omega
    rw [← word_cut _ d hP h4.le h7 r, hw, e1, List.map_map]
    rfl
  refine ⟨dur.congr' ?_, way, ?_⟩
  · filter_upwards [hc] with j hj
    simp only [finiteScales, hlt, dite_true]
    rw [P562.actualSweep_length c _ _ u hj ⟨n, hlt⟩]
  -- the side changes are the last values of the word
  set r : ℝ≥0 := (s' - s) + 1 with hrd
  have hr' : s' < s + r := by
    rw [hrd, ← add_assoc, add_tsub_cancel_of_le hs.le]; exact lt_add_of_pos_right _ one_pos
  obtain ⟨l1, l2⟩ := cut_late (path (nd (surfaceInput x ω) b)) hr'
  have ev := P661.tendsto_eval way l2
  rw [l1] at ev
  have late : ∀ᶠ j in atTop, ((((actualSweep (x.primary.finite j ω) (x.primary.scale j) c.key.requests u n).map Prod.fst).length : ℝ)) / F05.peelingTime (x.primary.scale j) ≤ r := by
    filter_upwards [dur.eventually_lt_const (show (s' : ℝ) - s < r by rw [hrd, NNReal.coe_add, NNReal.coe_sub hs.le, NNReal.coe_one]; linarith)] with j hj
    rw [List.length_map]; exact hj.le
  have co : ∀ k : Fin 2, Continuous (fun u : EuclideanSpace ℝ (Fin 2) => u k) := fun k => by fun_prop
  refine ⟨(((co 0).tendsto _).comp ev).congr' ?_, (((co 1).tendsto _).comp ev).congr' ?_⟩ <;> filter_upwards [hc, late, g0.scale.eventually_gt_atTop 1] with j h1 h2 hP
  · simp only [Function.comp, (word_late hP _ h2).1, slotRowValue]
    rw [P1117.sweep_endpoint h1 (hp j), hp j]; rfl
  · simp only [Function.comp, (word_late hP _ h2).2, slotRowValue]
    rw [P1117.sweep_endpoint h1 (hp j), hp j]; rfl

/-- **A terminal**: its perimeter tends to the sum of both sides. -/
theorem terminal_out {i : ℕ} {A b : S12.Address} {t : MosaicTime} (hr : (mosaicRequests c.key.requests)[i]? = some (.terminal A t)) (hb : TreeName (surfaceInput x ω) A b) :
    ∃ s, CutAt (surfaceInput x ω) (mosaicRequests c.key.requests) u A b true t s ∧ Alive (surfaceInput x ω) b s ∧
      Tendsto (fun j => (((slotRowValue c.key (x.primary.finite j ω) (x.primary.scale j) u (.terminal i)).getD 0 : ℤ) : ℝ) / x.primary.scale j) atTop
        (𝓝 (path (nd (surfaceInput x ω) b) s 0 + path (nd (surfaceInput x ω) b) s 1)) := by
  have hl : P1311.Legal x.primary ω u c.key.requests := hc.mono fun j hj => hj.1.2.1
  have hS : ∀ᶠ j in atTop, (finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) c.key.requests u).Pairwise MosaicPiece.Separate := hc.mono fun j hj => hj.1.2.2.1
  obtain ⟨s, c1, ha⟩ := P2135.terminal_shape S.fit hl hS S.quiet hr hb
  refine ⟨s, c1, ha, ?_⟩
  have g0 := S.mark.base
  have hf : P873.Follows x.primary ω A b := P2135.follows_of S.fit hl hr hb
  have q1 := start_at S hf c1
  have hsum := (start_sides S q1 0).add (start_sides S q1 1)
  have hup := hsum.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop g0.scale)
  rw [add_zero] at hup
  have key : ∀ᶠ j in atTop, ∃ N : ℕ, (((slotRowValue c.key (x.primary.finite j ω) (x.primary.scale j) u (.terminal i)).getD 0 : ℤ) : ℝ) = N ∧
      ∀ a : SideLengths, a = fs (x.primary.finite j ω) b (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A t) → a.left + a.right ≤ N ∧ N ≤ a.left + a.right + 2 := by
    filter_upwards [hl.at hr, hf] with j hj h1
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hj.2.2.1
    have hz' : mosaicState (x.primary.finite j ω) A (requestStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests c.key.requests) u A t) = some z := hz
    refine ⟨z.disk.filling.1, ?_, ?_⟩
    · simp only [slotRowValue, P1179.pieces_get hr, Option.bind_some, MosaicPiece.terminalDisk, MosaicPiece.terminalCell, hz, Option.map_some, Option.getD_some, Int.cast_natCast]
      split_ifs
      · rfl
      · exact congrArg _ (P966.reroot_degree _ _)
    · rintro a rfl
      rw [← P1311.state_sides h1 hz']
      exact P1457.state_perimeter hz'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum hup ?_ ?_
  · filter_upwards [key, g0.scale.eventually_gt_atTop 0] with j ⟨N, k1, k2⟩ hP
    rw [k1, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hP.le
    have := (k2 _ rfl).1
    simp only [sd, ite_true, one_ne_zero, ite_false]
    exact_mod_cast this
  · filter_upwards [key, g0.scale.eventually_gt_atTop 0] with j ⟨N, k1, k2⟩ hP
    rw [k1, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hP.le
    have := (k2 _ rfl).2
    simp only [sd, ite_true, one_ne_zero, ite_false]
    exact_mod_cast this

end chart
end CriticalFK.P2177

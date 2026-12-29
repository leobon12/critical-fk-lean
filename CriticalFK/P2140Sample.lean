import CriticalFK.P2140Stand
import CriticalFK.P2143Place

/-! P2140: an entry which continues a list, at one sample: the callers below it and their limits satisfy `Lay`; and a listed birth is found in the limit
by its size (`only_birth`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2140
open I01 S08 S48 P1153 P2046
open P1294 (RankedJump jumpSize)
open P1295 (nodePerim)
open P2143 (Placed Sample)
open P1879 (lim Neat)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- Only the birth of the child number k has the size of this child. -/
theorem only_birth (S : Sample x.primary ω) {T L q θ} (Q : Placed (x.primary.limit ω).tree T L q θ) {a : S12.Address} {k : ℕ} {w} (hw : T a = .inr w)
    {s : ℝ≥0} (hs : RankedJump (path w) (life w) k s) {r : ℝ≥0} (hr : jumpSize (path w) r = nodePerim (T (a ++ [k]))) : r = s := by
  obtain ⟨v, hv⟩ := P1160.present_all S.spot.fine.good (L a)
  obtain ⟨τ, I, B, hz⟩ := P2143.births_of S hv
  obtain ⟨h1, h2⟩ := Q.born S a hv B hz k
  obtain ⟨-, w', h3, h4, -⟩ := Q.node a v hv
  cases hw.symm.trans h3
  rw [hw] at h2
  have e1 : s = τ (q a k) - θ a := hs.time_unique h2
  rw [Q.perim S, hz] at hr
  have h0 : 0 < jumpSize (path w) r := by rw [hr]; exact abs_pos.2 (B.jump _)
  have hr0 : 0 < r := pos_iff_ne_zero.2 fun h => by rw [h, P2143.size_zero] at h0; exact lt_irrefl _ h0
  rw [P2143.size_shift (S.route _ v hv) h4 hr0] at hr h0
  obtain ⟨n, hn⟩ := B.all _ (abs_pos.1 h0)
  rw [← hn, ← hz, ← hz] at hr
  obtain rfl := (P2143.perims S (L a)).injective hr
  rw [e1, hn, add_tsub_cancel_left]

variable {c : FiniteChartCode} {b : Fin c.blocks} {i : ℕ} {m : MosaicMarks} {C : ChartCut c}

/-- The callers which enter the disk number i of the block b. -/
abbrev entry (x : RawSurfaceData Ω) (ω : Ω) (b : Fin c.blocks) (i : ℕ) (m : MosaicMarks) (j : ℕ) :
    Option (FanCaller (ST1.representative (x.primary.finite j ω).2.1.1.1)) := cutEntry c (x.primary.finite j ω) (x.primary.scale j) m (some b) i

theorem down_nil {p : PrimaryData Ω} (G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))) : down G [] = G := by
  funext j
  unfold down
  cases G j <;> rfl

/-- An entry whose limit is not fresh is there, and not fresh, for large sizes. -/
theorem old_ev (hC : Tendsto (fun j => finiteChartCut c (x.primary.finite j ω) (x.primary.scale j) m) atTop (𝓝 C)) (h0 : (C.2.1 (some b) i).1 = false) :
    ∀ᶠ j in atTop, ∃ d, entry x ω b i m j = some d ∧ d.fresh = false := by
  have hc : Continuous fun A : ChartCut c => (A.2.1 (some b) i).1 := by fun_prop
  have h1 := (hc.tendsto _).comp hC
  filter_upwards [h1 (IsOpen.mem_nhds (isOpen_discrete {false}) h0)] with j hj
  have hj : ((((entry x ω b i m j)).map (callerMode (x.primary.finite j ω).2.1)).getD freshMode).1 = false := hj
  cases hd : entry x ω b i m j with
  | none => rw [hd] at hj; cases hj
  | some d =>
    refine ⟨d, rfl, ?_⟩
    rw [hd] at hj
    by_contra hf
    rw [Bool.not_eq_false] at hf
    simp [callerMode, hf] at hj

theorem mode_lab {k : ℕ} {x : FiniteSample k} {d : FanCaller (ST1.representative x.1.1)} (hf : d.fresh = false) (n : ℕ) (P u : ℝ) :
    (callerMode x d).2.2.1 = (callerNode x d n P u).2.2.2.2.2.2.2.1 := by
  unfold callerMode; rw [ite_eq_right (by rw [hf]; exact Bool.false_ne_true)]; rfl

/-- The labels of the mode are the labels of the first node. -/
theorem mode_first (hP : Tendsto x.primary.scale atTop atTop)
    (hC : Tendsto (fun j => finiteChartCut c (x.primary.finite j ω) (x.primary.scale j) m) atTop (𝓝 C)) (h0 : (C.2.1 (some b) i).1 = false)
    {w} (hw : C.2.2 (some b) i [] = .inr w) : (C.2.1 (some b) i).2.2.1 = w.2.2.2.2.2.2.2.1 := by
  have hc : Continuous fun A : ChartCut c => (A.2.1 (some b) i).2.2.1 := by fun_prop
  have h1 := (hc.tendsto _).comp hC
  have hl : Continuous fun u : S12.PrimaryNode => u.2.2.2.2.2.2.2.1 := by fun_prop
  have h2 := (hl.tendsto _).comp (flow_at hP hC hw).node
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [old_ev hC h0] with j ⟨d, hd, hf⟩
  have hd : cutEntry c (x.primary.finite j ω) (x.primary.scale j) m (some b) i = some d := hd
  simp only [Function.comp, finiteChartCut, hd, signedMode]
  exact mode_lab hf _ _ _

/-- **The callers below an entry which continues a list.** -/
theorem lay_of (S : Sample x.primary ω) (T : P1697.Typ x.primary ω) (hN : ∀ s, Neat (lim x.primary ω s)) (HH : P1878.Hold x.primary ω)
    (hR : P1471.Rope c x.primary.scale (fun j => x.primary.finite j ω) (x.primary.limit ω).tree m)
    (hC : Tendsto (fun j => finiteChartCut c (x.primary.finite j ω) (x.primary.scale j) m) atTop (𝓝 C)) (h0 : (C.2.1 (some b) i).1 = false)
    {L q θ} (Q : Placed (x.primary.limit ω).tree (C.2.2 (some b) i) L q θ)
    (hL : ∀ a k, ∀ᶠ j in atTop, P1822.entryAt c b i (a ++ [k]) (x.primary.finite j ω) (x.primary.scale j) m = finiteCaller (x.primary.finite j ω) (L (a ++ [k])))
    {W : S12.Address → S12.PrimaryNode} (hW : ∀ a, C.2.2 (some b) i a = .inr (W a)) {h : Table} (hpos : ∀ a, InT h a → 0 < nodePerim (.inr (W a)))
    (hr : InT h []) (hpre : ∀ᶠ j in atTop, ∀ d, entry x ω b i m j = some d → Pre (x.primary.finite j ω).2.1 h d) :
    Lay x.primary ω h (entry x ω b i m) W := by
  have hP := S.seq.scale
  have ho := old_ev hC h0
  obtain ⟨⟨s, b', E, F, hE⟩, hev⟩ := entry_family T hN HH S.seq S.place hR ho
  have fl : ∀ a, Flow (fun j => x.primary.finite j ω) x.primary.scale (down (entry x ω b i m) a) (Encodable.encode a) (W a) := fun a => flow_at hP hC (hW a)
  have hk : ∀ a k, ∀ᶠ j in atTop, down (entry x ω b i m) (a ++ [k]) j = finiteCaller (x.primary.finite j ω) (L (a ++ [k])) := hL
  have root : Group x.primary ω s b' E (entry x ω b i m) (Encodable.encode ([] : S12.Address)) (W []) :=
    ⟨T, hN s, F, by have := fl []; rwa [down_nil] at this, hE, hpos _ hr⟩
  refine ⟨fl, ⟨_, _, _, _, root⟩, fun a ha hf => ?_, fun a => ?_, fun a => ?_, hpre⟩
  · rcases List.eq_nil_or_concat a with rfl | ⟨a, k, rfl⟩
    · rw [down_nil]; exact ⟨_, _, _, _, root⟩
    · rw [List.concat_eq_append] at ha hf ⊢
      obtain ⟨⟨s, b', E, F, hE⟩⟩ := node_family T hN (hk a k) ((hf.and_eventually (fl (a ++ [k])).ex).mono fun j ⟨⟨d, h1, h2⟩, ca, h3⟩ => by
        refine ⟨ca, h3, h2 _ le_rfl ca ?_⟩
        rw [List.take_length]
        unfold down at h3
        rw [h1] at h3; exact h3)
      exact ⟨_, _, _, _, ⟨T, hN s, F, fl _, hE, hpos _ ha⟩⟩
  · rcases List.eq_nil_or_concat a with rfl | ⟨a, k, rfl⟩
    · rw [down_nil]; exact hev
    · rw [List.concat_eq_append]; exact even_node S.seq (hk a k)
  · obtain ⟨v, hv⟩ := P1160.present_all S.spot.fine.good (L a)
    obtain ⟨-, w', h3, -, h4⟩ := Q.node a v hv
    cases (hW a).symm.trans h3
    rw [h4]; exact ENNReal.ofReal_ne_top

/-- If infinitely often all callers down to a keep the list, then the limit tree says so. -/
theorem old_of {p : PrimaryData Ω} {h : Table} {G : ∀ j, Option (FanCaller (ST1.representative (p.finite j ω).2.1.1.1))} {W : S12.Address → S12.PrimaryNode}
    (H : Lay p ω h G W) {T : S12.PrimaryInput} (hW : ∀ a, T a = .inr (W a)) {a : S12.Address} (ho : Often G a) : Old T a := fun n hn => by
  rw [hW]
  have hc : Continuous fun u : S12.PrimaryNode => u.2.2.2.1 := by fun_prop
  have h1 := (hc.tendsto _).comp (H.flow (a.take n)).node
  by_contra hne
  obtain ⟨j, ⟨d, h2, h3⟩, h4, ⟨ca, h5⟩⟩ := (ho.and_eventually ((h1.eventually_ne hne).and (H.flow (a.take n)).ex)).exists
  have h6 : descendCaller (p.finite j ω).2.1 d (a.take n) = some ca := by unfold down at h5; rw [h2] at h5; exact h5
  refine h4 ?_
  simp only [Function.comp, h5, Option.map_some, Option.getD_some, callerNode, h3 n hn ca h6]
  simp

end CriticalFK.P2140

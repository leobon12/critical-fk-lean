import CriticalFK.P2130Level
import CriticalFK.P2046Secure
import CriticalFK.P1302Borel
import CriticalFK.P1490
import CriticalFK.P1468
import CriticalFK.P2138Steps

/-! P2130: with large probability few heights of the frontiers at the ends of the sweeps of a chart were made by small jumps, and the marked loop is not small.
The heights are read from the pieces (`lenAt`), so the bad sets are Borel (`P1302.pieces_reader`); almost surely the constant exists (`P2130Level`), and one
constant serves up to a small mass (`P595.Stable`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2130
open P143 P1644 I01 P1153 P1374 P965 P1856

/-- The length of a side before the step number i of a piece. -/
def lenAt {x : PalmSample} (p : MosaicPiece x) (s : F14.Side) (i : ℕ) : ℕ := ((p.eventBefore i).map fun z => (z.frame.sideList s).length).getD 0

/-- Some sweep of the list has more than b heights made by jumps of size at most d. -/
def Heavy (d b : ℝ) {x : PalmSample} (l : List (MosaicPiece x)) : Prop :=
  ∃ p ∈ l, (∃ a t u, p.request = .sweep a t u) ∧ ∃ s, b < (LowSet (lenAt p s) 0 p.events.length d).ncard

theorem heavy_measurable (c : FiniteChartCode) (P d b : ℝ) :
    MeasurableSet {z : PalmSample × MosaicMarks | Heavy d b (finiteMosaicPieces z.1 P c.key.requests z.2)} := by
  refine measurableSet_setOfPred.2 (P1302.pieces_reader c P (fun x l => Heavy d b l) fun M t u v l => propext ?_)
  unfold Heavy
  simp only [List.mem_map, exists_exists_and_eq_and]
  rfl

theorem heavy_mono {d d' b : ℝ} {x : PalmSample} {l : List (MosaicPiece x)} (h : d ≤ d') : Heavy d b l → Heavy d' b l :=
  fun ⟨p, hp, hr, s, hs⟩ => ⟨p, hp, hr, s, hs.trans_le (by exact_mod_cast ncard_le_ncard (lowSet_mono _ _ _ h) (lowSet_finite ..))⟩

/-- Shift of the window to the start. -/
theorem lowSet_shift (L K : ℕ → ℕ) {l r : ℕ} (hlr : l ≤ r) (h : ∀ i ≤ r - l, K i = L (l + i)) (d : ℝ) : LowSet K 0 (r - l) d = LowSet L l r d := by
  ext y
  constructor
  · rintro ⟨a, i, -, b1, b2, b3, b4⟩
    rw [h _ le_rfl, Nat.add_sub_cancel' hlr] at a
    rw [h i (by omega)] at b2 b4
    rw [h (i+1) (by omega)] at b3 b4
    exact ⟨a, l + i, by omega, by omega, b2, b3, b4⟩
  · rintro ⟨a, i, b0, b1, b2, b3, b4⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le b0
    refine ⟨by rwa [h _ le_rfl, Nat.add_sub_cancel' hlr], i, Nat.zero_le _, by omega, ?_, ?_, ?_⟩
    · rwa [h i (by omega)]
    · rwa [h (i+1) (by omega)]
    · rwa [h i (by omega), h (i+1) (by omega)]

/-- The states before the steps of a sweep, and the last one. -/
theorem before_state {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}
    (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) {i : ℕ} (hi : i ≤ p.events.length) :
    p.eventBefore i = mosaicState x a (p.first + i) := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · subst hp; rfl
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have h3 : p.events[i]? = some p.events[i] := List.getElem?_eq_getElem (by omega)
    have h4 := P1118.sweep_event hp h3
    obtain ⟨c, hc⟩ := P1118.caller_of_trace h4
    obtain ⟨z', -, -, -, -, h5⟩ := P872.step_data hc h4
    unfold MosaicPiece.eventBefore
    rw [ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one, h3, Option.map_some, ← h5]; rfl

theorem lenAt_eq {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}
    (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) (s : F14.Side) {i : ℕ} (hi : i ≤ p.events.length) :
    lenAt p s i = sideLen x a (p.first + i) s := by
  unfold lenAt sideLen
  rw [before_state hp hi]

theorem piece_low {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {p : MosaicPiece x} {j : ℕ} {a : S12.Address} {t u : MosaicTime}
    (hp : p = readMosaicPiece x P (mosaicRequests h) m j (.sweep a t u)) (hle : p.first ≤ p.last) (hn : p.events.length = p.last - p.first) (s : F14.Side) (d : ℝ) :
    LowSet (lenAt p s) 0 p.events.length d = LowSet (fun i => sideLen x a i s) p.first p.last d := by
  rw [hn]
  exact lowSet_shift _ _ hle (fun i hi => lenAt_eq hp s (by omega)) d

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

/-- One sweep of one chart. -/
theorem sweep_small {ω : Ω} {m : MosaicMarks} (S : Set3 p ω m) (hH : ∀ a v, (p.limit ω).tree a = .inr v → Hol (P1644.side (path v), life v)) {h i : ℕ}
    (hA : eventuallyAdmissible p ω h m) {a : S12.Address} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep a t u)) (s : F14.Side) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ᶠ j in atTop, ((LowSet (lenAt (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)) s) 0
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).events.length (p.scale j / (n + 1))).ncard : ℝ) ≤ ε * p.scale j := by
  have g := S.ready.base
  have hV := hA.mono fun j hj => hj.2.1
  have hVi : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).Valid (p.scale j) (mosaicRequests h) m :=
    hV.mono fun j hj => hj _ (P1311.piece_mem hi)
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) a = some c := hVi.mono fun j hj => P1311.state_caller (by exact hj.2.1)
  obtain ⟨b, v, hv, hf⟩ := follow g a hc
  obtain ⟨f, x, C, e⟩ := cut_all S hv hf hc hV (IsCut.sweep_first (List.mem_of_getElem? hi))
  obtain ⟨f', y, C', e'⟩ := cut_all S hv hf hc hV (IsCut.sweep_last (List.mem_of_getElem? hi))
  have W : Win p ω b v f f' x y := ⟨C, C', by
    filter_upwards [e, e', hVi] with j q1 q2 q3
    rw [← q1.1, ← q2.1]
    exact q3.2.2.2.2.2.1.le⟩
  obtain ⟨n, hn⟩ := low_small g hv (S.fine b v hv) (hH b v hv) W (num s) hε
  refine ⟨n, ?_⟩
  filter_upwards [hn, e, e', hVi, hc, hf] with j q0 q1 q2 q3 ⟨c, q4⟩ q5
  rw [piece_low rfl q3.2.2.2.2.2.1.le q3.2.2.2.2.2.2]
  refine le_trans ?_ q0
  have e1 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).first = f j := q1.1
  have e2 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).last = f' j := q2.1
  rw [e1, e2]
  have e3 : ∀ i ≤ f' j, sideLen (p.finite j ω) a i s = len p ω b j i (num s) := fun i hi => sideLen_eq q4 q5 (hi.trans q2.2) s
  have : LowSet (fun i => sideLen (p.finite j ω) a i s) (f j) (f' j) (p.scale j / (n + 1)) ⊆ LowSet (fun i => len p ω b j i (num s)) (f j) (f' j) (p.scale j / (n + 1)) := by
    rintro y ⟨a0, i, b0, b1, b2, b3, b4⟩
    simp only [e3 _ le_rfl, e3 i b1.le, e3 (i+1) b1] at a0 b2 b3 b4
    exact ⟨a0, i, b0, b1, b2, b3, b4⟩
  exact_mod_cast ncard_le_ncard this (lowSet_finite ..)

theorem request_get {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {j : ℕ} {q : MosaicPiece x} (hq : (finiteMosaicPieces x P h m)[j]? = some q) :
    (mosaicRequests h)[j]? = some q.request := by
  unfold finiteMosaicPieces at hq
  rw [List.getElem?_map] at hq
  obtain ⟨⟨r, i⟩, hr, rfl⟩ := Option.map_eq_some_iff.mp hq
  rw [List.getElem?_zipIdx] at hr
  obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at h2
  rw [h1, h2.1]; dsimp only; rw [P873.read_request]

/-- The bad event at one size. -/
def Poor (p : PrimaryData Ω) (h : ℕ) (ε : ℝ) (n j : ℕ) : Set (Ω × MosaicMarks) :=
  {z | Heavy (p.scale j / (n + 1)) (ε * p.scale j) (finiteMosaicPieces (p.finite j z.1) (p.scale j) h z.2) ∨ (palmBlue (p.finite j z.1) : ℝ) ≤ p.scale j / (n + 1)}

theorem poor_mono {h : ℕ} {ε : ℝ} {n n' j : ℕ} (hP : 0 ≤ p.scale j) (hn : n ≤ n') : Poor p h ε n' j ⊆ Poor p h ε n j := by
  have h1 : p.scale j / (n' + 1) ≤ p.scale j / (n + 1) := div_le_div_of_nonneg_left hP (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  rintro z (hz | hz)
  · exact .inl (heavy_mono h1 hz)
  · exact .inr (hz.trans h1)

theorem poor_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : P965.Extraction p) (hm : HasMosaicLimits p) (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → ∃ n : ℕ, ∀ᶠ j in atTop, z ∉ Poor p h ε n j := by
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  filter_upwards [set3_ae h1 h3 hp hm, Measure.quasiMeasurePreserving_fst.ae (hol_ae h1 h3 hp hm)] with z S hH hA
  have g := S.ready.base
  have hP := g.scale.eventually_gt_atTop 0
  -- the marked loop
  obtain ⟨n₀, hn₀⟩ : ∃ n : ℕ, ∀ᶠ j in atTop, p.scale j / (n + 1) < palmBlue (p.finite j z.1) := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt g.len
    refine ⟨n, ?_⟩
    filter_upwards [g.blue.eventually_const_lt hn, hP] with j q1 q2
    rw [lt_div_iff₀ q2] at q1
    calc p.scale j / (n + 1) = 1 / (n + 1) * p.scale j := by ring
      _ < _ := q1
  -- each request
  have key : ∀ i : ℕ, ∀ s : F14.Side, ∃ n : ℕ, ∀ᶠ j in atTop, ∀ a t u, (mosaicRequests h)[i]? = some (.sweep a t u) →
      ((LowSet (lenAt (readMosaicPiece (p.finite j z.1) (p.scale j) (mosaicRequests h) z.2 i (.sweep a t u)) s) 0
      (readMosaicPiece (p.finite j z.1) (p.scale j) (mosaicRequests h) z.2 i (.sweep a t u)).events.length (p.scale j / (n + 1))).ncard : ℝ) ≤ ε * p.scale j := by
    intro i s
    by_cases hi : ∃ a t u, (mosaicRequests h)[i]? = some (.sweep a t u)
    · obtain ⟨a, t, u, hi⟩ := hi
      obtain ⟨n, hn⟩ := sweep_small S hH hA hi s hε
      refine ⟨n, hn.mono fun j hj a' t' u' h' => ?_⟩
      cases hi.symm.trans h'
      exact hj
    · exact ⟨0, .of_forall fun j a t u h' => absurd ⟨a, t, u, h'⟩ hi⟩
  choose N hN using key
  set K := (mosaicRequests h).length
  let B := n₀ + ∑ i ∈ Finset.range K, (N i .left + N i .right)
  have hB : ∀ i < K, ∀ s, N i s ≤ B := fun i hi s => by
    have := Finset.single_le_sum (f := fun i => N i .left + N i .right) (fun i _ => Nat.zero_le _) (Finset.mem_range.2 hi)
    cases s <;> omega
  have hN' : ∀ᶠ j in atTop, ∀ i ∈ Finset.range K, ∀ s ∈ ({.left, .right} : Finset F14.Side), ∀ a t u, (mosaicRequests h)[i]? = some (.sweep a t u) →
      ((LowSet (lenAt (readMosaicPiece (p.finite j z.1) (p.scale j) (mosaicRequests h) z.2 i (.sweep a t u)) s) 0
      (readMosaicPiece (p.finite j z.1) (p.scale j) (mosaicRequests h) z.2 i (.sweep a t u)).events.length (p.scale j / (N i s + 1))).ncard : ℝ) ≤ ε * p.scale j :=
    (Finset.eventually_all _).2 fun i _ => (Finset.eventually_all _).2 fun s _ => hN i s
  refine ⟨B, ?_⟩
  filter_upwards [hN', hn₀, hP] with j q1 q2 q3
  have dm : ∀ {n : ℕ}, n ≤ B → p.scale j / (B + 1) ≤ p.scale j / (n + 1) := fun hn =>
    div_le_div_of_nonneg_left q3.le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
  rintro (⟨q, hq, ⟨a, t, u, hr⟩, s, hs⟩ | hz)
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    have hg := P1118.piece_get hi
    have hri : (mosaicRequests h)[i]? = some (.sweep a t u) := by
      rw [← hr]; exact request_get hi
    rw [hr] at hg
    have hiK : i < K := (List.getElem?_eq_some_iff.1 hri).1
    have h5 := q1 i (Finset.mem_range.2 hiK) s (by cases s <;> simp) a t u hri
    rw [← hg] at h5
    refine absurd hs (not_lt.2 (le_trans ?_ h5))
    exact_mod_cast ncard_le_ncard (lowSet_mono _ _ _ (dm (hB i hiK s))) (lowSet_finite ..)
  · exact absurd hz (not_le.2 ((dm (Nat.le_add_right _ _)).trans_lt q2))

/-- **One constant for all but a small mass.** -/
theorem poor_likely (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (C : Case) (bound : ℕ) {ε : ℝ} (hε : 0 < ε) {θ : ℝ≥0∞} (hθ : θ ≠ 0) :
    ∃ n : ℕ, ∀ᶠ j in atTop, C.stage bound j (Poor C.x.primary C.c.key.requests ε n j) ≤ θ := by
  have H := P2046.case_stable C bound
  obtain ⟨mf, -⟩ := P865.Products.surface_measurable C.blocks.1
  obtain ⟨hp, hm⟩ := P1469.extraction_of (P599.marked_of_surface C.kind C.x C.blocks.1)
  have : IsFiniteMeasure (C.law.restrict (stableChartEvent C.x.primary C.c bound)) := isFiniteMeasure_restrict.2 H.fin
  have hM : ∀ n j, MeasurableSet (Poor C.x.primary C.c.key.requests ε n j) := fun n j =>
    ((heavy_measurable C.c _ _ _).preimage ((mf j).prodMap measurable_id)).union
      (((P1490.blue_measurable {k : ℕ | (k : ℝ) ≤ C.x.primary.scale j / (n + 1)}).preimage (mf j)).preimage measurable_fst)
  -- good samples for the constant n
  let G : ℕ → Set (C.Ω × MosaicMarks) := fun n => {z | ∀ᶠ j in atTop, z ∉ Poor C.x.primary C.c.key.requests ε n j}
  have hG : ∀ n, MeasurableSet (G n) := fun n => by
    have e : G n = ⋃ N, ⋂ j, ⋂ (_ : N ≤ j), (Poor C.x.primary C.c.key.requests ε n j)ᶜ := by
      ext z; simp [G, eventually_atTop]
    rw [e]
    exact .iUnion fun N => .iInter fun j => .iInter fun _ => (hM n j).compl
  obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 (P599.marked_of_surface C.kind C.x C.blocks.1)
  have hP := X.scale.eventually_ge_atTop 0
  have hall : ∀ᵐ z ∂C.law.restrict (stableChartEvent C.x.primary C.c bound), ∃ n, z ∈ G n := by
    filter_upwards [ae_restrict_of_ae (poor_ae h1 h3 hp hm C.c.key.requests hε), ae_restrict_mem₀ H.null] with z q1 q2
    exact q1 (q2.mono fun j hj => hj.2.1)
  have hanti : Antitone fun n => (G n)ᶜ := fun n n' hn => compl_subset_compl.2 fun z hz => by
    filter_upwards [show ∀ᶠ j in atTop, z ∉ Poor C.x.primary C.c.key.requests ε n j from hz, hP] with j q1 q2 q3
    exact q1 (poor_mono q2 hn q3)
  have ht : Tendsto (fun n => C.law.restrict (stableChartEvent C.x.primary C.c bound) (G n)ᶜ) atTop (𝓝 0) := by
    have q := tendsto_measure_iInter_atTop (μ := C.law.restrict (stableChartEvent C.x.primary C.c bound))
      (fun n => (hG n).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have q0 : C.law.restrict (stableChartEvent C.x.primary C.c bound) (⋂ n, (G n)ᶜ) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 (hall.mono fun z ⟨n, hn⟩ h => ?_)
      exact mem_iInter.1 h n hn
    rwa [q0] at q
  have h3θ : θ / 3 ≠ 0 := by simp [hθ]
  have hpos : (0 : ℝ≥0∞) < θ / 3 := pos_iff_ne_zero.2 h3θ
  obtain ⟨n, hn⟩ := (ht.eventually_le_const hpos).exists
  refine ⟨n, ?_⟩
  have hv := H.vanish (C := fun j => Poor C.x.primary C.c.key.requests ε n j ∩ G n) (fun j => ((hM n j).inter (hG n)).nullMeasurableSet)
    (.of_forall fun z => by
      by_cases hz : z ∈ G n
      · exact (show ∀ᶠ j in atTop, z ∉ Poor C.x.primary C.c.key.requests ε n j from hz).mono fun j hj h => hj h.1
      · exact .of_forall fun j h => hz h.2) h3θ
  filter_upwards [hv, H.outside.eventually_le_const hpos] with j q1 q2
  have q3 := H.stage_le j (G n)ᶜ
  calc C.stage bound j (Poor C.x.primary C.c.key.requests ε n j)
      ≤ C.stage bound j ((Poor C.x.primary C.c.key.requests ε n j ∩ G n) ∪ (G n)ᶜ) := measure_mono fun z hz => by
        by_cases h : z ∈ G n
        · exact .inl ⟨hz, h⟩
        · exact .inr h
    _ ≤ θ / 3 + (θ / 3 + θ / 3) := (measure_union_le _ _).trans (add_le_add q1 (q3.trans (add_le_add hn q2)))
    _ = θ := by rw [← add_assoc]; exact ENNReal.add_thirds θ

end CriticalFK.P2130
#print axioms CriticalFK.P2130.poor_likely

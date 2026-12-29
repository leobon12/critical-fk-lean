import CriticalFK.P2123Label
import CriticalFK.P2123Birth
import CriticalFK.P1190Checks

/-! P2123, second half: the entry of a terminal converges if the state in front of it converges. If nothing was peeled and
the caller is fresh, the entry is the caller; otherwise the disk is rooted at the active slot and keeps its old slots. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2123
open I01 S08 P564 P1192

/-- The entry which goes on with the list. -/
def rest {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) (z : PeelState M) : FanCaller M :=
  ⟨z.pointedDisk, d.poolKey, d.originalRim, d.eligible.filter (· ∈ z.pointedDisk.boundary), 0, false, false⟩

variable {c : FiniteChartCode}

theorem stop_read {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) {t a u} (hr : requestAt c t = some (.terminal a u))
    {v} (hv : beforePoint c t x P m = some v) : ∃ z l, mosaicCaller x a = some v.1 ∧ v = (v.1, pointed z) ∧ mosaicState x a l = some z ∧
      (u = .start ↔ l = 0) ∧ terminalRead c t x P m = if l = 0 ∧ v.1.fresh = true then
        (signedMode (some (v.1.positive, callerDirection x.2.1 v.1)) (callerMode x.2.1 v.1), some v.1.disk.filling.1) else
        (signedMode (some (v.1.positive, callerDirection x.2.1 v.1)) (callerMode x.2.1 (rest v.1 z)), some z.pointedDisk.filling.1) := by
  have A : P865.Adm x P (P865.reqs c) m := P865.adm_of hx.1
  have ht : (P865.reqs c)[t]? = some (.terminal a u) := hr
  have hval := A.valid t _ ht
  set p := readMosaicPiece x P (P865.reqs c) m t (.terminal a u) with hpdef
  have hp : (finiteMosaicPieces x P c.key.requests m)[t]? = some p := by
    rw [P865.pieces_get, P865.pieceAt, ht]; rfl
  have hreq : p.request = .terminal a u := rfl
  set l := requestStep x P (P865.reqs c) m a u with hl
  have hlast : p.last = l := rfl
  have hbef : p.before = mosaicState x a l := rfl
  have haft : p.after = mosaicState x a l := rfl
  obtain ⟨p', e1, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans e1)
  obtain ⟨d, e2, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨z, e3, hv⟩ := Option.bind_eq_some_iff.1 hv
  cases Option.some.inj hv
  have e2 : mosaicCaller x a = some d := e2
  rw [hbef] at e3
  have hstart : u = .start ↔ l = 0 := by
    constructor
    · rintro rfl; rfl
    · intro h0
      by_contra hu
      unfold MosaicPiece.Valid at hval
      rw [hreq] at hval
      have : 0 < l := hval.2.2.2.2 hu
      omega
  refine ⟨z, l, e2, rfl, e3, hstart, ?_⟩
  have hsign : terminalSign x p = some (d.positive, callerDirection x.2.1 d) := by
    unfold terminalSign
    rw [hreq]
    change (mosaicCaller x a).map _ = _
    rw [e2]; rfl
  have hentry : terminalEntry x p = if l = 0 ∧ d.fresh = true then some d else some (rest d z) := by
    have hcell : p.terminalCell = some (if l = 0 ∧ d.fresh = true then z.disk else z.pointedDisk) := by
      unfold MosaicPiece.terminalCell
      rw [haft, e3, hlast]
      change some (if l = 0 ∧ ((mosaicCaller x a).map (·.fresh)).getD false = true then _ else _) = _
      rw [e2]; rfl
    unfold terminalEntry
    rw [hcell, hlast]
    change (mosaicCaller x a).bind _ = _
    rw [e2]
    by_cases h : l = 0 ∧ d.fresh = true
    · simp only [Option.bind_some, Option.bind_eq_bind, ite_eq_left h]
    · simp only [Option.bind_some, Option.bind_eq_bind, ite_eq_right h]; rfl
  unfold terminalRead
  simp only [hp, Option.bind_some, hsign, hentry]
  split_ifs <;> rfl

/-- A caller with two old slots on its boundary has a target. -/
theorem target_exists {x : PalmSample} (hV : P1190.Visits x.2.1.2) {a : S12.Address} {d l z} (hd : mosaicCaller x a = some d) (hz : mosaicState x a l = some z)
    {i u : ℕ} (hi : 0 < i) (hu : (pointed z)[i]? = some u) (hel : u ∈ d.eligible) : ∃ t, d.target x.2.1 = some t := by
  have hC := P964.clear_mosaic a hd
  cases ht : d.target x.2.1 with
  | some t => exact ⟨t, rfl⟩
  | none =>
    exfalso
    have hz : P872.before (P872.start x.2.1 d) (callerTrace x.2.1 d) l = some z := by
      rw [P874.requestState_eq hd, P874.requestTrace_eq hd] at hz; exact hz
    have hn : callerTrace x.2.1 d = [] := by simp [callerTrace, ht]
    rcases P1879.before_cases hz with ⟨-, rfl⟩ | ⟨n, e, -, he, -⟩
    · have hne : u ≠ d.active := by
        rintro rfl
        have hlt := (List.getElem?_eq_some_iff.1 hu).1
        have hlen : (pointed (P872.start x.2.1 d)).length = d.disk.boundary.length := List.length_rotate _ _
        have hs : d.sourceIndex < d.disk.boundary.length := by
          rcases (valid_of hC).2.2 with h | h
          · rwa [P656.boundary_length]
          · rw [P656.boundary_length] at hlen; omega
        have hact : (P872.start x.2.1 d).frame.active = d.active := P656.frameAt_active _ hs
        have hnd : (pointed (P872.start x.2.1 d)).Nodup := List.nodup_rotate.2 (P656.boundary_nodup d.disk hC.inj)
        have hmem : d.active ∈ d.disk.boundary := ((hC.el _).1 hel).2
        have h0 : (pointed (P872.start x.2.1 d))[0]? = some d.active := by
          unfold pointed
          rw [hact]
          change (d.disk.boundary.rotate (d.disk.boundary.idxOf d.active))[0]? = _
          have := List.idxOf_lt_length_of_mem hmem
          rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt this, List.getElem?_idxOf hmem]
        obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 h0
        obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 hu
        have := hnd.getElem_inj_iff.1 (q1.trans q2.symm)
        omega
      obtain ⟨j, hj⟩ := P1190.visits_rim (d := d) hV ((hC.el _).1 hel).1
      have hex : ∃ j, ∃ t, d.targetAt x.2.1 j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := ⟨j, u, hj, hel, hne⟩
      obtain ⟨t', h1, -⟩ := Nat.find_spec hex
      unfold FanCaller.target at ht
      rw [dite_eq_left hex, h1] at ht
      cases ht
    · rw [hn] at he; simp at he

/-- The lists of a stopped disk. -/
theorem stopped_of {x : PalmSample} (hV : P1190.Visits x.2.1.2) {a : S12.Address} {d l z} (hd : mosaicCaller x a = some d) (hz : mosaicState x a l = some z)
    {g : EntryFrame} {δ P : ℝ} (hP : 0 < P) (hg : g.Arc) (hS : 0 < g.size) (h1 : δ ≤ g.slope / 2) (h2 : δ ≤ g.size / 2) (h3 : δ ≤ (g.hi - g.lo) / 4)
    (hbig : 4 / (g.size * g.slope * δ) + 2 / (g.size * δ) < P) (hδ : 0 < δ) (hn : PointNear δ P x (d, pointed z) g) :
    z.Valid ∧ ∃ lo n st, Stopped g δ (pointed z) d.originalRim lo n st z.frame.active := by
  obtain ⟨-, -, n1, -, lo, n, st, m1, m2, m3, m4, m5, m6, m7, m8⟩ := hn
  dsimp only at n1 m1 m2 m3 m4 m5 m6 m7 m8
  have hs : 0 < g.slope := hg.2.2.2.2.1
  have hC := P964.clear_mosaic a hd
  set L := pointed z
  set R := d.originalRim
  have b1 : 2 / (g.size * δ) < P := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hbig
  have b2 : 4 / (g.size * g.slope * δ) < P := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hbig
  have hL1 : g.size / 2 * P < L.length := by
    rw [← lt_div_iff₀ hP]; linarith [(abs_lt.1 n1).1]
  have hL0 : (0 : ℝ) < L.length := lt_trans (by positivity) hL1
  have hR1 : g.slope / 2 * L.length < R.length := by
    rw [← lt_div_iff₀ hL0]; linarith [(abs_lt.1 m8).1]
  have hR0 : (0 : ℝ) < R.length := lt_trans (by positivity) hR1
  have c1 : 1 / (L.length : ℝ) < δ := by
    rw [div_lt_iff₀ hL0]
    rw [div_lt_iff₀ (by positivity)] at b1
    nlinarith
  have c2 : 1 / (R.length : ℝ) < δ := by
    rw [div_lt_iff₀ hR0]
    rw [div_lt_iff₀ (by positivity)] at b2
    have e1 : g.slope / 2 * (g.size / 2 * P) < R.length := (mul_lt_mul_of_pos_left hL1 (by positivity)).trans hR1
    nlinarith
  have hn2 : 2 ≤ n := by
    have e1 : (n : ℝ) / R.length = ((lo + n : ℕ) : ℝ) / R.length - lo / R.length := by push_cast; ring
    have e2 : 2 * δ < (n : ℝ) / R.length := by rw [e1]; linarith [(abs_lt.1 m5).2, (abs_lt.1 m6).1]
    rw [lt_div_iff₀ hR0] at e2
    rw [div_lt_iff₀ hR0] at c2
    have : (2 : ℝ) < n := by linarith
    exact_mod_cast this.le
  -- the target
  obtain ⟨u, hu⟩ : ∃ u, L[max st 1]? = some u := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨t, ht⟩ := target_exists hV hd hz (by omega) hu ((m3 _ u (by omega) hu).2 ⟨by omega, by omega⟩)
  have hc := valid_of hC
  have hLn := lined_mosaic a hd
  have hz' : P872.before (P872.start x.2.1 d) (callerTrace x.2.1 d) l = some z := by
    rw [P874.requestState_eq hd, P874.requestTrace_eq hd] at hz; exact hz
  have hv := P1879.state_valid hc ht hC hLn hz'
  have hpt : z.pointedDisk.boundary = L := by rw [(P1879.pointed_rim hv).1, show L = _ from pointed_frame hv]; rfl
  have hL : L = z.frame.active :: P1825.core z.frame := pointed_frame hv
  have S : Strip L R {u | u ∈ R ∧ u ∈ L} lo n st := by
    refine ⟨m1, m2, fun i b hi hb => ?_, m4⟩
    rw [← m3 i b hi hb]
    have hbL : b ∈ L := List.mem_of_getElem? hb
    constructor
    · rintro ⟨h, -⟩
      exact (hC.el b).2 ⟨h, P1879.stop_up hc ht hC hLn hz' h (by rw [hpt]; exact hbL)⟩
    · exact fun h => ⟨((hC.el b).1 h).1, hbL⟩
  refine ⟨hv, lo, n, st, pointed_nodup hv, hC.nodup, S, by rw [hL]; rfl, fun ha => ?_, hn2, c2, c1, m5, m6, m7, m8⟩
  refine active_near hC.nodup (P2123.adj_state hc ht hC hLn hz') hL S (fun b hb => ?_) (by omega) ha
  exact ⟨fun h => h.1, fun h => ⟨h, by rw [hL]; exact List.mem_cons_of_mem _ hb⟩⟩

/-- **The entry which goes on with the list**, for one sample. -/
theorem rest_near {x : PalmSample} (hV : P1190.Visits x.2.1.2) {a : S12.Address} {d l z} (hd : mosaicCaller x a = some d) (hz : mosaicState x a l = some z)
    {g : EntryFrame} {δ P ε : ℝ} (hP : 0 < P) (hg : g.Arc) (hS : 0 < g.size) (h1 : δ ≤ g.slope / 2) (h2 : δ ≤ g.size / 2) (h3 : δ ≤ (g.hi - g.lo) / 4)
    (h4 : (3 + 2 * g.slope) * δ ≤ ε) (hbig : 4 / (g.size * g.slope * δ) + 2 / (g.size * δ) < P) (hδ : 0 < δ) (hn : PointNear δ P x (d, pointed z) g)
    (K : ℕ) (m : MosaicMarks) (b : Bool) : EntryNear ε K P (world c x P m) (signedMode (some (d.positive, b)) (callerMode x.2.1 (rest d z)), some z.pointedDisk.filling.1)
      { g with present := true, fresh := false } := by
  obtain ⟨hv, lo, n, st, S⟩ := stopped_of hV hd hz hP hg hS h1 h2 h3 hbig hδ hn
  have hs : 0 < g.slope := hg.2.2.2.2.1
  have hpt : z.pointedDisk.boundary = pointed z := by rw [(P1879.pointed_rim hv).1, pointed_frame hv]; rfl
  have hfill : z.pointedDisk.filling.1 = (pointed z).length := by rw [← hpt, P656.boundary_length]
  obtain ⟨-, n0, n1, ⟨d', y1, -, y2, y3⟩, -⟩ := hn
  dsimp only at n0 n1 y2 y3
  -- the labels
  have hex : ∀ k, ∃ t, d.targetAt x.2.1 k = some t ∧ t ∈ d.originalRim := fun k => by
    have hR : 0 < d.originalRim.length := by exact_mod_cast S.posR
    have : ∃ i, cyclicSlot d.originalRim.length (targetSeed x.2.1.2 d.poolKey k) = some i := by
      unfold cyclicSlot; rw [dite_eq_left hR]; exact ⟨_, rfl⟩
    obtain ⟨i, hi⟩ := this
    refine ⟨d.originalRim[i.val], ?_, List.getElem_mem _⟩
    simp only [FanCaller.targetAt, hi, Option.bind_eq_bind, Option.bind_some]
    exact List.getElem?_eq_getElem _
  choose T hT hTR using hex
  have hall : ∀ t ∈ d.originalRim, ∃ k, T k = t := fun t ht => by
    obtain ⟨k, hk⟩ := P1190.visits_rim (d := d) hV ht
    exact ⟨k, Option.some.inj ((hT k).symm.trans hk)⟩
  have hlab : ∀ k, (callerMode x.2.1 (rest d z)).2.2.1 k = .inr (((pointed z).idxOf (T k) : ℝ) / (pointed z).length) := fun k => by
    have e : (rest d z).targetAt x.2.1 k = some (T k) := hT k
    simp only [callerMode, rest, Bool.false_eq_true, ite_false, callerNode]
    change (match (rest d z).targetAt x.2.1 k with | none => _ | some slot => _) = _
    rw [e]
    change Sum.inr ((z.pointedDisk.boundary.idxOf (T k) : ℝ) / z.pointedDisk.filling.1) = _
    rw [hpt, hfill]
  obtain ⟨i1, i2⟩ := S.extreme hg h4 hTR hall
  have hδε : δ ≤ ε := by nlinarith
  refine ⟨rfl, ⟨n0, fun h => by cases h⟩, fun k _ k1 k2 => ?_, ?_, ?_, ?_⟩
  · change LabelNear ε ((callerMode x.2.1 (rest d z)).2.2.1 k) (.inr (g.place (poolLabel x g.pool k)))
    change ε ≤ |poolLabel x g.pool k - g.lo| at k1
    change ε ≤ |poolLabel x g.pool k - g.hi| at k2
    rw [label_eq y1 y2 y3 (hT k)] at k1 k2 ⊢
    rw [hlab k]
    exact S.label hg h4 (hTR k) k1 k2
  · change |(z.pointedDisk.filling.1 : ℝ) / P - g.size| < ε
    rw [hfill]; exact n1.trans_le hδε
  · change |(⨅ k, P1192.lowLabel ((callerMode x.2.1 (rest d z)).2.2.1 k)) - g.start| < ε
    simp only [hlab]; exact i1
  · change |(⨆ k, labelOr 0 ((callerMode x.2.1 (rest d z)).2.2.1 k)) - g.stop| < ε
    simp only [hlab]; exact i2

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {bound : ℕ} {s : ChartScales}

theorem visits_ae (hp : IsPrimaryExtraction p) (j : ℕ) : ∀ᵐ ω ∂p.law, P1190.Visits (p.finite j ω).2.1.2 := by
  refine ae_of_ae_map (f := p.finite j) (p := fun x : PalmSample => P1190.Visits x.2.1.2) (hp.2.1 j).2.1.aemeasurable ?_
  rw [(hp.2.1 j).2.2]
  exact ae_of_ae_map (f := P562.palmTape) P562.palmTape_measurable.aemeasurable ((P562.pairLaw_tape_ac _).ae_le P1291.visits_ae)

/-- **The entry of a terminal.** -/
theorem stop_converges (h : IsBlockExtraction p F L) (hc : c.Separable) {t a u} (hr : requestAt c t = some (.terminal a u))
    (hb : PointConverges p c bound s (beforePoint c t)) : EntryConverges p c bound s (terminalRead c t) := by
  obtain ⟨g, hS, hga, hnear⟩ := hb
  have hg := hga.1
  have hs : 0 < g.slope := hg.2.2.2.2.1
  by_cases hk : u = .start ∧ g.fresh = true
  · obtain ⟨hu, hf⟩ := hk
    refine ⟨{ g with present := true }, fun _ => ⟨hS, fun h => absurd (hf.symm.trans h) (by simp)⟩, fun ε hε K => ?_⟩
    refine ((hnear ε hε).and (surely_near h hc univ_mem 0)).mono fun j z hz => ?_
    obtain ⟨⟨v, z1, z2⟩, z3, -⟩ := hz
    obtain ⟨y, l, e1, e2, e3, e4, e5⟩ := stop_read z3 hr z1
    have hl := e4.1 hu
    have hvf : v.1.fresh = true := z2.1.trans hf
    rw [e5, ite_eq_left ⟨hl, hvf⟩]
    have hsize : v.2.length = v.1.disk.filling.1 := by
      subst hl
      have hy : y = P874.start (p.finite j z.1) v.1 := Option.some.inj (e3.symm.trans (P874.requestState_zero e1))
      rw [e2, hy]
      change (List.rotate _ _).length = _
      rw [List.length_rotate]; exact P656.boundary_length v.1.disk
    have hm : callerMode (p.finite j z.1).2.1 v.1 = (true, (v.1.positive, callerDirection (p.finite j z.1).2.1 v.1), freshMode.2.2) := by
      unfold callerMode; rw [ite_eq_left hvf]
    rw [hm]
    obtain ⟨-, w2, w3, -⟩ := z2
    have hmode : ∀ w, ({ g with present := true } : EntryFrame).mode w =
        (true, (g.positive, w.2 g.coin), (fun _ => Sum.inl () : ℕ → Unit ⊕ ℝ), P1192.orderOf fun _ => Sum.inl ()) := fun w => by
      have : ({ g with present := true } : EntryFrame).labels w = fun _ => Sum.inl () := by
        funext k; simp [EntryFrame.labels, hf]
      have e : ({ g with present := true } : EntryFrame).mode w = (g.fresh, ({ g with present := true } : EntryFrame).signs w.2,
          ({ g with present := true } : EntryFrame).labels w, P1192.orderOf (({ g with present := true } : EntryFrame).labels w)) := rfl
      rw [e, this, hf]; rfl
    have hends : ({ g with present := true } : EntryFrame).ends = (1, 0) := by simp [EntryFrame.ends, hf]
    unfold EntryNear
    rw [hmode, hends]
    refine ⟨rfl, ⟨w2, fun h => by cases h⟩, fun k _ _ _ => trivial, ?_, ?_, ?_⟩
    · change |(v.1.disk.filling.1 : ℝ) / p.scale j - g.size| < ε
      rw [← hsize]; exact w3
    · simpa [fixedExtra, signedMode, freshMode, P1192.lowLabel] using hε
    · simpa [fixedExtra, signedMode, freshMode, labelOr] using hε
  · refine ⟨{ g with present := true, fresh := false }, fun _ => ⟨hS, fun _ => hga⟩, fun ε hε K => ?_⟩
    have hhl : 0 < g.hi - g.lo := sub_pos.2 hg.2.1
    set δ := min (min (g.slope / 2) (g.size / 2)) (min ((g.hi - g.lo) / 4) (ε / (3 + 2 * g.slope))) with hδdef
    have hδ : 0 < δ := by positivity
    have q1 : δ ≤ g.slope / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have q2 : δ ≤ g.size / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have q3 : δ ≤ (g.hi - g.lo) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have q4 : (3 + 2 * g.slope) * δ ≤ ε := by
      have : δ ≤ ε / (3 + 2 * g.slope) := (min_le_right _ _).trans (min_le_right _ _)
      rwa [le_div_iff₀' (by positivity)] at this
    have hV := surely_of_key (bound := bound) (s := s) h hc borel (visits_ae h.1.1) (A := fun j z => P1190.Visits (p.finite j z.1).2.1.2)
      fun σ _ => .of_forall fun j z h1 _ _ => h1
    refine (((hnear δ hδ).and hV).and (surely_near h hc univ_mem (4 / (g.size * g.slope * δ) + 2 / (g.size * δ)))).mono fun j z hz => ?_
    obtain ⟨⟨⟨v, z1, z2⟩, z3⟩, z4, -, -, z5⟩ := hz
    obtain ⟨y, l, e1, e2, e3, e4, e5⟩ := stop_read z4 hr z1
    have hnot : ¬ (l = 0 ∧ v.1.fresh = true) := fun hh => hk ⟨e4.2 hh.1, z2.1.symm.trans hh.2⟩
    rw [e5, ite_eq_right hnot]
    rw [e2] at z2
    exact rest_near z3 e1 e3 (lt_trans (by positivity) z5) hg hS q1 q2 q3 q4 z5 hδ z2 K z.2 _

end CriticalFK.P2123
#print axioms CriticalFK.P2123.stop_converges

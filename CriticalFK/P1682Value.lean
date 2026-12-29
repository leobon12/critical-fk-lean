import CriticalFK.P1682Marks
import CriticalFK.P1682Gaps

/-! P1682: every item is a word with cuts, and the item with whole rings has a limit: side values at its caller, its source, and things above the caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1682
open I01 S08 P965 P1153 P1374 P1513 P1645 P1680 P1681

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks} {n : S12.Address}

/-! ## Finite identities -/

/-- A ring makes both sides together longer by its length minus 2. -/
theorem face_length {x : PalmSample} {l : ℕ} {z e s runs} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hs : e.step = .face s runs) :
    (sideLen x n (l + 1) .left : ℤ) + sideLen x n (l + 1) .right = sideLen x n l .left + sideLen x n l .right + runs.length - 2 := by
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x n = some c := by
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
    exact ⟨c, hc⟩
  obtain ⟨z', hz', hv, -, -, h1⟩ := P872.step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-, -, -, hl, -⟩ := hv
  rw [hs] at hl
  simp only [lengthStep] at hl
  split_ifs at hl with h3
  have h4 := Option.some.inj hl
  have e1 : ∀ s, sideLen x n (l + 1) s = e.after.frame.lengths.get s := fun s => by simp only [sideLen, h1]; cases s <;> rfl
  have e2 : ∀ s, sideLen x n l s = z.frame.lengths.get s := fun s => by simp only [sideLen, hz]; cases s <;> rfl
  rw [e1, e1, e2, e2, ← h4]
  cases s <;> simp only [SideLengths.get, SideLengths.set] at h3 ⊢ <;> omega

theorem low_side (n : S12.Address) (s : F14.Side) (t : MosaicTime) (j : ℕ) : lowAt (fun j => p.finite j ω) p.scale h m n t t s j =
    sideLen (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) s := by simp only [lowAt]; rw [low_self]

theorem lows_append (c c' : Lows) (j : ℕ) : lowsAt p ω h m n (c ++ c') j = lowsAt p ω h m n c j + lowsAt p ω h m n c' j := by simp [lowsAt]

theorem lows_both (a : ℤ) (t : MosaicTime) (j : ℕ) : lowsAt p ω h m n (atBoth a t) j = a * both (p.finite j ω) (p.scale j) h m n t := by
  simp only [lowsAt, atBoth, at1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, low_side, both]; ring

theorem lows_one (a : ℤ) (s : F14.Side) (t : MosaicTime) (j : ℕ) : lowsAt p ω h m n [at1 a s t] j =
    a * sideLen (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) s := by
  simp only [lowsAt, at1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, low_side]; ring

/-- The length of a cut ring, from the sides. -/
theorem Spot.ring_both (S : Spot p ω h m) {i ε t u} (hr : (mosaicRequests h)[i]? = some (.chunk n ε t u)) :
    ∀ᶠ j in atTop, (ringLen (p.finite j ω) (p.scale j) h m i : ℤ) =
      both (p.finite j ω) (p.scale j) h m n (.afterJump i) - both (p.finite j ω) (p.scale j) h m n (.beforeJump i) + 2 := by
  obtain ⟨A, y, -, -, hev⟩ := chunk_ring S.site.ready S.legal hr
  have hd := (S.legal.at hr).mono fun j hj => P1311.jump_piece rfl hj
  filter_upwards [hev, hd] with j ⟨z, e, s, runs, h1, h2, _⟩ h3
  have h4 : (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome := by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h3
    obtain ⟨k, h5, -⟩ := Option.bind_eq_some_iff.1 hq
    simp only [designatedStep, hr, ite_true, h5]; rfl
  rw [ringLen_chunk hr h1 h2]
  unfold both
  rw [after_eq h4, face_length h1.1 h1.2 h2]
  ring

/-! ## Words -/

theorem word_seen {ring : Bool} (hring : ring = false) {y : ℕ → ℤ} (hy : Seen ring (fun j => p.finite j ω) p.scale h m n y) :
    ∃ W : Word, (∀ a ∈ W, Clock h a.2) ∧ y =ᶠ[atTop] fun j => evalW (p.finite j ω) (p.scale j) h m W := by
  induction hy with
  | const n c => exact ⟨[(c, .one)], by simp [Clock], .of_forall fun j => by simp [evalW, Atom.num]⟩
  | @low n s t u ht hu => exact ⟨[(1, .low n t u s)], by simp [Clock, ht, hu], .of_forall fun j => by simp [evalW, Atom.num, lowAt]⟩
  | source n => exact ⟨[(1, .source n)], by simp [Clock], .of_forall fun j => by simp [evalW, Atom.num]⟩
  | sub _ _ ih₁ ih₂ =>
    obtain ⟨W₁, h1, h2⟩ := ih₁
    obtain ⟨W₂, h3, h4⟩ := ih₂
    refine ⟨W₁ ++ W₂.map fun a => (-a.1, a.2), fun a ha => ?_, ?_⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact h1 a ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact h3 b hb
    · filter_upwards [h2, h4] with j e1 e2
      rw [eval_append, eval_neg, e1, e2]; ring
  | congr _ he ih =>
    obtain ⟨W, h1, h2⟩ := ih
    exact ⟨W, h1, he.symm.trans h2⟩
  | up _ _ _ _ _ ih => exact ih
  | slice h0 => rw [hring] at h0; cases h0
  | blue h0 => rw [hring] at h0; cases h0
  | red h0 => rw [hring] at h0; cases h0
  | inner h0 => rw [hring] at h0; cases h0

/-- A reading which is an item from some size on, up to a constant. -/
theorem splits_seen (_ : Spot p ω h m) {x : Item} (hx : cutsOf h 1 x = []) {y : ℕ → ℤ} (hy : Seen false (fun j => p.finite j ω) p.scale h m n y)
    (he : ∀ᶠ j in atTop, x.num (p.finite j ω) (p.scale j) h m = y j) : Splits p ω h m x := by
  obtain ⟨W, h1, h2⟩ := word_seen rfl hy
  refine ⟨W, h1, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [he, h2] with j e1 e2
  rw [hx, e1, e2]; simp [rest]

theorem seen_both {i r} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) :
    Seen false (fun j => p.finite j ω) p.scale h m n (fun j => both (p.finite j ω) (p.scale j) h m n (.beforeJump i)) ∧
      Seen false (fun j => p.finite j ω) p.scale h m n (fun j => both (p.finite j ω) (p.scale j) h m n (.afterJump i)) :=
  ⟨(Seen.before hr ha hj .left).add (Seen.before hr ha hj .right), (Seen.after hr ha hj .left).add (Seen.after hr ha hj .right)⟩

/-- **Every item is a word with cuts.** -/
theorem splits_of (S : Spot p ω h m) (hT : ∀ n, (Item.target n).Ok p (ω, m) h → ∃ ε q f y, Place p ω h m n ε q f y) {x : Item} (hx : x.Ok p (ω, m) h) :
    Splits p ω h m x := by
  cases x with
  | sweep i s =>
    obtain ⟨n, t, u, hr⟩ := hx
    have hm := List.mem_of_getElem? hr
    refine splits_seen S (n := n) rfl ((Seen.low (s := s) (.sweep_last hm) (.sweep_last hm)).sub (Seen.low (s := s) (.sweep_first hm) (.sweep_first hm)))
      (.of_forall fun j => ?_)
    simp only [Item.num, hr, low_side]
  | bridge i =>
    obtain ⟨n, ε, hr⟩ := hx
    obtain ⟨h1, h2⟩ := seen_both (p := p) (ω := ω) (m := m) hr rfl rfl
    exact splits_seen S rfl ((h1.sub h2).subc 2) (.of_forall fun j => by simp only [Item.num, hr]; rfl)
  | ring i =>
    obtain ⟨r, hr, hc⟩ := hx
    have cut : ∀ t u, Cuts r → cutsOf h 1 (.ring i) = [(1, i, u), (-1, i, t)] →
        (∀ x P, Item.num x P h m (.ring i) = cutNum x P h m i u - cutNum x P h m i t) → Splits p ω h m (.ring i) := fun t u hcut e1 e2 => by
      obtain ⟨y, -, hy1, hy2⟩ := ring_limits S.site.ready S.slice S.legal hr hcut
      have g1 := S.times (cutsOf_good (h := h) (e := 1) (x := .ring i) (a := (1, i, u)) (by rw [e1]; simp))
      have g2 := S.times (cutsOf_good (h := h) (e := 1) (x := .ring i) (a := (-1, i, t)) (by rw [e1]; simp))
      refine ⟨[], by simp, ?_⟩
      have h1 := ((hy2 false u g1.1 g1.2.1).sub (hy2 false t g2.1 g2.2.1)).sub ((hy1.const_mul (mosaicTime m u)).sub (hy1.const_mul (mosaicTime m t)))
      rw [show y * mosaicTime m u - y * mosaicTime m t - (mosaicTime m u * y - mosaicTime m t * y) = 0 by ring] at h1
      refine h1.congr fun j => ?_
      rw [e1, e2]
      simp only [ringNum, cutNum, rest, evalW, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false]
      push_cast; ring
    cases r with
    | face n ε =>
      obtain ⟨h1, h2⟩ := seen_both (p := p) (ω := ω) (m := m) hr rfl rfl
      refine splits_seen S ?_ ((h2.sub h1).addc 2) (.of_forall fun j => by simp only [Item.num, hr]; rfl)
      simp only [cutsOf, hr]
    | chunk n ε t u => exact cut t u (.inr ⟨n, ε, t, u, rfl⟩) (by simp only [cutsOf, hr]) fun x P => by simp only [Item.num, hr]
    | central t u => exact cut t u (.inl ⟨t, u, rfl⟩) (by simp only [cutsOf, hr]) fun x P => by simp only [Item.num, hr]
    | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | source n => exact splits_seen S rfl (Seen.source n) (.of_forall fun _ => rfl)
  | target n =>
    obtain ⟨ε, q, f, y, -, h1, h2⟩ := hT n hx
    have hn : Here p ω n := hx.2.mono fun j hj => Option.isSome_iff_exists.1 hj.1
    obtain ⟨W, h3, h4⟩ : ∃ W : Word, (∀ a ∈ W, Clock h a.2) ∧ y =ᶠ[atTop] fun j => evalW (p.finite j ω) (p.scale j) h m W := by
      rcases h1 with ⟨d, hd⟩ | ⟨n₁, -, h1⟩
      · exact ⟨[(d, .one)], by simp [Clock], hd.mono fun j hj => by simp [evalW, Atom.num, hj]⟩
      · exact word_seen rfl h1
    have hs : Seen false (fun j => p.finite j ω) p.scale h m n fun j => ε * sideLen (p.finite j ω) n 0 .left +
        q * (sideLen (p.finite j ω) n 0 .left + sideLen (p.finite j ω) n 0 .right + 2) + f * sourceAt (p.finite j ω) n :=
      (((Seen.side n .left).zsmul ε).add ((((Seen.side n .left).add (Seen.side n .right)).addc 2).zsmul q)).add ((Seen.source n).zsmul f)
    obtain ⟨W', h5, h6⟩ := word_seen rfl hs
    refine ⟨W' ++ W, fun a ha => (List.mem_append.1 ha).elim (h5 a) (h3 a), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [h2, h4, h6, rim_ev S.site.ready hn] with j e1 e2 e3 e4
    have e5 : (Item.target n).num (p.finite j ω) (p.scale j) h m = evalW (p.finite j ω) (p.scale j) h m (W' ++ W) := by
      rw [eval_append, ← e2, ← e3, ← e4.1]; exact e1
    rw [e5]; simp [rest, cutsOf]

/-! ## Limits -/

/-- The source of a fresh caller. -/
theorem fresh_lim (S : Spot p ω h m) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    (hn : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ c.fresh = true) :
    Tendsto (fun j => (sourceAt (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 ((p.limit ω).sources (Encodable.encode a) * tot (path v) 0)) := by
  have S' := S.site
  have C := S'.ready.conv
  have hfr := P964.fresh_fin C (S'.keyed a)
  have h0 : (P964.limT (p.limit ω) a).1 ≠ 0 := by
    obtain ⟨j, ⟨c, h1, h2⟩, h3, h4⟩ := (hn.and (hf.and hfr)).exists
    rw [← h3, h1] at h4
    simp only [Option.map_some, h2, Option.some.injEq] at h4
    exact of_decide_eq_true h4.symm
  have l1 : Tendsto (fun j => (P964.finT (p.finite j ω) a).1) atTop (𝓝 (P964.limT (p.limit ω) a).1) := (continuous_fst.tendsto _).comp (C.fin a)
  have l2 : Tendsto (fun j => (P964.finT (p.finite j ω) a).2.1) atTop (𝓝 (P964.limT (p.limit ω) a).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp (C.fin a)
  have e0 : (P964.limT (p.limit ω) a).1 = (p.limit ω).sources (Encodable.encode a) := by
    refine tendsto_nhds_unique l1 (Tendsto.congr' ?_ l2)
    filter_upwards [hfr, P964.fin_val C a] with j h2 ⟨c, hc, h3, h4⟩
    rw [hc] at h2
    simp only [Option.map_some, ne_eq, h0, not_false_eq_true, decide_true, Option.some.injEq] at h2
    rw [h4, P964.valT_source h3, ite_eq_left h2]
  have hR := rim_lim S' hv hf
  have hpos : 0 < tot (path v) 0 := by
    obtain ⟨v', hv', hg⟩ := P964.present C.good a
    cases hv.symm.trans hv'
    exact hg.start
  have l3 : Tendsto (fun j => 1 / (rimLen (p.finite j ω) n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (top_of S'.ready.base.scale hpos hR)
  have l4 : Tendsto (fun j => (sourceAt (p.finite j ω) n : ℝ) / rimLen (p.finite j ω) n - (P964.finT (p.finite j ω) a).1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ l3
    filter_upwards [hf, P964.fin_val C a, P964.fin_seed C (S'.keyed a)] with j h1 ⟨c, hc, h3, h4⟩ h5
    rw [h4] at h5
    have h6 := P964.source_near (P964.clear_mosaic n (h1.trans hc)) h3 h5
    rw [Real.norm_eq_abs, sourceAt_eq (h1.trans hc), rimLen_eq (h1.trans hc), h4, Int.cast_natCast, Int.cast_natCast]
    exact h6
  have l5 := (l4.add l1).mul hR
  rw [zero_add, e0] at l5
  refine l5.congr' ?_
  filter_upwards [(top_of S'.ready.base.scale hpos hR).eventually_gt_atTop 0] with j hj
  rw [sub_add_cancel, div_mul_div_comm, mul_comm (rimLen _ _ : ℝ), mul_div_mul_right _ _ hj.ne']

/-- Number of steps from the root of the side. -/
def dep (A : S12.Address) : ℕ := (P661.sideOf A).2.length

theorem not_below {A B : S12.Address} (hd : dep B ≤ dep A) (hne : B ≠ A) : ¬ Below A B := fun ⟨h1, h2⟩ => by
  refine hne ?_
  rw [← P661.sideAddress_sideOf A, ← P661.sideAddress_sideOf B, h1, h2.eq_of_length (le_antisymm h2.length_le hd)]

/-- A reading above the caller has a limit which reads less deep addresses. -/
theorem above_lim (S : Spot p ω h m) {A : S12.Address} (hf : P873.Follows p ω n A) {y : ℕ → ℤ}
    (hy : Fixed y ∨ ∃ n₁, P1680.Parent p ω h m n₁ n ∧ Seen false (fun j => p.finite j ω) p.scale h m n₁ y) :
    ∃ C : Tree, (∀ q ∈ C.2, dep q.1 < dep A) ∧ Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 (treeVal h m (p.limit ω) C)) := by
  rcases hy with h1 | ⟨n₁, H, hs⟩
  · exact ⟨(0, []), by simp, by simpa [treeVal] using fixed_limit S.site.ready.base.scale h1⟩
  · rw [← P661.sideAddress_sideOf A] at hf
    obtain ⟨b', i, hb, hf'⟩ := H.kid_side S.site.ready hf
    obtain ⟨C, h2, h3⟩ := has_code S.site (P661.sideOf A).1 _ b' rfl n₁ y hf' hs
    have hl : b'.length < dep A := by unfold dep; rw [hb]; simp
    refine ⟨(0, C.map fun q => (S48.sideAddress (P661.sideOf A).1 (b'.take q.1), q.2)), fun q hq => ?_, h3.trans_eq (congrArg 𝓝 ?_)⟩
    · obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
      unfold dep
      rw [P1679.sideOf_sideAddress]
      exact lt_of_le_of_lt (by simp) hl
    · simp only [treeVal, val, List.map_map, Int.cast_zero, zero_mul, zero_add]
      rfl

/-- The limits of one item at its own caller. The numbers `ε q f` are those of the target of the caller. -/
structure Own (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n A : S12.Address) (ε f' : ℤ) (e : ℤ) (x : Item) (c : F14.Side → ℤ) (f : ℤ) (C : Tree) : Prop where
  up : ∀ q ∈ C.2, ¬ Below A q.1
  start : c .left - c .right = if x = .target n then e * ε else 0
  src : f = if x = .source n then e else if x = .target n then e * f' else 0
  lim : Tendsto (fun j => (e : ℝ) * (x.bare (p.finite j ω) (p.scale j) h m : ℝ) / p.scale j) atTop
    (𝓝 (lowSum h m (pathAt (p.limit ω) A) ([at1 (c .left) .left .start, at1 (c .right) .right .start] ++ ownOf h n e x) +
      f * (p.limit ω).sources (Encodable.encode A) * (p.limit ω).perimeter A + treeVal h m (p.limit ω) C))

/-- All cuts of an item belong to the clock of its caller. -/
theorem own_cuts {e : ℤ} {x : Item} : ∀ q ∈ ownOf h n e x, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2 := by
  intro q hq
  have jc : ∀ {i r} {a b : ℤ}, (mosaicRequests h)[i]? = some r → r.address = n → r.isJump = true → ∀ {t t'}, (t = .beforeJump i ∨ t = .afterJump i) →
      (t' = .beforeJump i ∨ t' = .afterJump i) → q ∈ atBoth a t ++ atBoth b t' → IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2 := by
    intro i r a b hr ha hj t t' ht ht' hq
    have k : ∀ t, (t = .beforeJump i ∨ t = .afterJump i) → IsCut h n t := fun t ht => by
      rcases ht with rfl | rfl
      exacts [.before hr ha hj, .after hr ha hj]
    simp only [atBoth, at1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | (rfl | rfl)
    exacts [⟨k _ ht, k _ ht⟩, ⟨k _ ht, k _ ht⟩, ⟨k _ ht', k _ ht'⟩, ⟨k _ ht', k _ ht'⟩]
  cases x with
  | sweep i s =>
    simp only [ownOf] at hq
    split at hq
    · rename_i n' t u hr
      split_ifs at hq with hn
      · subst hn
        have hm := List.mem_of_getElem? hr
        simp only [at1, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        exacts [⟨.sweep_last hm, .sweep_last hm⟩, ⟨.sweep_first hm, .sweep_first hm⟩]
      · simp at hq
    · simp at hq
  | bridge i =>
    simp only [ownOf] at hq
    split at hq
    · rename_i n' ε hr
      split_ifs at hq with hn
      · exact jc hr hn rfl (.inl rfl) (.inr rfl) hq
      · simp at hq
    · simp at hq
  | ring i =>
    simp only [ownOf] at hq
    split at hq
    · rename_i n' ε hr
      split_ifs at hq with hn
      · exact jc hr hn rfl (.inr rfl) (.inl rfl) hq
      · simp at hq
    · rename_i n' ε t u hr
      split_ifs at hq with hn
      · exact jc hr hn rfl (.inr rfl) (.inl rfl) hq
      · simp at hq
    · simp at hq
  | _ => simp [ownOf] at hq

theorem start_cuts (c : F14.Side → ℤ) : ∀ q ∈ [at1 (c .left) .left .start, at1 (c .right) .right .start], IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2 := by
  intro q hq
  simp only [at1, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact ⟨.start, .start⟩

end CriticalFK.P1682
#print axioms CriticalFK.P1682.splits_of

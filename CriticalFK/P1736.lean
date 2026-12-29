import CriticalFK.P1682Plan

/-! P1736: **names of the coordinates** (`P1682.Gap4`): every first coordinate of a chart is an item, and different coordinates are different items. The key of a
coordinate is a function (`keyOf`) of the item and of the sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1736
open I01 S08 P965 P1645 P1681 P1682

/-! ## Ranks -/

theorem rank_get {α : Type} (f : α → Bool) {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) (hf : f a = true) :
    (l.filter f)[((l.take i).filter f).length]? = some a := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have e : l = l.take i ++ l[i] :: l.drop (i + 1) := by rw [List.getElem_cons_drop, List.take_append_drop]
  conv_lhs => rw [e]
  rw [List.filter_append, List.filter_cons_of_pos hf]
  have : (l.take i ++ l[i] :: l.drop (i + 1)).take i = l.take i := by rw [← e]
  rw [this, List.getElem?_append_right le_rfl]
  simp

theorem piece_rank {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} (f : MosaicRequest → Bool)
    (hr : (mosaicRequests h)[i]? = some r) (hf : f r = true) :
    ((finiteMosaicPieces x P h m).filter fun p => f p.request)[(((mosaicRequests h).take i).filter f).length]? =
      some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  have h1 := rank_get (fun p : MosaicPiece x => f p.request) (P1159.piece_at (x := x) (P := P) (m := m) hr)
    (by simpa only [P562.readMosaicPiece_request] using hf)
  have e : ((mosaicRequests h).take i) = ((finiteMosaicPieces x P h m).take i).map (·.request) := by
    have e1 : (finiteMosaicPieces x P h m).map (·.request) = mosaicRequests h := by
      unfold finiteMosaicPieces
      rw [List.map_map, show ((fun p : MosaicPiece x => p.request) ∘ fun q : MosaicRequest × ℕ => readMosaicPiece x P (mosaicRequests h) m q.2 q.1) = Prod.fst from
        funext fun q => P562.readMosaicPiece_request ..]
      simp
    rw [List.map_take, e1]
  have e2 : (((mosaicRequests h).take i).filter f).length = (((finiteMosaicPieces x P h m).take i).filter fun p => f p.request).length := by
    rw [e, List.filter_map, List.length_map]; rfl
  rw [e2]; exact h1

/-! ## Jumps -/

theorem jump_data {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} {n ε f} (hr : (mosaicRequests h)[i]? = some r)
    (ha : P1311.asks r = some (n, ε, f)) (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) :
    ∃ k e z, mosaicJump x n P ε f (m.2[i]?.getD 0) = some (k, e) ∧ (mosaicTrace x n)[k]? = some e ∧ mosaicState x n k = some z ∧
      requestStep x P (mosaicRequests h) m n (.beforeJump i) = k ∧ requestStep x P (mosaicRequests h) m n (.afterJump i) = k + 1 ∧
      (f = false → ∃ s l, e.step = .bridge s l) ∧ (f = true → ∃ s v, e.step = .face s v) := by
  obtain ⟨⟨k, e⟩, hj⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece ha hv)
  obtain ⟨k', h1, h2⟩ := Option.bind_eq_some_iff.1 hj
  obtain ⟨e', h2, h3⟩ := Option.bind_eq_some_iff.1 h2
  cases h3
  have hc : ∃ c, mosaicCaller x n = some c := by
    cases hc : mosaicCaller x n with
    | none => simp [mosaicTrace, hc] at h2
    | some c => exact ⟨c, rfl⟩
  obtain ⟨c, hc⟩ := hc
  obtain ⟨z, hz, -⟩ := P872.step_data hc h2
  have hd : designatedStep x P (mosaicRequests h) m n i = some k := by
    cases r <;> simp only [P1311.asks, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ha <;> obtain ⟨rfl, rfl, rfl⟩ := ha <;>
      simp only [designatedStep, hr, ite_true] <;> exact h1
  have h4 := (List.mem_filter.1 (List.mem_of_getElem? h1)).2
  simp only [h2, Option.map_some] at h4
  refine ⟨k, e, z, hj, h2, hz, by simp [requestStep, hd], by simp [requestStep, hd], fun hf => ?_, fun hf => ?_⟩ <;>
    cases hs : e.step <;> simp [hs, hf] at h4 ⊢

theorem both_step (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t : MosaicTime) {k : ℕ}
    (hk : requestStep x P (mosaicRequests h) m n t = k) : both x P h m n t = (sideLen x n k .left : ℤ) + sideLen x n k .right := by
  unfold both; rw [hk]

/-! ## The value of a coordinate of a request -/

theorem bridge_val {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {n ε} (hr : (mosaicRequests h)[i]? = some (.bridge n ε))
    (hv : (readMosaicPiece x P (mosaicRequests h) m i (.bridge n ε)).Valid P (mosaicRequests h) m) :
    mosaicFirstValue x P h m (.bridge i) = (Item.bridge i).num x P h m := by
  obtain ⟨k, e, z, h1, h2, h3, h4, h5, h6, -⟩ := jump_data hr rfl hv
  obtain ⟨s, l, hs⟩ := h6 rfl
  have h7 := P1680.bridge_length h3 h2 hs
  have e1 : mosaicFirstValue x P h m (.bridge i) = l := by
    simp [mosaicFirstValue, P1159.piece_at hr, readMosaicPiece, MosaicRequest.address, h1, hs]
  rw [e1]
  simp only [Item.num, hr, both_step x P h m n _ h4, both_step x P h m n _ h5]
  linarith

theorem ring_val {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {r} (hr : (mosaicRequests h)[i]? = some r) (hc : r.isChunk = true)
    (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) :
    mosaicFirstValue x P h m (.outer (chunkRank (mosaicRequests h) i)) = (Item.ring i).num x P h m := by
  have e0 : mosaicFirstValue x P h m (.outer (chunkRank (mosaicRequests h) i)) = (readMosaicPiece x P (mosaicRequests h) m i r).outerCount := by
    have := piece_rank (x := x) (P := P) (m := m) MosaicRequest.isChunk hr hc
    simp only [mosaicFirstValue, pieceWithChunk, chunkRank, this, Option.map_some, Option.getD_some]
  rw [e0]
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | central t u =>
    have h1 : (readMosaicPiece x P (mosaicRequests h) m i (.central t u)).outerStart < (readMosaicPiece x P (mosaicRequests h) m i (.central t u)).outerStop :=
      hv.2.2.2.2.2.2.2.2.2.1
    simp only [Item.num, hr, cutNum, P1681.ringLen_central hr, MosaicPiece.outerCount]
    rw [Nat.cast_sub h1.le]
    rfl
  | face n ε =>
    obtain ⟨k, e, z, h1, h2, h3, h4, h5, -, h6⟩ := jump_data hr rfl hv
    obtain ⟨s, v, hs⟩ := h6 rfl
    have h7 := face_length h3 h2 hs
    simp only [Item.num, hr, both_step x P h m n _ h4, both_step x P h m n _ h5]
    have : (readMosaicPiece x P (mosaicRequests h) m i (.face n ε)).outerCount = v.length := by
      simp [readMosaicPiece, MosaicRequest.address, h1, hs, MosaicPiece.outerCount]
    rw [this]
    linarith
  | chunk n ε t u =>
    obtain ⟨k, e, z, h1, h2, h3, h4, h5, -, h6⟩ := jump_data hr rfl hv
    obtain ⟨s, v, hs⟩ := h6 rfl
    have hl : ringLen x P h m i = v.length := by simp [ringLen, hr, h4, h2, hs, P1311.runsOf]
    have h8 := hv.2.2.2
    rw [P562.readMosaicPiece_request] at h8
    have h9 := h8.2.2.2.2.2.2.2.1
    have q1 : (readMosaicPiece x P (mosaicRequests h) m i (.chunk n ε t u)).outerStart = ⌊(v.length : ℝ) * mosaicTime m t⌋₊ := by
      simp [readMosaicPiece, MosaicRequest.address, h1, hs]
    have q2 : (readMosaicPiece x P (mosaicRequests h) m i (.chunk n ε t u)).outerStop = ⌊(v.length : ℝ) * mosaicTime m u⌋₊ := by
      simp [readMosaicPiece, MosaicRequest.address, h1, hs]
    simp only [Item.num, hr, cutNum, hl, MosaicPiece.outerCount]
    rw [Nat.cast_sub h9.le, q1, q2]

/-- The key of the side change of a sweep. -/
def sweepKey (k : ℕ) : F14.Side → S12.CoordinateKey
  | .left => .sweepLeft k
  | .right => .sweepRight k

theorem sweep_val {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks} {n t u} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) (s : F14.Side) :
    mosaicFirstValue x P h m (sweepKey (sweepRank (mosaicRequests h) i) s) = (Item.sweep i s).num x P h m := by
  have h1 := piece_rank (x := x) (P := P) (m := m) MosaicRequest.isSweep hr rfl
  have e : ∀ l, (((mosaicState x n l).map fun w : PeelState (ST1.representative x.2.1.1.1) => w.frame.lengths).getD (⟨0, 0⟩ : SideLengths)).left =
      sideLen x n l .left ∧ (((mosaicState x n l).map fun w : PeelState (ST1.representative x.2.1.1.1) => w.frame.lengths).getD (⟨0, 0⟩ : SideLengths)).right =
      sideLen x n l .right := fun l => by
    unfold sideLen
    cases mosaicState x n l <;> exact ⟨rfl, rfl⟩
  cases s <;>
    simp only [sweepKey, mosaicFirstValue, pieceWithSweep, sweepRank, h1, Option.map_some, Option.getD_some, Item.num, hr, MosaicPiece.sideChange, ← (e _).1, ← (e _).2] <;> rfl

/-! ## Keys -/

/-- The key of an item. -/
def keyOf (h : ℕ) (x : PalmSample) : Item → S12.CoordinateKey
  | .sweep i s => sweepKey (sweepRank (mosaicRequests h) i) s
  | .bridge i => .bridge i
  | .ring i => .outer (chunkRank (mosaicRequests h) i)
  | .source n => .freshMark (Encodable.encode n) 0
  | .target n => .freshMark (Encodable.encode (targetKey x n).1) (targetKey x n).2

/-- The value of a chart coordinate with a given key. -/
def keyVal (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : S12.CoordinateKey → ℤ
  | .freshMark birth j => birthMarkValue x ((Encodable.decode birth).getD [], j)
  | a => mosaicFirstValue x P h m a

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem coordY_key (c : FiniteChartCode) (z : Ω × MosaicMarks) (j : ℕ) (i : Fin c.key.schema.first.length) :
    P881.coordY p c z j i = keyVal (p.finite j z.1) (p.scale j) c.key.requests z.2 c.key.schema.first[i] := by
  change (match c.key.schema.first[i] with
    | .freshMark birth j' => birthMarkValue (p.finite j z.1) ((Encodable.decode birth).getD [], j')
    | a => mosaicFirstValue (p.finite j z.1) (p.scale j) c.key.requests z.2 a) = _
  cases c.key.schema.first[i] <;> rfl

/-- An item with the key `k`. -/
def Fits (p : PrimaryData Ω) (z : Ω × MosaicMarks) (h : ℕ) (k : S12.CoordinateKey) (it : Item) : Prop :=
  it.Ok p z h ∧ ∀ᶠ j in atTop, k = keyOf h (p.finite j z.1) it ∧ keyVal (p.finite j z.1) (p.scale j) h z.2 k = it.num (p.finite j z.1) (p.scale j) h z.2

/-- Coordinates which are no marks. -/
theorem old_fits {z : Ω × MosaicMarks} {h : ℕ} (hl : P1311.Legal p z.1 z.2 h) {k : S12.CoordinateKey} (hk : k ∈ (mosaicSchema (mosaicRequests h)).first)
    (hn : ∀ b j, k ≠ .freshMark b j) : ∃ it, Fits p z h k it := by
  obtain ⟨⟨r, i⟩, h1, h2⟩ := List.mem_flatMap.1 hk
  have hr : (mosaicRequests h)[i]? = some r := List.mem_zipIdx_iff_getElem?.1 h1
  have ring : r.isChunk = true → k = .outer (chunkRank (mosaicRequests h) i) → ∃ it, Fits p z h k it := fun hc e => by
    subst e
    exact ⟨.ring i, ⟨r, hr, hc⟩, (hl.at hr).mono fun j hj => ⟨rfl, ring_val hr hc hj⟩⟩
  cases r with
  | fresh a => exact absurd (List.mem_singleton.1 h2) (hn _ _)
  | terminal => cases h2
  | central | face | chunk => exact ring rfl (List.mem_singleton.1 h2)
  | bridge n ε =>
    obtain rfl := List.mem_singleton.1 h2
    exact ⟨.bridge i, ⟨n, ε, hr⟩, (hl.at hr).mono fun j hj => ⟨rfl, bridge_val hr hj⟩⟩
  | sweep n t u =>
    rcases List.mem_cons.1 h2 with rfl | h2
    · exact ⟨.sweep i .left, ⟨n, t, u, hr⟩, .of_forall fun j => ⟨rfl, sweep_val hr .left⟩⟩
    · obtain rfl := List.mem_singleton.1 h2
      exact ⟨.sweep i .right, ⟨n, t, u, hr⟩, .of_forall fun j => ⟨rfl, sweep_val hr .right⟩⟩

/-! ## Marks -/

theorem mark_caller {x : PalmSample} {h : ℕ} {q : BirthMark} (hq : q ∈ chartMarkKeys x h) :
    ∃ r ∈ mosaicRequests h, q ∈ callerMarkKeys x r.address := by
  obtain ⟨r, hr, h1⟩ := List.mem_flatMap.1 (List.mem_dedup.1 hq)
  refine ⟨r, hr, ?_⟩
  split at h1
  · cases h1
  · cases h1
  · exact h1

theorem key_target {x : PalmSample} {n b : S12.Address} {i : ℕ} (h : (b, i + 1) ∈ callerMarkKeys x n) :
    targetKey x n = (b, i + 1) ∧ (targetPoolIndex x n).isSome ∧ (mosaicCaller x n).isSome := by
  unfold callerMarkKeys at h
  rcases List.mem_cons.1 h with h | h
  · cases h
  · obtain ⟨i', h1, h2⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
    cases h2
    refine ⟨by simp [targetKey, h1], by simp [h1], ?_⟩
    cases hc : mosaicCaller x n with
    | none => simp [targetPoolIndex, hc] at h1
    | some c => rfl

theorem key_source {x : PalmSample} {n b : S12.Address} (h : (b, 0) ∈ callerMarkKeys x n) : b = poolBirth x n := by
  unfold callerMarkKeys at h
  rcases List.mem_cons.1 h with h | h
  · exact congrArg Prod.fst h
  · obtain ⟨i', h1, h2⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
    cases h2

theorem birth_prefix (x : PalmSample) (n : S12.Address) : poolBirth x n <+: n := by
  unfold poolBirth
  split
  · exact List.prefix_rfl
  · exact List.take_prefix _ _

theorem source_val (x : PalmSample) (n : S12.Address) : birthMarkValue x (n, 0) = sourceAt x n := by
  unfold birthMarkValue sourceAt
  cases mosaicCaller x n <;> rfl

/-- The callers of requests are there. -/
theorem caller_some {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} (ha : finiteMosaicAdmissible x P h m) {r} (hr : r ∈ mosaicRequests h) :
    ∃ c, mosaicCaller x r.address = some c := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  exact P964.piece_caller (ha.2.1 _ (P1311.piece_mem hi)).2.1

theorem source_fits {z : Ω × MosaicMarks} {h : ℕ} (ha : eventuallyAdmissible p z.1 h z.2) {b : S12.Address}
    (hk : ∀ᶠ j in atTop, (b, 0) ∈ chartMarkKeys (p.finite j z.1) h) : Fits p z h (.freshMark (Encodable.encode b) 0) (.source b) := by
  refine ⟨⟨?_, ?_⟩, .of_forall fun j => ⟨rfl, ?_⟩⟩
  · obtain ⟨j, hj⟩ := hk.exists
    obtain ⟨r, hr, h1⟩ := mark_caller hj
    exact ⟨r, hr, key_source h1 ▸ birth_prefix _ _⟩
  · filter_upwards [hk, ha] with j hj h2
    obtain ⟨r, hr, h1⟩ := mark_caller hj
    obtain ⟨c, hc⟩ := caller_some h2 hr
    obtain ⟨D, s, hD⟩ := P1311.birth_fresh hc
    exact ⟨_, key_source h1 ▸ hD, rfl⟩
  · simp only [keyVal, Encodable.encodek, Option.getD_some, Item.num]
    exact source_val _ _

theorem target_fits {z : Ω × MosaicMarks} {h : ℕ} (hs : ∀ r ∈ mosaicRequests h, ∃ q, ∀ᶠ j in atTop, callerMarkKeys (p.finite j z.1) r.address = q)
    {b : S12.Address} {i : ℕ} (hk : ∀ᶠ j in atTop, (b, i + 1) ∈ chartMarkKeys (p.finite j z.1) h) :
    ∃ it, Fits p z h (.freshMark (Encodable.encode b) (i + 1)) it := by
  -- one request serves infinitely many samples, hence all large ones
  obtain ⟨r, hr, h1⟩ : ∃ r ∈ mosaicRequests h, ∃ᶠ j in atTop, (b, i + 1) ∈ callerMarkKeys (p.finite j z.1) r.address := by
    by_contra hn
    push Not at hn
    have h2 : ∀ᶠ j in atTop, ∀ r ∈ (mosaicRequests h).toFinset, (b, i + 1) ∉ callerMarkKeys (p.finite j z.1) r.address :=
      (Finset.eventually_all _).2 fun r hr => hn r (List.mem_toFinset.1 hr)
    obtain ⟨j, h3, h4⟩ := (hk.and h2).exists
    obtain ⟨r, hr, h5⟩ := mark_caller h3
    exact h4 r (List.mem_toFinset.2 hr) h5
  obtain ⟨q, hq⟩ := hs r hr
  have h2 : ∀ᶠ j in atTop, (b, i + 1) ∈ callerMarkKeys (p.finite j z.1) r.address := by
    obtain ⟨j, h3, h4⟩ := (h1.and_eventually hq).exists
    rw [h4] at h3
    exact hq.mono fun j hj => hj ▸ h3
  refine ⟨.target r.address, ⟨⟨r, hr, rfl⟩, h2.mono fun j hj => (key_target hj).2.symm⟩, h2.mono fun j hj => ?_⟩
  have e := (key_target hj).1
  refine ⟨by simp only [keyOf, e], ?_⟩
  simp only [keyVal, Encodable.encodek, Option.getD_some, Item.num, e]

/-! ## The schema has no key twice -/

theorem schema_nodup {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) : c.key.schema.first.Nodup := by
  have hm : c.key.marks = chartMarkKeys x c.key.requests := (congrArg (fun c : FiniteChartCode => c.key.marks) hR.2).symm
  have h1 : (mosaicSchema (mosaicRequests c.key.requests)).first.Nodup := hR.1.2.2.2.2.2.2.2.1
  refine List.nodup_append'.2 ⟨h1.filter _, ?_, ?_⟩
  · refine List.Nodup.map (fun a b hab => ?_) (by rw [hm]; exact List.nodup_dedup _)
    obtain ⟨h2, h3⟩ := S12.CoordinateKey.freshMark.inj hab
    exact Prod.ext (Encodable.encode_injective h2) h3
  · intro k hk hk'
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hk'
    simpa using (List.mem_filter.1 hk).2

/-- **Names of the coordinates.** -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1682.Gap4 := by
  intro Ω _ p hp hm c bound
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    exacts [P964.ext_raw hT hF ⟨hp, hm⟩, P964.ext_exact hT hF hp]
  have pp := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have key : ∀ᵐ ω ∂p.law, P1374.Base p ω ∧ P964.Conv p ω ∧ ∀ A, P964.Keyed (P964.limT (p.limit ω) A) := by
    filter_upwards [P964.base_ae X, X.conv, P964.keyed_ae hT hF X] with ω a1 a2 a3 using ⟨a1, a2, a3⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae key] with z ⟨a1, a2, a3⟩ hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.mono fun j hj => hj.2
  have ha : eventuallyAdmissible p z.1 c.key.requests z.2 := hR.mono fun j hj => hj.1
  have hl : P1311.Legal p z.1 z.2 c.key.requests := ha.mono fun j hj => hj.2.1
  have hmk : ∀ᶠ j in atTop, c.key.marks = chartMarkKeys (p.finite j z.1) c.key.requests :=
    hR.mono fun j hj => (congrArg (fun c : FiniteChartCode => c.key.marks) hj.2).symm
  have hs : ∀ r ∈ mosaicRequests c.key.requests, ∃ q, ∀ᶠ j in atTop, callerMarkKeys (p.finite j z.1) r.address = q := fun r hr =>
    P964.keys_stable a1 a2 a3 r.address (ha.mono fun j hj => ⟨caller_some hj hr, fun i hi l hl c d => hj.2.2.2.2.2.2.2.2.2 r hr r hr i hi l hl c d⟩)
  have hex : ∀ i : Fin c.key.schema.first.length, ∃ it, Fits p z c.key.requests c.key.schema.first[i] it := by
    intro i
    have hi : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
    generalize c.key.schema.first[i] = k at hi
    rcases List.mem_append.1 hi with h1 | h1
    · obtain ⟨h2, h3⟩ := List.mem_filter.1 h1
      exact old_fits hl h2 fun b j e => by subst e; simp at h3
    · obtain ⟨⟨b, l⟩, h2, rfl⟩ := List.mem_map.1 h1
      have h3 : ∀ᶠ j in atTop, (b, l) ∈ chartMarkKeys (p.finite j z.1) c.key.requests := hmk.mono fun j hj => hj ▸ h2
      cases l with
      | zero => exact ⟨_, source_fits ha h3⟩
      | succ l => exact target_fits hs h3
  choose it hit using hex
  refine ⟨it, fun i i' e => ?_, fun i => ⟨(hit i).1, (hit i).2.mono fun j hj => (coordY_key c z j i).trans hj.2⟩⟩
  obtain ⟨j, h1, h2, h3⟩ := ((hit i).2.and ((hit i').2.and hR)).exists
  have h4 : c.key.schema.first[i] = c.key.schema.first[i'] := by rw [h1.1, h2.1, e]
  exact Fin.ext ((List.Nodup.getElem_inj_iff (schema_nodup h3)).1 h4)

end CriticalFK.P1736
#print axioms CriticalFK.P1736.Gap4_of

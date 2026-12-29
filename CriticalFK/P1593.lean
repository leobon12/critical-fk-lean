import CriticalFK.P1593Pieces
import CriticalFK.P1302Plan

/-! P1593: `P1302.Gap1` (`SizesStay`): at almost every sample with its marks the charts of one type stay in one tube of
sizes. A chart which occurs infinitely often has valid pieces at all large sizes (`P1513.settle`), then every size
converges to a positive limit. The premises are the named statements `S48.TreeExists`, `S48.FanTheorem`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1593
open I01 S08 P1153 P1374 P1644 P965

/-! ## One finite chart -/

section one
variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

theorem requests_of (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    (finiteMosaicPieces x P h m).map (·.request) = mosaicRequests h := by
  unfold finiteMosaicPieces
  rw [List.map_map]
  have : (fun q : MosaicPiece x => q.request) ∘ (fun q : MosaicRequest × ℕ => readMosaicPiece x P (mosaicRequests h) m q.2 q.1) = Prod.fst := by
    funext q; simp [P562.readMosaicPiece_request]
  exact (congrArg (fun f => List.map f _) this).trans (by simp)

theorem count_of (f : MosaicRequest → Bool) :
    ((finiteMosaicPieces x P h m).filter fun q => f q.request).length = ((mosaicRequests h).filter f).length := by
  conv_rhs => rw [← requests_of x P h m, List.filter_map, List.length_map]
  rfl

/-- The piece with a given rank among those of one kind. -/
theorem rank_piece (x : PalmSample) (P : ℝ) (m : MosaicMarks) (f : MosaicRequest → Bool) {i : ℕ} (hi : i < ((mosaicRequests h).filter f).length) :
    ∃ n r, (mosaicRequests h)[n]? = some r ∧ f r = true ∧ ∀ x P m,
      ((finiteMosaicPieces x P h m).filter fun q => f q.request)[i]? = some (readMosaicPiece x P (mosaicRequests h) m n r) := by
  rcases P1311.ranked h f i with h1 | h1
  · have h2 := h1 x P m
    rw [List.getElem?_eq_none_iff, count_of] at h2
    omega
  · exact h1

/-- An admissible mosaic has a piece, so its central pair is there. -/
theorem some_caller (hx : finiteMosaicAdmissible x P h m) : ∃ (b : S12.Address) (c : _), mosaicCaller x b = some c := by
  cases hq : mosaicRequests h with
  | nil =>
    have h1 := hx.2.2.2.1
    have h2 : finiteMosaicPieces x P h m = [] := by simp [finiteMosaicPieces, hq]
    rw [h2] at h1
    simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty] at h1
    have h3 : ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val (markedLoop x).start (ST1.triangleCorner 0) ∈
      (∅ : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)) := h1 ▸ mem_univ _
    exact absurd h3 (notMem_empty _)
  | cons r l =>
    have hr : (mosaicRequests h)[0]? = some r := by rw [hq]; rfl
    have hv := hx.2.1 _ (P1311.piece_mem hr)
    exact ⟨r.address, P1311.state_caller ((P1457.piece_after hr hv).2 ▸ hv.2.2.1)⟩

theorem red_root {b : S12.Address} {c} (hc : mosaicCaller x b = some c) :
    ∃ c₀, mosaicCaller x [0] = some c₀ ∧ c₀.disk.filling.1 = palmRed x := by
  obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp hc
  refine ⟨freshCaller x.2.1 pair.2 true, by simp [mosaicCaller, hp, descendMosaicCaller], ?_⟩
  unfold embeddedCut at hp
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
  split_ifs at hp with h
  cases Option.some.inj hp
  rfl

/-- A mark of a chart belongs to a complete birth. -/
theorem mark_birth {c : FiniteChartCode} (hx : c.Realized x P m) {key : BirthMark} (hk : key ∈ c.key.marks) :
    ∃ D e, mosaicCaller x key.1 = some (freshCaller x.2.1 D e) := by
  have hk' : key ∈ chartMarkKeys x c.key.requests := by
    have := congrArg (fun d : FiniteChartCode => d.key.marks) hx.2
    rw [← this] at hk; exact hk
  obtain ⟨r, hr, h3⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hk')
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hr
  have hv := hx.1.2.1 _ (P1311.piece_mem hn)
  obtain ⟨d, hd⟩ := P1311.state_caller ((P1457.piece_after hn hv).2 ▸ hv.2.2.1)
  have h5 : key ∈ callerMarkKeys x r.address := by
    split at h3
    · simp at h3
    · simp at h3
    · exact h3
  have h6 : key.1 = poolBirth x r.address := by
    simp only [callerMarkKeys, List.mem_cons, Option.mem_toList, Option.map_eq_some_iff] at h5
    rcases h5 with rfl | ⟨k, -, rfl⟩ <;> rfl
  exact h6 ▸ P1311.birth_fresh hd

theorem spot_le (N : ℕ) (u : ℝ) : P1311.spot N u ≤ N := by
  unfold P1311.spot
  cases h : cyclicSlot N u with
  | none => simp
  | some i => simp

theorem birth_le {b : S12.Address} {D e} (hb : mosaicCaller x b = some (freshCaller x.2.1 D e)) (i : ℕ) :
    0 ≤ birthMarkValue x (b, i) ∧ birthMarkValue x (b, i) ≤ D.filling.1 := by
  have hl : (freshCaller x.2.1 D e).originalRim.length = D.filling.1 := by
    simp only [freshCaller, List.length_rotate, P656.boundary_length]
  unfold birthMarkValue
  simp only [hb]
  rcases i with - | j
  · have h1 : (freshCaller x.2.1 D e).sourceIndex ≤ D.filling.1 := spot_le _ (sourceSeed x.2.1.2 D.key)
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 h1⟩
  · dsimp only
    generalize (freshCaller x.2.1 D e).targetAt x.2.1 j = o
    cases o with
    | none => simp
    | some t =>
      refine ⟨by simp, ?_⟩
      have := List.idxOf_le_length (a := t) (l := (freshCaller x.2.1 D e).originalRim)
      rw [hl] at this
      simpa using this

/-- What is asked of the numbers of one chart, before the first coordinates. -/
structure Tubed (c : FiniteChartCode) (K P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop where
  size : ∀ (n : ℕ) (r), (mosaicRequests c.key.requests)[n]? = some r →
    ∀ k ∈ P1302.pieceSizes (readMosaicPiece x P (mosaicRequests c.key.requests) m n r), Ok K P (k : ℕ)
  outer : ∀ (n : ℕ) (r), (mosaicRequests c.key.requests)[n]? = some r → r.isChunk = true →
    Ok K P ((readMosaicPiece x P (mosaicRequests c.key.requests) m n r).outerCount : ℕ)
  rim : ∀ key ∈ c.key.marks, ∀ d, mosaicCaller x key.1 = some d → Ok K P (d.disk.filling.1 : ℕ)
  blue : Ok K P (palmBlue x : ℕ)
  red : Ok K P (palmRed x : ℕ)
  time : ∀ (n : ℕ) (r), (mosaicRequests c.key.requests)[n]? = some r → r.isSweep = true →
    Ok K (F05.peelingTime P) (((readMosaicPiece x P (mosaicRequests c.key.requests) m n r).last -
      (readMosaicPiece x P (mosaicRequests c.key.requests) m n r).first : ℕ) : ℝ)

variable {c : FiniteChartCode} {K : ℝ}

/-- Side changes are bounded by the perimeters at the two ends. -/
theorem side_le (hx : c.Realized x P m) (ht : Tubed c K P x m) {n : ℕ} {b t u}
    (hr : (mosaicRequests c.key.requests)[n]? = some (.sweep b t u)) :
    |((readMosaicPiece x P (mosaicRequests c.key.requests) m n (.sweep b t u)).sideChange.1 : ℝ)| ≤ K * P ∧
    |((readMosaicPiece x P (mosaicRequests c.key.requests) m n (.sweep b t u)).sideChange.2 : ℝ)| ≤ K * P := by
  have hv := hx.1.2.1 _ (P1311.piece_mem hr)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  have hz' := (P1457.state_perimeter ((piece_before hr hv).symm.trans hz)).1
  have hw' := (P1457.state_perimeter ((P1457.piece_after hr hv).2.symm.trans hw)).1
  have k1 := (ht.size n _ hr z.disk.filling.1 (by simp [P1302.pieceSizes, hz])).2
  have k2 := (ht.size n _ hr w.disk.filling.1 (by simp [P1302.pieceSizes, hw])).2
  have key : ∀ a b : ℕ, a ≤ z.disk.filling.1 → b ≤ w.disk.filling.1 → |(b : ℝ) - a| ≤ K * P := fun a b ha hb => by
    have h1 : (a : ℝ) ≤ z.disk.filling.1 := by exact_mod_cast ha
    have h2 : (b : ℝ) ≤ w.disk.filling.1 := by exact_mod_cast hb
    have h3 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  simp only [MosaicPiece.sideChange, hz, hw, Option.map_some, Option.getD_some]
  push_cast
  exact ⟨key _ _ (by omega) (by omega), key _ _ (by omega) (by omega)⟩

/-- **The first coordinates.** -/
theorem first_le (h0 : 0 ≤ K * P) (hx : c.Realized x P m) (ht : Tubed c K P x m) (i : Fin c.key.schema.first.length) :
    |((chartCoordinates c.key x P m).Y i : ℝ)| ≤ K * P := by
  have hmem : c.key.schema.first[i] ∈ c.key.schema.first := List.getElem_mem _
  simp only [chartCoordinates]
  generalize c.key.schema.first[i] = key at hmem ⊢
  rcases List.mem_append.mp hmem with h1 | h1
  · obtain ⟨h2, h3⟩ := List.mem_filter.mp h1
    cases key with
    | freshMark b k => simp at h3
    | outer k =>
      rcases P1311.ranked c.key.requests MosaicRequest.isChunk k with q1 | ⟨n, r, q1, q2, q3⟩
      · simpa [mosaicFirstValue, pieceWithChunk, q1] using h0
      · simpa [mosaicFirstValue, pieceWithChunk, q3] using (ht.outer n r q1 q2).2
    | bridge k =>
      obtain ⟨⟨r, n⟩, q1, q2⟩ := List.mem_flatMap.mp h2
      have q3 := List.mem_zipIdx_iff_getElem?.mp q1
      cases r <;> simp [requestCoordinates] at q2
      subst q2
      rename_i b ε
      obtain ⟨j, e, w1, -, w2, -, w3, -, -, w4, -⟩ := jump_read q3 rfl (hx.1.2.1 _ (P1311.piece_mem q3))
      have w5 := child_size w2
      have w6 := (ht.size _ _ q3 e.child.filling.1 (by simp [P1302.pieceSizes, w4, P562.readMosaicPiece_request, MosaicRequest.isJump])).2
      simp only [mosaicFirstValue, P1179.pieces_get q3, Option.bind_some, w4, List.head?_cons, Option.map_some]
      cases hs : e.step with
      | bridge s j => rw [hs] at w5; simp only at w5; simpa [w5] using w6
      | face s v => rw [hs] at w3; simp [isFace] at w3
    | sweepLeft k =>
      rcases P1311.ranked c.key.requests MosaicRequest.isSweep k with q1 | ⟨n, r, q1, q2, q3⟩
      · simpa [mosaicFirstValue, pieceWithSweep, q1] using h0
      · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at q2
        simpa [mosaicFirstValue, pieceWithSweep, q3] using (side_le hx ht q1).1
    | sweepRight k =>
      rcases P1311.ranked c.key.requests MosaicRequest.isSweep k with q1 | ⟨n, r, q1, q2, q3⟩
      · simpa [mosaicFirstValue, pieceWithSweep, q1] using h0
      · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at q2
        simpa [mosaicFirstValue, pieceWithSweep, q3] using (side_le hx ht q1).2
  · obtain ⟨⟨b, k⟩, h2, rfl⟩ := List.mem_map.mp h1
    obtain ⟨D, e, h3⟩ := mark_birth hx h2
    obtain ⟨h4, h5⟩ := birth_le h3 k
    have h6 := (ht.rim _ h2 _ h3).2
    simp only [Encodable.encodek, Option.getD_some]
    have h4' : (0:ℝ) ≤ birthMarkValue x (b, k) := by exact_mod_cast h4
    have h5' : (birthMarkValue x (b, k) : ℝ) ≤ D.filling.1 := by exact_mod_cast h5
    rw [abs_of_nonneg h4']
    exact h5'.trans h6

/-- **The clauses of `SizesOk`.** -/
theorem sizes_of (h0 : 0 ≤ K * P) (hx : c.Realized x P m) (ht : Tubed c K P x m) : P1302.SizesOk c K P x m := by
  refine ⟨fun k hk => ?_, first_le h0 hx ht, fun i => ?_, fun i => ?_⟩
  · rcases List.mem_append.1 hk with hk | hk
    · rcases List.mem_append.1 hk with hk | hk
      · obtain ⟨q, hq, hk⟩ := List.mem_flatMap.1 hk
        obtain ⟨⟨r, n⟩, h1, rfl⟩ := List.mem_map.1 hq
        exact ht.size n r (List.mem_zipIdx_iff_getElem?.mp h1) k hk
      · obtain ⟨key, h1, rfl⟩ := List.mem_map.1 hk
        obtain ⟨D, e, h2⟩ := mark_birth hx h1
        have h3 := ht.rim key h1 _ h2
        have hl : (freshCaller x.2.1 D e).originalRim.length = D.filling.1 := by
          simp only [freshCaller, List.length_rotate, P656.boundary_length]
        simp only [h2, Option.map_some, Option.getD_some, hl]
        exact h3
    · rcases List.mem_cons.1 hk with rfl | hk
      · exact ht.blue
      · rw [List.mem_singleton.1 hk]; exact ht.red
  · obtain ⟨n, r, h1, h2, h3⟩ := rank_piece x P m MosaicRequest.isSweep i.isLt
    have h4 : (chartCoordinates c.key x P m).elapsed i = (readMosaicPiece x P (mosaicRequests c.key.requests) m n r).last -
        (readMosaicPiece x P (mosaicRequests c.key.requests) m n r).first := by
      change ((pieceWithSweep (finiteMosaicPieces x P c.key.requests m) i).map (fun p => p.last-p.first)).getD 0 = _
      rw [pieceWithSweep, h3]; rfl
    rw [h4]
    exact ht.time n r h1 h2
  · obtain ⟨n, r, h1, h2, h3⟩ := rank_piece x P m MosaicRequest.isChunk i.isLt
    have h4 : mosaicOuter x P c.key.requests m i = ((readMosaicPiece x P (mosaicRequests c.key.requests) m n r).outerCount : ℕ) := by
      unfold mosaicOuter
      rw [pieceWithChunk, h3]; rfl
    rw [h4, Int.cast_natCast]
    exact (ht.outer n r h1 h2).1

end one

/-! ## One sample -/

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

theorem held_requests {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {h : ℕ} {f : MosaicRequest → Prop} {A : ℕ → MosaicRequest → ℕ → ℝ → Prop}
    (H : ∀ n r, (mosaicRequests h)[n]? = some r → f r → Held P (A n r)) :
    Held P fun j x => ∃ n r, (mosaicRequests h)[n]? = some r ∧ f r ∧ A n r j x := by
  refine (held_all hP (List.finite_toSet (mosaicRequests h).zipIdx) (A := fun i j x => f i.1 ∧ A i.2 i.1 j x) fun i hi => ?_).sub
    (.of_forall fun j x ⟨n, r, h1, h2, h3⟩ => ⟨(r, n), List.mem_zipIdx_iff_getElem?.mpr h1, h2, h3⟩)
  by_cases hf : f i.1
  · exact (H i.2 i.1 (List.mem_zipIdx_iff_getElem?.mp hi) hf).sub (.of_forall fun j x hx => hx.2)
  · exact ⟨1, le_rfl, .of_forall fun j x hx => absurd hx.1 hf⟩

/-- **A chart which occurs infinitely often stays in one tube.** -/
theorem tubed_of (S : Site p ω m c.key.requests) (hc : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m → Tubed c K (p.scale j) (p.finite j ω) m := by
  have hP := S.good.scale
  have hT := T_atTop (p := p) hP
  have h1 := held_requests hP (f := fun _ => True) fun n r hr _ => piece_held S hr
  have h2 := held_requests hP (f := fun r => r.isChunk = true) fun n r hr hf => outer_held S hr hf
  have h3 := held_all hP (List.finite_toSet c.key.marks)
    (A := fun key j x => ∃ d, mosaicCaller (p.finite j ω) key.1 = some d ∧ x = d.disk.filling.1) fun key hk =>
      caller_held S (hc.mono fun j hj => by obtain ⟨D, e, h⟩ := mark_birth hj hk; exact ⟨_, h⟩)
  have h4 : Held p.scale fun j x => x = (palmBlue (p.finite j ω) : ℕ) :=
    held_lim hP S.good.len S.good.blue (.of_forall fun j x hx => by rw [hx]; exact ⟨le_rfl, by linarith⟩)
  have hroot : ∃ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) [0] = some d := hc.mono fun j hj => by
    obtain ⟨b, d, hd⟩ := some_caller hj.1
    obtain ⟨d', h, -⟩ := red_root hd
    exact ⟨d', h⟩
  have h5 := caller_held S hroot
  have h6 := held_requests hT (f := fun r => r.isSweep = true)
    (A := fun n r j x => x = (((readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n r).last -
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n r).first : ℕ) : ℝ)) fun n r hr hf => by
    cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at hf
    exact sweep_held S (hc.mono fun j hj => hj.1.2.2.1) hr
  obtain ⟨K, k1, k2⟩ := (((h1.or hP h2).or hP h3).or hP h4).or hP h5
  obtain ⟨K', k1', k2'⟩ := h6
  refine ⟨max K K', le_max_of_le_left k1, ?_⟩
  filter_upwards [k2, k2', hP.eventually_gt_atTop 0, hT.eventually_gt_atTop 0] with j q q' p0 t0 hj
  have up : ∀ x, _ → Ok (max K K') (p.scale j) x := fun x hx => (q x hx).mono p0 k1 (le_max_left _ _)
  refine ⟨fun n r hr k hk => up _ (.inl (.inl (.inl (.inl ⟨n, r, hr, trivial, k, hk, rfl⟩)))),
    fun n r hr hf => up _ (.inl (.inl (.inl (.inr ⟨n, r, hr, hf, rfl⟩)))),
    fun key hk d hd => up _ (.inl (.inl (.inr ⟨key, hk, d, hd, rfl⟩))), up _ (.inl (.inr rfl)), up _ (.inr ?_),
    fun n r hr hf => (q' _ ⟨n, r, hr, hf, rfl⟩).mono t0 k1' (le_max_right _ _)⟩
  obtain ⟨b, d, hd⟩ := some_caller hj.1
  obtain ⟨d', h, h'⟩ := red_root hd
  exact ⟨d', h, by rw [h']⟩

theorem sizes_stay (S : Set3 p ω m) (g : P1311.Good p ω) (hP : ∀ j, 1 < p.scale j) (c : FiniteChartCode) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m →
      P1302.SizesOk c K (p.scale j) (p.finite j ω) m := by
  by_cases hc : ∃ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m
  · have hl : P1311.Legal p ω m c.key.requests := P1513.settle S.ready _ (hc.mono fun j hj => hj.1.2.1)
    obtain ⟨K, h1, h2⟩ := tubed_of ⟨S, g, hl⟩ hc
    refine ⟨K, h1, h2.mono fun j hj hx => sizes_of ?_ hx (hj hx)⟩
    have := hP j
    positivity
  · exact ⟨1, le_rfl, (not_frequently.1 hc).mono fun j hj hx => absurd hx hj⟩

/-- **`P1302.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1302.Gap1 := by
  intro Ω _ p F L hex c _ hP
  have hp : IsPrimaryExtraction p := hex.1.1
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have : IsProbabilityMeasure p.law := hp.2.2.1.1
  filter_upwards [set3_ae h1 h3 (.inl hp) hex.1.2, Measure.quasiMeasurePreserving_fst.ae (P1457.good_ae h1 h3 hp)] with z S g
  exact sizes_stay S g hP c

end CriticalFK.P1593
#print axioms CriticalFK.P1593.Gap1_of

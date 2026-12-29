import CriticalFK.P1799Path

/-! P1799: one node of the tree: the children of an explicit chart, the slices of its rings, and what is small in it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1799
open I01 P873 P865 P1629
open P872 (Cut InteriorSeeds ringBlock)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-! ### Children -/

/-- The step behind the name of a child. -/
theorem name_step {x : PalmSample} {n : S12.Address} {c d} (hc : mosaicCaller x n = some c) {f : Bool} {κ' : ℚ} {ρ : ℕ}
    (hd : mosaicCaller x (child n (Encodable.encode (f, κ', ρ))) = some d) :
    ∃ l e, (mosaicJumpIndices x n (palmBlue x) κ' f)[ρ]? = some l ∧ (mosaicTrace x n)[l]? = some e ∧ d = detachedCaller x.2.1 c e ∧
      ((∃ side runs, e.step = .face side runs) ↔ f = true) := by
  have ht : mosaicTrace x n = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
  rw [mosaicCaller_child, hc, Option.bind_some] at hd
  simp only [descendMosaicCaller, Encodable.encodek, Bind.bind, Option.bind_some] at hd
  split_ifs at hd
  obtain ⟨l, h1, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨e, h2, hd⟩ := Option.bind_eq_some_iff.1 hd
  have h1' : (mosaicJumpIndices x n (palmBlue x) κ' f)[ρ]? = some l := by unfold mosaicJumpIndices; rw [ht]; exact h1
  refine ⟨l, e, h1', by rw [ht]; exact h2, (Option.some.inj hd).symm, ?_⟩
  have h3 := (List.mem_filter.1 (List.mem_of_getElem? h1')).2
  rw [ht, h2] at h3
  cases hs : e.step <;> cases f <;> simp_all

/-- The kind of a child of a chart. -/
theorem Chart_kid {n a : S12.Address} {κ κ' : ℚ} {D : ℕ} {cuts : List Cut} {num : ℕ → ℕ} (H : Sample p ω) (hn : Follows p ω n a)
    (hC : Chart p ω n a κ κ' D cuts num) (ha : Present p ω a) {f : Bool} {ρ : ℕ} (hs : Encodable.encode (f, κ', ρ) ∈ kidLabels κ' cuts) :
    Kid p ω f a (num (Encodable.encode (f, κ', ρ))) := by
  obtain ⟨h1, h2⟩ := hC.kids _ hs
  filter_upwards [hn, h2, alive_trace H ha, alive_trace H h1] with j j1 j2 ⟨c, j3, _⟩ ⟨d, j4, _⟩
  obtain ⟨l, e, -, k2, rfl, k4⟩ := name_step (j1.trans j3) (j2.trans j4)
  exact ⟨l, e, c, j3, trace_same j1 ▸ k2, j4, k4⟩

theorem Kid.small {f : Bool} {a : S12.Address} {i : ℕ} (h : Kid p ω f a i) {δ : ℝ} (hs : ∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j a)) :
    ∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j (child a i)) := by
  filter_upwards [kid_cell h, hs] with j j1 j2
  exact small_mono j2 j1

/-- The caller under a name contains all its states. -/
theorem state_cell {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c) {l : ℕ} {z} (hz : requestState x a l = some z) :
    P872.Exact z.disk ∧ z.disk.cell ⊆ c.disk.cell := by
  have hx := P872.exact_caller _ _ hc
  simp only [requestState, hc, Bind.bind, Option.bind_some] at hz
  split_ifs at hz with h0
  · cases Option.some.inj hz
    exact ⟨hx, subset_rfl⟩
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz
    exact (P1374.after_keep (Q := fun D => P872.Exact D ∧ D.cell ⊆ c.disk.cell) (fun z a hz ha =>
      ⟨⟨(P872.exact_event hz.1 ha).1, (P1374.event_cells hz.1 ha).1.trans hz.2⟩,
        ⟨(P872.exact_event hz.1 ha).2, (P1374.event_cells hz.1 ha).2.trans hz.2⟩⟩) ⟨hx, subset_rfl⟩ (List.mem_of_getElem? he)).2

/-- The part which some steps take off lies in the disk. -/
theorem explored_sub {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c) (l r : ℕ) : exploredCell x a l r ⊆ c.disk.cell := by
  rintro y ⟨i, e, -, -, he, hy⟩
  have ht : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  obtain ⟨z, hz⟩ : ∃ z, requestState x a i = some z := by
    have h1 := (List.getElem?_eq_some_iff.1 he).1
    rw [ht] at h1
    rcases i with - | i
    · exact ⟨_, by simp [requestState, hc]; rfl⟩
    · exact ⟨((callerTrace x.2.1 c)[i]'(by omega)).after, by simp [requestState, hc, List.getElem?_eq_getElem (show i < (callerTrace x.2.1 c).length by omega)]⟩
  obtain ⟨h1, h2, -⟩ := P1374.request_fair hz he
  obtain ⟨-, h3⟩ := state_cell hc hz
  rcases hy with hy | ⟨z', hz', hy⟩
  · exact h3 ((P1374.event_cells h2 h1).1 hy)
  · cases hz.symm.trans hz'
    exact h3 (P1374.exposed_sub h2 h1 hy)

/-- **A chart with bridges only in a small disk is fine.** -/
theorem bridge_fine {δ : ℝ} {n a : S12.Address} {κ : ℚ} {D : ℕ} {cuts : List Cut} (hn : Follows p ω n a)
    (hb : ∀ c ∈ cuts, ∃ r, c = .jump false r) (hs : ∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j a))
    (hex : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c) : FineBlock p ω δ (keyedBlock (ownKeys n) n κ D cuts) := by
  intro u hu
  filter_upwards [hn, hs, hex] with j j1 j2 ⟨c, j3⟩ i r hr
  refine small_mono j2 ?_
  unfold finitePrimaryCell
  rw [j3]
  refine image_mono ?_
  have hc := j1.trans j3
  set b := keyedBlock (ownKeys n) n κ D cuts
  have hnm := (keyed_named (ownKeys n) n κ D cuts)
  have ha : r.address = n := (hnm.2 r (List.mem_of_getElem? hr)).1
  have hf := hnm.1.2.2 r (List.mem_of_getElem? hr)
  have hcen := (hnm.2 r (List.mem_of_getElem? hr)).2
  obtain ⟨h1, h2⟩ := schedule_jump cuts .start 0 0 i r hr
  cases r with
  | fresh m => exact absurd rfl (hf m)
  | face m ε => exact absurd rfl (h2 m ε)
  | central t v => exact absurd ⟨t, v, rfl⟩ hcen
  | chunk m ε t v =>
    obtain ⟨f, ρ, k1, -, ⟨-, k2⟩ | ⟨k2, -⟩⟩ := h1 rfl
    · cases k2
    · obtain ⟨r, hr⟩ := hb _ k1
      cases hr; cases k2
  | sweep m t v =>
    obtain rfl : m = n := ha
    exact (sweep_cell j1 rfl rfl).trans (explored_sub j3 _ _)
  | terminal m t =>
    obtain rfl : m = n := ha
    intro z hz
    obtain ⟨y, k1, k2⟩ := terminal_cell j1 hz
    exact (state_cell j3 k1).2 k2
  | bridge m ε =>
    obtain rfl : m = n := ha
    intro z hz
    unfold MosaicPiece.cell at hz
    simp only [Block.piece, P564.readMosaicPiece_request] at hz
    cases hb' : (readMosaicPiece (p.finite j ω) (p.scale j) b.q (u, b.l) i (.bridge m ε)).before with
    | none => rw [hb'] at hz; simp at hz
    | some y =>
      rw [hb'] at hz
      simp only [Option.map_some, Option.getD_some] at hz
      have hy : ∃ l, mosaicState (p.finite j ω) m l = some y := by
        simp only [readMosaicPiece, MosaicRequest.address] at hb'
        split at hb'
        · cases hb'
        · exact ⟨_, hb'⟩
      obtain ⟨l, hy⟩ := hy
      rw [state_same j1] at hy
      obtain ⟨g, -, hz⟩ := mem_iUnion₂.1 hz
      exact (state_cell j3 hy).2 (P872.mem_edge g hz)

/-! ### Slices -/

/-- A ring request of a schedule, with its cuts. -/
theorem schedule_chunk {g : ℕ → ℕ → ℕ} {n : S12.Address} {κ : ℚ} {D : ℕ} : ∀ (cs : List Cut) (prev : MosaicTime) (o m i : ℕ) (r : MosaicRequest),
    (schedule g n κ D prev o m cs)[i]? = some r → isRing r = true → ∃ (ρ k : ℕ) (θ : ℕ → ℕ), .jump true ρ ∈ cs ∧ (ranks D cs)[i]? = some ρ ∧ k < D ∧
      r = .chunk n κ (renTime id θ (P873.ringCut D k)) (renTime id θ (P873.ringCut D (k + 1)))
  | [], prev, o, m, i, r, h, hr => by
    rcases i with - | i <;> simp [schedule] at h
    subst h; simp [isRing] at hr
  | .time lo hi :: cs, prev, o, m, i, r, h, hr => by
    rcases i with - | i
    · simp [schedule] at h; subst h; simp [isRing] at hr
    · obtain ⟨ρ, k, θ, h1, h2⟩ := schedule_chunk cs _ _ _ i r h hr
      exact ⟨ρ, k, θ, List.mem_cons_of_mem _ h1, h2⟩
  | .jump f ρ :: cs, prev, o, m, i, r, h, hr => by
    rcases i with - | i
    · simp [schedule] at h; subst h; simp [isRing] at hr
    · simp only [schedule, List.getElem?_cons_succ] at h
      have hl := jumpAt_length (g (m + 1)) n κ D f
      rcases Nat.lt_or_ge i (jumpAt (g (m + 1)) n κ D f).length with hi | hi
      · rw [List.getElem?_append_left hi] at h
        rcases mem_jumpAt (List.mem_of_getElem? h) with ⟨rfl, k, hk, rfl⟩ | ⟨-, rfl⟩
        · refine ⟨ρ, k, _, List.mem_cons_self, ?_, hk, rfl⟩
          have hi' : i < D := by rw [hl] at hi; simpa using hi
          simp only [ranks, List.getElem?_cons_succ]
          rw [List.getElem?_append_left (by simpa using hi'), List.getElem?_replicate]
          simp [hi']
        · simp [isRing] at hr
      · rw [List.getElem?_append_right hi] at h
        obtain ⟨ρ', k, θ, h1, h2, h3⟩ := schedule_chunk cs _ _ _ _ r h hr
        refine ⟨ρ', k, θ, List.mem_cons_of_mem _ h1, ?_, h3⟩
        simp only [ranks, List.getElem?_cons_succ]
        rw [List.getElem?_append_right (by rw [List.length_replicate, ← hl]; exact hi), List.length_replicate, ← hl]
        exact h2

theorem interface_mono {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) {lo hi lo' hi' : ℕ} (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (o : Bool) {v : ℕ}
    (hv : v ∈ (r.interface lo hi o).map Prod.fst) : v ∈ (r.interface lo' hi' o).map Prod.fst := by
  unfold RingPanel.interface at hv ⊢
  rw [List.zipIdx_map_fst] at hv ⊢
  obtain ⟨k, hk, h3⟩ := List.mem_filterMap.1 hv
  have h4 := of_decide_eq_true (List.mem_filter.1 hk).2
  exact List.mem_filterMap.2 ⟨k, List.mem_filter.2 ⟨List.mem_finRange k, decide_eq_true ⟨h1.trans h4.1, h4.2.1.trans_le h2, h4.2.2⟩⟩, h3⟩

/-- The window which lies in the slice number `k` for all interior seeds. -/
theorem window {D k : ℕ} (hk : k < D) : (0 : ℝ) ≤ (4 * k + 1) / (4 * D) ∧ ((4 * k + 1) / (4 * D) : ℝ) < (4 * k + 3) / (4 * D) ∧ ((4 * k + 3) / (4 * D) : ℝ) ≤ 1 := by
  have hD : (0 : ℝ) < 4 * D := by have : 0 < D := by omega
                                  positivity
  have h1 : (k : ℝ) + 1 ≤ D := by exact_mod_cast hk
  exact ⟨by positivity, (div_lt_div_iff_of_pos_right hD).2 (by linarith), (div_le_one hD).2 (by linarith)⟩

theorem floors {R : ℕ} {s t α β : ℝ} (h1 : s ≤ α) (h2 : β ≤ t) : ⌊(R : ℝ) * s⌋₊ ≤ ⌈α * R⌉₊ ∧ ⌊β * R⌋₊ ≤ ⌊(R : ℝ) * t⌋₊ := by
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨(Nat.floor_mono (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hR)).trans (Nat.floor_le_ceil _), Nat.floor_mono ?_⟩
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 hR

/-- **The slices of a chart have ways**, each below the child of its ring. -/
theorem slice_way (H : Sample p ω) (hP : PathSupply p ω) (hQ : CoreSupply p ω) {B : ℕ} {F : Fin B → Set ST1.Sphere} (hF : ∀ a, IsClosed (F a))
    {n a : S12.Address} {κ κ' : ℚ} {D : ℕ} {cuts : List Cut} {num : ℕ → ℕ} (hn : Follows p ω n a) (ha : Present p ω a)
    (hC : Chart p ω n a κ κ' D cuts num) {i : ℕ} {r : MosaicRequest} (hr : (keyedBlock (ownKeys n) n κ D cuts).q[i]? = some r) (hring : isRing r = true) :
    ∃ s ∈ kidLabels κ' cuts, ∃ q, Way p ω (child a (num s)) q ∧ ∀ k ≥ q.2, ∀ m, Follows p ω m (q.1 k) → ∀ u, InteriorSeeds u →
      Catches p ω F (fun j => P875.sliceLabels ((keyedBlock (ownKeys n) n κ D cuts).piece (p.finite j ω) (p.scale j) u i r) false) m := by
  obtain ⟨ρ, k, θ, h1, h2, hk, rfl⟩ := schedule_chunk cuts .start 0 0 i r hr hring
  have hs : Encodable.encode (true, κ', ρ) ∈ kidLabels κ' cuts := List.mem_toFinset.2 (List.mem_filterMap.2 ⟨_, h1, rfl⟩)
  obtain ⟨w1, w2, w3⟩ := window hk
  obtain ⟨k1, k2⟩ := hC.kids _ hs
  obtain ⟨S, hS, hSj⟩ := (hQ _ _ w1 w2 w3).2 a _ ha k1 (Chart_kid H hn hC ha hs)
  obtain ⟨q, q1, q2⟩ := way_of H hP hF k1 hS
  refine ⟨_, hs, q, q1, fun k' hk' m hm u hu => q2 k' hk' m hm _ ?_⟩
  filter_upwards [hn, k2, alive_trace H ha, alive_trace H k1, hC.same, hSj] with j j1 j2 ⟨c, j3, _⟩ ⟨d, j4, _⟩ j5 j6 v hv
  obtain ⟨l, e, e1, e2, rfl, e4⟩ := name_step (j1.trans j3) (j2.trans j4)
  obtain ⟨side, runs, e5⟩ := e4.2 rfl
  rw [j5 true] at e1
  obtain ⟨z, hz, -⟩ := P874.request_event (j1.trans j3) e2
  have h6 := j6 l z e c side runs j3 (state_same j1 l ▸ hz) (trace_same j1 ▸ e2) e5 j4 v hv
  have hj : mosaicJump (p.finite j ω) n (p.scale j) κ true ρ = some (l, e) := by simp [mosaicJump, e1, e2]
  have hrk : (keyedBlock (ownKeys n) n κ D cuts).l[i]?.getD 0 = ρ := by
    change (ranks D cuts)[i]?.getD 0 = ρ
    rw [h2]; rfl
  have hD := hC.pos.2.2
  obtain ⟨-, t1⟩ := ringCut_time hD hk.le (u := pull θ u) (fun _ => hu _) (keyedBlock (ownKeys n) n κ D cuts).l
  obtain ⟨t2, -⟩ := ringCut_time hD (Nat.succ_le_of_lt hk) (u := pull θ u) (fun _ => hu _) (keyedBlock (ownKeys n) n κ D cuts).l
  have t3 : ((4 * k + 3) / (4 * D) : ℝ) = (4 * ((k + 1 : ℕ) : ℝ) - 1) / (4 * D) := by push_cast; ring
  rw [← t3] at t2
  obtain ⟨f1, f2⟩ := floors (R := runs.length) t1 t2
  have h7 := interface_mono _ f1 f2 false h6
  simp only [P875.sliceLabels, MosaicPiece.panel, Block.piece, readMosaicPiece, MosaicRequest.address, hrk, hj, hz, e5, List.head?_cons]
  rw [mosaicTime_ren (l := (keyedBlock (ownKeys n) n κ D cuts).l), mosaicTime_ren (l := (keyedBlock (ownKeys n) n κ D cuts).l)]
  exact h7

/-- **The slices of the central ring have ways** below the red root. -/
theorem central_way (H : Sample p ω) (hP : PathSupply p ω) (hQ : CoreSupply p ω) {B : ℕ} {F : Fin B → Set ST1.Sphere} (hF : ∀ a, IsClosed (F a))
    {N i : ℕ} {r : MosaicRequest} (hr : (ringBlock N).q[i]? = some r) :
    ∃ q, Way p ω [0] q ∧ ∀ k ≥ q.2, ∀ m, Follows p ω m (q.1 k) → ∀ u, InteriorSeeds u →
      Catches p ω F (fun j => P875.sliceLabels ((ringBlock N).piece (p.finite j ω) (p.scale j) u i r) false) m := by
  obtain ⟨hi, rfl⟩ := P872.ring_get hr
  obtain ⟨w1, w2, w3⟩ := window hi
  obtain ⟨S, hS, hSj⟩ := (hQ _ _ w1 w2 w3).1
  obtain ⟨q, q1, q2⟩ := way_of H hP hF H.red hS
  refine ⟨q, q1, fun k' hk' m hm u hu => q2 k' hk' m hm _ ?_⟩
  filter_upwards [hSj] with j j6 v hv
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have t1 := (abs_le.1 (P872.cut_time hu (ringBlock N).l hN i hi.le).1).2
  have t2 := (abs_le.1 (P872.cut_time hu (ringBlock N).l hN (i + 1) hi).1).1
  have s1 : mosaicTime (u, (ringBlock N).l) (P872.ringCut N i) ≤ (4 * i + 1) / (4 * N) := by
    have : ((4 * i + 1) / (4 * N) : ℝ) = i / N + 1 / (4 * N) := by field_simp
    linarith
  have s2 : ((4 * i + 3) / (4 * N) : ℝ) ≤ mosaicTime (u, (ringBlock N).l) (P872.ringCut N (i + 1)) := by
    have : ((4 * i + 3) / (4 * N) : ℝ) = ((i + 1 : ℕ) : ℝ) / N - 1 / (4 * N) := by push_cast; field_simp; ring
    linarith
  obtain ⟨f1, f2⟩ := floors (R := palmBlue (p.finite j ω)) s1 s2
  exact interface_mono _ f1 f2 false (j6 v hv)

end CriticalFK.P1799
#print axioms CriticalFK.P1799.bridge_fine
#print axioms CriticalFK.P1799.slice_way
#print axioms CriticalFK.P1799.central_way

import CriticalFK.P2137Users
import CriticalFK.P2110Cutoff
import CriticalFK.P2078Steps
import CriticalFK.P2068Plan
import CriticalFK.P1974Chart

/-! P2104: **`P2068.Gap2`**: pieces of rings are arcs of the rim of a caller, by length, for ALL marks. The arcs are `P2137.chunk_arcs`, `P2137.central_arcs`. Here: a request whose disk has inner points has a positive cutoff
(`cutoff_pos`) and finds its caller from some size on (`shown_read`); limits of whole disks (`child_core`); the cell of a fresh caller is the closure of its region (`ring_of`); almost every exploration is `Toured`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2104
open I01 P1153 P1374 P598
open K13 (Data Visit)
open P1995 (jumpOf jumpAt pieceAt callerAt)
open P2036 (nd)
open P2067 (Toured)
open P2068 (RingOf ShowsArcs RingShown CutsRing)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

/-- An open set with a point has two points. -/
theorem two_points {U : Set ST1.Sphere} (h : (interior U).Nonempty) (h1 : ∀ z ∈ U, ∀ z' ∈ U, z = z') : False := by
  obtain ⟨z, hz⟩ := h
  have e : interior U = {z} := Subset.antisymm (fun y hy => h1 y (interior_subset hy) z (interior_subset hz)) (singleton_subset_iff.2 hz)
  have hc : IsClopen ({z} : Set ST1.Sphere) := ⟨isClosed_singleton, e ▸ isOpen_interior⟩
  rcases isClopen_iff.1 hc with h | h
  · exact singleton_ne_empty z h
  · obtain ⟨a, b, hab⟩ := exists_pair_ne ST1.Sphere
    have ha : a ∈ ({z} : Set ST1.Sphere) := h ▸ mem_univ a
    have hb : b ∈ ({z} : Set ST1.Sphere) := h ▸ mem_univ b
    exact hab (ha.trans hb.symm)

/-- **A jump request whose disks keep inner points has a positive cutoff.** (`P2110.cutoff_pos`, without knowing the limit.) -/
theorem cutoff_pos (S : P1860.Fit x ω) {A b : S12.Address} (hB : P2110.Busy (P1160.val (x.primary.limit ω) b)) (hf : P873.Follows x.primary ω A b)
    {h i : ℕ} {m : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (hA : r.address = A) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f, ε))
    (hd : (interior (jumpAt x h (ω, m) i)).Nonempty) : 0 < ε := by
  by_contra hε
  have F := P2066.facts_of S
  have hv := F.tree.node b
  refine two_points hd fun z hz z' hz' => P2110.window_point S b fun σ₀ h0 => ?_
  have hlife : (0:ℝ) < (life (nd (surfaceInput x ω) b)).toReal := by
    have := (P1160.node_good S.sam.fine.good hv).life_pos
    exact ENNReal.toReal_pos this.ne' (F.tree.top b)
  set σ := min σ₀ (life (nd (surfaceInput x ω) b)).toNNReal
  have hσ : 0 < σ := lt_min h0 (by exact_mod_cast hlife)
  obtain ⟨k, hk⟩ := P2110.stop_exists S b σ
  have hw := (P2078.limits_of S (fun j => exploredCell (x.primary.finite j ω) b 0 (k j)) b 0 σ).1
    ⟨_, fun _ => 0, k, 0, σ, hv, rfl, rfl, hσ, by exact_mod_cast min_le_right _ _, ⟨by simp, fun h => absurd (G_zero _) h⟩, hk, .of_forall fun j => rfl⟩
  have hsub : jumpAt x h (ω, m) i ⊆ P1996.span (surfaceInput x ω) b 0 σ := by
    rw [← hw]
    refine P1587.upper_mono ?_
    filter_upwards [P2110.early_step S hB (not_lt.1 hε) f (m.2[i]?.getD 0) hσ hk.1, hf] with j q1 q2
    refine image_mono fun p hp => ?_
    let T : P2069.Stage := ⟨x.primary.finite j ω, x.primary.scale j, h, m⟩
    change p ∈ (((T.piece i).bind (·.events.head?)).map (·.child.cell)).getD ∅ at hp
    cases he : mosaicJump (x.primary.finite j ω) r.address (x.primary.scale j) ε f (m.2[i]?.getD 0) with
    | none => rw [P2110.jump_none (S := T) hr hj he] at hp; exact hp.elim
    | some q =>
      obtain ⟨n, e⟩ := q
      rw [(P2110.jump_steps (S := T) hr hj he).2.2] at hp
      rw [hA] at he
      unfold mosaicJump at he
      obtain ⟨k', h1, h2⟩ := Option.bind_eq_some_iff.1 he
      obtain ⟨e', h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      cases h4
      rw [jumps_same q2] at h1
      rw [trace_same q2] at h3
      exact ⟨n, e, Nat.zero_le _, q1 n h1, h3, .inl hp⟩
  exact ⟨σ, min_le_left _ _, hsub hz, hsub hz'⟩

/-- Steps of the disk behind a jump request, infinitely often. -/
theorem jump_often {h i : ℕ} {p : MosaicMarks} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) {f : Bool} {ε : ℚ} (hj : jumpOf r = some (f, ε)) (hn : (jumpAt x h (ω, p) i).Nonempty) :
    ∃ᶠ j in atTop, (mosaicJump (x.primary.finite j ω) r.address (x.primary.scale j) ε f (p.2[i]?.getD 0)).isSome = true := by
  by_contra hc
  have h0 : ∀ᶠ j in atTop, gaugePlacement .marks x ω j '' ((((finiteMosaicPieces (x.primary.finite j ω) (x.primary.scale j) h p)[i]?).bind (·.events.head?)).map (·.child.cell)).getD ∅ = ∅ := by
    filter_upwards [not_frequently.1 hc] with j hj'
    let T : P2069.Stage := ⟨x.primary.finite j ω, x.primary.scale j, h, p⟩
    change gaugePlacement .marks x ω j '' (((T.piece i).bind (·.events.head?)).map (·.child.cell)).getD ∅ = ∅
    rw [P2110.jump_none (S := T) hr hj (Option.not_isSome_iff_eq_none.1 hj')]
    simp
  unfold P1995.jumpAt at hn
  rw [P1587.upper_congr (B := fun _ => ∅) h0, P1587.upper_empty] at hn
  exact hn.ne_empty rfl

/-- **What a shown chunk reads**: positive cutoff, a caller from some size on, a step infinitely often. -/
theorem shown_read (S : P1860.Fit x ω) (hB : ∀ a, P2110.Busy (P1160.val (x.primary.limit ω) a)) {h i : ℕ} {l : List ℕ} {A : S12.Address} {κ : ℚ} {t t' : MosaicTime}
    (hr : (mosaicRequests h)[i]? = some (.chunk A κ t t')) (hs : RingShown x ω h l i (.chunk A κ t t')) :
    0 < κ ∧ (∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) A = some c) ∧
      ∃ᶠ j in atTop, ((mosaicJumpIndices (x.primary.finite j ω) A (x.primary.scale j) κ true)[l[i]?.getD 0]?).isSome := by
  rcases hs with ⟨w, hw⟩ | ⟨w, -, hw⟩
  · have hread := hw.mono fun j hj => P1481.face_read (.inr ⟨t, t', rfl⟩) hj
    exact ⟨hread.exists.choose_spec.1, hread.mono fun j h => h.2.1, (hread.mono fun j ⟨_, _, _, k, _, _, _, _, h, _⟩ => by rw [h]; rfl).frequently⟩
  · have hin := hw rfl
    have often := jump_often hr (f := true) (ε := κ) rfl (hin.mono interior_subset)
    simp only [MosaicRequest.address] at often
    have idx : ∃ᶠ j in atTop, ((mosaicJumpIndices (x.primary.finite j ω) A (x.primary.scale j) κ true)[l[i]?.getD 0]?).isSome ∧ ∃ c, mosaicCaller (x.primary.finite j ω) A = some c :=
      often.mono fun j hj => by
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hj
        unfold mosaicJump at hq
        obtain ⟨k, h1, h2⟩ := Option.bind_eq_some_iff.1 hq
        obtain ⟨e, h3, -⟩ := Option.bind_eq_some_iff.1 h2
        refine ⟨by rw [h1]; rfl, ?_⟩
        cases hc : mosaicCaller (x.primary.finite j ω) A with
        | none => simp [mosaicTrace, hc] at h3
        | some c => exact ⟨c, rfl⟩
    obtain ⟨b, hf, -⟩ := P2110.names_often S A (idx.mono fun j h => h.2)
    exact ⟨cutoff_pos S (hB b) hf hr rfl (f := true) rfl hin, (P2110.follows_some S hf).mono fun j h => Option.isSome_iff_exists.1 h, idx.mono fun j h => h.1⟩

/-- **The disk behind a jump** converges to the cell of the tree child d, if it is the finite caller at d from some size on. -/
theorem child_core (S : P1860.Fit x ω) {h i : ℕ} {p : MosaicMarks} {A d : S12.Address} {κ : ℚ} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.chunk A κ t t'))
    (hk : ∀ᶠ j in atTop, ∃ I e c, (mosaicJumpIndices (x.primary.finite j ω) A (x.primary.scale j) κ true)[p.2[i]?.getD 0]? = some I ∧ (mosaicTrace (x.primary.finite j ω) A)[I]? = some e ∧
      mosaicCaller (x.primary.finite j ω) A = some c ∧ finiteCaller (x.primary.finite j ω) d = some (detachedCaller (x.primary.finite j ω).2.1 c e)) :
    jumpAt x h (ω, p) i = core .marks (surfaceInput x ω) d := by
  rw [← P2078.core_limit S d]
  refine P1587.upper_congr ?_
  filter_upwards [hk] with j ⟨I, e, c, h1, h2, _, h4⟩
  let T : P2069.Stage := ⟨x.primary.finite j ω, x.primary.scale j, h, p⟩
  have he : mosaicJump (x.primary.finite j ω) A (x.primary.scale j) κ true (p.2[i]?.getD 0) = some (I, e) := by simp [mosaicJump, h1, h2]
  change gaugePlacement .marks x ω j '' (((T.piece i).bind (·.events.head?)).map (·.child.cell)).getD ∅ = _
  rw [(P2110.jump_steps (S := T) hr (f := true) (ε := κ) rfl he).2.2, h4]
  simp only [Option.map_some, Option.getD_some, P505.detachedCaller_disk]

/-- A caller with its own list has the whole disk. -/
theorem part_ball (T : Toured (surfaceInput x ω) D V) {b : S12.Address} (hb : P2137.Own (x.primary.limit ω).tree b) : (V b).part = Metric.ball 0 1 := by
  have T' := P2137.tour_of T
  rcases P1311.address_cases b with rfl | rfl | ⟨a, k, rfl⟩
  · exact T'.tour.blue.part
  · exact T'.tour.red.part
  have hs : P1823.SignAt (x.primary.limit ω).tree (P873.child a k) := by
    rcases hb with h | h | h
    · exact absurd ((List.append_nil _).trans h) (P1848.child_ne a [] k).1
    · exact absurd ((List.append_nil _).trans h) (P1848.child_ne a [] k).2
    · exact h
  obtain ⟨p, h1, h2⟩ := T'.node (P873.child a k)
  have hp : (V (P873.child a k)).positive = true := by
    unfold P1823.SignAt at hs
    rw [h1] at hs
    exact (Prod.mk.inj h2.sign).1.symm.trans hs
  obtain ⟨j, -, c, -, h⟩ := T'.cut a k
  dsimp only at h
  split_ifs at h with h3 h4
  · obtain ⟨n, -, he⟩ := h; exact he.part
  · rw [h] at hp; cases hp
  · obtain ⟨n, -, he⟩ := h; exact he.part

/-- **The disk of a caller with its own list is a caller of the exploration.** -/
theorem ring_of (T : Toured (surfaceInput x ω) D V) {b : S12.Address} (hb : b = [] ∨ P1823.SignAt (x.primary.limit ω).tree b) :
    RingOf (surfaceInput x ω) D b (V b).caller (V b).touch := by
  have hO : P2137.Own (x.primary.limit ω).tree b := hb.imp_right .inr
  have T' := P2137.tour_of T
  have hm := T'.met b
  have hc : core .marks (surfaceInput x ω) b = closure (S11.callerRegion (K13.alone D.1) 0 (V b).caller) := by
    have h := (T.nodes b).2.1
    rw [part_ball T hO] at h
    exact h
  refine ⟨hm, (P2137.newborn T' hO).circle, hb, hc, ?_⟩
  have ho : IsOpen ((K13.quantum D.1 (V b).caller).embed '' Metric.ball 0 1) :=
    P1974.fits_open (P231.fits_slot (T.shown.charts _ hm)) Metric.isOpen_ball Subset.rfl
  rw [hc]
  refine Nonempty.mono (interior_maximal subset_closure ho) ?_
  exact (Metric.nonempty_ball.2 one_pos).image _

theorem time_nonneg {u : MosaicMarks} {t : MosaicTime} (h : t.Interior u) : 0 ≤ mosaicTime u t := by
  cases t with
  | mark lo hi k => exact h.1.trans h.2.2.1.le
  | stop => exact zero_le_one
  | _ => exact le_rfl

/-- **One good sample.** -/
theorem shows (S : P1860.Fit x ω) (S' : P1867.Seen x.primary ω) (hB : ∀ a, P2110.Busy (P1160.val (x.primary.limit ω) a)) (T : Toured (surfaceInput x ω) D V) {h : ℕ} {l : List ℕ} {i : ℕ}
    {r : MosaicRequest} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some r) (hc : CutsRing r t t') (hs : RingShown x ω h l i r) : ∃ b n a, ShowsArcs x ω D h l i r t t' b n a := by
  rcases hc with ⟨A, κ, rfl⟩ | rfl
  · obtain ⟨h1, h2, h3⟩ := shown_read S hB hr hs
    obtain ⟨b, n, -, hO, harc, hch⟩ := P2137.chunk_arcs S S' (l := l) hr (.inr ⟨t, t', rfl⟩) h1 h2 h3
    have hne : P598.kid b n ≠ [] ∧ P598.kid b n ≠ [0] := by rw [show P598.kid b n = P873.child b n from P1860.kid_child b n]; exact P1696.child_ne b n
    have hsg : P1823.SignAt (x.primary.limit ω).tree (P598.kid b n) := by
      rcases hO with h | h | h
      · exact absurd h hne.1
      · exact absurd h hne.2
      · exact h
    refine ⟨P598.kid b n, _, _, ring_of T (.inr hsg), by simp [hne.1, MosaicRequest.isJump], fun _ w => child_core S hr hch, fun h => (by cases h), fun w ht _ hlt => ?_, fun w ht _ hlt => ?_⟩
    · exact (harc D V T w (time_nonneg ht)).trans (ite_eq_left hlt)
    · exact (harc D V T w (time_nonneg ht)).trans (ite_eq_right hlt)
  · refine ⟨[], _, _, ring_of T (.inl rfl), by simp [MosaicRequest.isJump], fun h => (by cases h), fun _ => ?_, fun w ht _ hlt => ?_, fun w ht _ hlt => ?_⟩
    · rw [P2078.caller_limit S (P873.follows_root _ _).1, P2078.rest_zero S]
    · exact (P2137.central_arcs S S' T hr (w, l) (time_nonneg ht)).trans (ite_eq_left hlt)
    · exact (P2137.central_arcs S S' T hr (w, l) (time_nonneg ht)).trans (ite_eq_right hlt)

/-- **Almost every exploration is toured**, sample by sample. -/
theorem toured_ae (H : P1860.CutInputs) {κ : SurfaceKind} (hx : IsSurface κ x) {q : Kernel SurfaceInput Data} (hq : K13.IsExploration q (inputLaw x)) :
    ∀ᵐ ω ∂x.primary.law, ∀ᵐ D ∂q (surfaceInput x ω), ∃ V, Toured (surfaceInput x ω) D V := by
  have := hq.markov
  have hs := P589.SurfaceInputMeasurable_of κ Ω x hx
  have := K13.surface_finite hx
  have h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), K13.Realizes r.1 r.2 ∧ ∀ n, K13.Met r.2.1 n → P1860.NiceFan r.2.1 n := hq.shown.and (P1860.nice_ae H hq)
  have h' := Measure.ae_ae_of_ae_compProd h
  have h2 := ae_of_ae_map hs.2 h'
  filter_upwards [h2] with ω h3
  filter_upwards [h3] with D ⟨a1, a2⟩ using P2067.toured a1 a2

theorem gap2_of (H : P1860.CutInputs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2068.Gap2 := by
  intro κ Ω _ x hx q hq
  filter_upwards [P1860.fit_ae h1 h3 hx, P2110.busy_ae h1 h3 (P1621.kind_of_surface hx), toured_ae H hx hq] with ω ⟨S, S'⟩ hB hT
  filter_upwards [hT] with D ⟨V, T⟩ h l i r t t' hr hc hs
  exact shows S S' hB T hr hc hs

/-- **`P2068.Gap2`.** All hypotheses are named statements of Sections 4 to 7 (as in `P1860.Gap3_of`). -/
theorem Gap2_of (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (mixed : CriticalFK.S44.P5_3_mixed)
    (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2068.Gap2 :=
  gap2_of ⟨h53, h53', h57, mixed, dense, clock⟩ h1 h3

end CriticalFK.P2104
#print axioms CriticalFK.P2104.Gap2_of
#check (CriticalFK.P2104.Gap2_of : CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed →
  CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2068.Gap2)

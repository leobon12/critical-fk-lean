import CriticalFK.P2201Port
import CriticalFK.P2223Face
import CriticalFK.P2223Central
import CriticalFK.P2137Users

/-! P2201, part 3: the two created interfaces of a ring, a slice of a ring and a slice of the central ring on one surface (`RingAt`): `face_at`, `central_at`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2201
open S08 S03 I01 P1153 P1374 P965 P1514 P2223
open P865 (isRing)
open P1481 (FaceLike)
open P1867 (panelAt RingRun Seen)

/-! ### One size -/
section size
variable {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks}

theorem whole_filter (l : List ℕ) (p : ℕ × ℕ → Bool) (hp : ∀ a ∈ l.zipIdx, 1 ≤ a.2 → p a = true) : Whole (l.zipIdx.filter p) := by
  have h1 : l.zipIdx.length ≤ (l.zipIdx.filter p).length + 1 := by
    cases l with
    | nil => simp
    | cons v l =>
      rw [List.zipIdx_cons, List.filter_cons]
      have h2 : (l.zipIdx (0 + 1)).filter p = l.zipIdx (0 + 1) := List.filter_eq_self.2 fun a ha => by
        refine hp a (by rw [List.zipIdx_cons]; exact List.mem_cons_of_mem _ ha) ?_
        have := (List.mem_zipIdx (x := a.1) (i := a.2) ha).1
        omega
      rw [h2]
      split_ifs <;> simp
  have h3 := List.length_filter_le p l.zipIdx
  rw [List.length_zipIdx] at h1 h3
  refine ⟨fun a ha => ?_, fun n n1 n2 => ?_⟩
  · have := (List.mem_zipIdx (x := a.1) (i := a.2) (List.mem_filter.1 ha).1).2.1
    omega
  · have hn : n < l.length := by omega
    have hm : (l[n], n) ∈ l.zipIdx := List.mem_iff_getElem?.2 ⟨n, by simp [List.getElem?_zipIdx, List.getElem?_eq_getElem hn]⟩
    exact ⟨_, List.mem_filter.2 ⟨hm, hp _ hm n1⟩, rfl⟩

theorem whole_interface {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (lo hi : ℕ) (o : Bool) : Whole (r.interface lo hi o) := by
  have := whole_filter ((r.interface lo hi o).map Prod.fst) (fun _ => true) fun _ _ _ => rfl
  rwa [List.filter_eq_self.2 fun _ _ => rfl, ← P1648.interface_zip] at this

/-- Outer slots of an exposed ring, except number 0 of the ring, stay on the rim. -/
theorem face_whole {z : PeelState (ST1.representative x.2.1.1.1)} {e s runs} (hpe : IsPeelEvent x.2.1 z e) (hs : e.step = .face s runs) {lo hi : ℕ} (h2 : hi ≤ runs.length) :
    Whole (((facePanel x.2.1 z e).interface lo hi true).filter (fun a => a.1 ∈ e.after.disk.boundary)) := by
  have hF := P1343.event_face hpe hs
  obtain ⟨ρ, -, H⟩ := P1646.face_ring hpe.1.1 hs hF (P874.valid_pos hpe.1)
  have key := whole_filter (((facePanel x.2.1 z e).interface lo hi true).map Prod.fst) (fun a => decide (a.1 ∈ e.after.disk.boundary)) (by
    rw [← P1648.interface_zip]
    intro a ha h1
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 ha
    have hl : m < hi - lo := by
      by_contra hn
      rcases le_total lo hi with hle | hle
      · rw [List.getElem?_eq_none (by rw [outer_length H hle h2]; omega)] at hm; cases hm
      · have e0 : (facePanel x.2.1 z e).interface lo hi true = [] := by
          unfold RingPanel.interface
          rw [List.filter_eq_nil_iff.2 fun i _ => by simp; omega]; rfl
        rw [e0] at hm; cases hm
    rw [(outer_at H h2 hl).1] at hm
    cases Option.some.inj hm
    have hq : (if (!decide (s = .left)) = true then runs.length - hi else lo) + m < runs.length ∧ (if (!decide (s = .left)) = true then runs.length - hi else lo) + m ≠ 0 := by
      dsimp only at h1; split_ifs <;> omega
    generalize (if (!decide (s = .left)) = true then runs.length - hi else lo) + m = q at hq ⊢
    dsimp only
    rw [ite_eq_right hq.2]
    have hl : q - 1 < e.after.disk.boundary.length := by
      rw [P656.boundary_length]
      have := hF.2.2.1
      have := P874.valid_pos hpe.1
      omega
    rw [List.getElem?_eq_getElem hl]
    simp)
  rwa [← P1648.interface_zip] at key

end size

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {h i : ℕ} {r : MosaicRequest}

/-- The piece number i at the size number j. -/
abbrev pieceOf (x : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) (h i : ℕ) (r : MosaicRequest) (j : ℕ) : MosaicPiece (x.primary.finite j ω) := readMosaicPiece (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u i r

/-- What is known of a ring piece: its length l, its direction d (forwards for a ring found on the left), its two interfaces. -/
structure RingAt (x : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) (h i : ℕ) (r : MosaicRequest) (l : ℝ) (d : Bool) : Prop where
  pos : 0 < l
  size : Tendsto (fun j => ((pieceOf x ω u h i r j).outerCount : ℝ) / x.primary.scale j) atTop (𝓝 l)
  side : ∀ᶠ j in atTop, decide (Wiring.FoundRight (pieceOf x ω u h i r j)) = !d
  ports : ∀ o < 2, Port x ω (fun j => chartInterface (x.primary.finite j ω) (x.primary.scale j) h u (i, true, o)) l d fun q => spatialUpperLimit fun j => gaugePlacement .marks x ω j '' (pieceOf x ω u h i r j).part q.1 q.2

theorem upper_eq {A B : ℕ → Set ST1.Sphere} (h : ∀ᶠ j in atTop, A j = B j) : spatialUpperLimit A = spatialUpperLimit B :=
  (upper_sub fun ε hε => h.mono fun j hj y hy => ⟨y, hj ▸ hy, by rwa [dist_self]⟩).antisymm (upper_sub fun ε hε => h.mono fun j hj y hy => ⟨y, hj ▸ hy, by rwa [dist_self]⟩)

/-- From the ring to `RingAt`. -/
theorem ring_at {b : S12.Address} {left d : Bool} {ρ c c' : ℝ} {R : ∀ j, RingPanel (ST1.representative (x.primary.finite j ω).2.1.1.1)} {lo hi : ℕ → ℕ} (H : RingRun x.primary ω b left ρ R)
    (l1 : Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 c)) (l2 : Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 c')) (hc : c < c')
    (hs : ∀ᶠ j in atTop, decide (Wiring.FoundRight (pieceOf x ω u h i r j)) = !d) (hn : ∀ᶠ j in atTop, (pieceOf x ω u h i r j).outerCount = hi j - lo j)
    (cells : ∀ᶠ j in atTop, ∀ s t : ℚ, (pieceOf x ω u h i r j).part s t = (R j).slice (lo j + ⌊(s : ℝ) * (hi j - lo j : ℕ)⌋₊) (lo j + ⌊(t : ℝ) * (hi j - lo j : ℕ)⌋₊))
    (K : ∀ o < 2, Seated x ω R (fun j => chartInterface (x.primary.finite j ω) (x.primary.scale j) h u (i, true, o)) lo hi d)
    (hw : ∀ o < 2, ∀ᶠ j in atTop, Whole (chartInterface (x.primary.finite j ω) (x.primary.scale j) h u (i, true, o))) : RingAt x ω u h i r (ρ * (c' - c)) d := by
  have hl : 0 < ρ * (c' - c) := mul_pos H.pos (sub_pos.2 hc)
  have k1 := over_scale H l1
  have k2 := over_scale H l2
  have k3 : Tendsto (fun j => ((hi j - lo j : ℕ) : ℝ) / x.primary.scale j) atTop (𝓝 (ρ * (c' - c))) := by
    have := P1311.natsub_limit H.scale k2 k1
    rwa [show c' * ρ - c * ρ = ρ * (c' - c) by ring, max_eq_left hl.le] at this
  have cut : ∀ s : ℚ, 0 < s → Tendsto (fun j => ((lo j + ⌊(s : ℝ) * (hi j - lo j : ℕ)⌋₊ : ℕ) : ℝ) / x.primary.scale j) atTop (𝓝 (c * ρ + s * (ρ * (c' - c)))) := fun s hs => by
    have hs : (0 : ℝ) < s := by exact_mod_cast hs
    have h1 := P1311.floor_limit H.scale (y := fun j => (s : ℝ) * (hi j - lo j : ℕ)) (l := s * (ρ * (c' - c))) ((k3.const_mul (s : ℝ)).congr fun j => by ring)
    rw [max_eq_left (by positivity)] at h1
    exact (k1.add h1).congr fun j => by push_cast; ring
  refine ⟨hl, k3.congr' (hn.mono fun j hj => by simp only [hj]), hs, fun o ho => port_of H (K o ho) k1 (by rwa [show c * ρ + ρ * (c' - c) = c' * ρ by ring]) hl (hw o ho) ((K o ho).reach H l1 l2 hc) fun q q1 q2 q3 =>
    ⟨_, _, cut q.1 q1, cut q.2 (q1.trans q2), upper_eq ?_⟩⟩
  exact cells.mono fun j hj => by rw [hj]

/-- **A ring or a slice of a ring.** -/
theorem face_at (S : P1860.Fit x ω) (S' : Seen x.primary ω) (hl : P1311.Legal x.primary ω u h) {A : S12.Address} {κ : ℚ} (hr : (mosaicRequests h)[i]? = some r) (hF : FaceLike r A κ) : ∃ l d, RingAt x ω u h i r l d := by
  have hv := hl.at hr
  have hring : isRing r = true := by rcases hF with rfl | ⟨t, u, rfl⟩ <;> rfl
  have hread := hv.mono fun j hj => P1481.face_read hF hj
  obtain ⟨hκ, -, -, -⟩ := hread.exists.choose_spec
  obtain ⟨b, n, v, I, τ, hf, hav, hI, h0, hk⟩ := P2137.finite_pick S (A := A) hκ (rank := u.2[i]?.getD 0) (hread.mono fun j h => h.2.1) (hread.mono fun j ⟨_, _, _, l, _, _, _, _, h, _⟩ => by rw [h]; rfl).frequently
  have run := (P2137.step_run (h := h) (i := i) (u := u) S S' hF hf hav hI h0 hk).1
  have hout := P1867.outer_ends hl hr hF
  have hcut := (cuts_nonneg (.inl hring) hv.exists.choose_spec)
  obtain ⟨v', hv', hbit⟩ := S'.bits (P598.kid b n)
  have ring_ : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ j in atTop, ∃ (z : _) (e : _) (s : F14.Side) (runs : List ℕ), panelAt x.primary ω u h i r j = facePanel (x.primary.finite j ω).2.1 z e ∧ IsPeelEvent (x.primary.finite j ω).2.1 z e ∧ P872.Exact z.disk ∧
      e.step = .face s runs ∧ (∀ o ≤ runs.length, |((runs.take o).sum : ℝ) - o| ≤ ε₀ * x.primary.scale j) ∧ (0 < e.child.filling.1 → decide (s = .left) = !v'.2.2.1) ∧ ⌊(runs.length : ℝ) * (cuts u r).2⌋₊ ≤ runs.length ∧
      (pieceOf x ω u h i r j).events = [e] ∧
      chartInterface (x.primary.finite j ω) (x.primary.scale j) h u (i, true, 0) = ((facePanel (x.primary.finite j ω).2.1 z e).interface ⌊(runs.length : ℝ) * (cuts u r).1⌋₊ ⌊(runs.length : ℝ) * (cuts u r).2⌋₊ true).filter (fun a => a.1 ∈ e.after.disk.boundary) ∧
      chartInterface (x.primary.finite j ω) (x.primary.scale j) h u (i, true, 1) = (facePanel (x.primary.finite j ω).2.1 z e).interface ⌊(runs.length : ℝ) * (cuts u r).1⌋₊ ⌊(runs.length : ℝ) * (cuts u r).2⌋₊ false := by
    intro ε₀ hε₀
    filter_upwards [hv, hf, hk, hbit, (S'.slice ε₀ hε₀).2 b] with j j1 j2 ⟨j3, e', c, g1, g2, g3⟩ ⟨c', c1, _, c3⟩ j5
    obtain ⟨z, e, s, runs, f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := face_port hr hring j1
    have hfI : f = I j := by
      have g : designatedStep (x.primary.finite j ω) (x.primary.scale j) (mosaicRequests h) u A i = some (I j) := by
        rw [← P1374.jumps_same j2] at j3
        unfold designatedStep
        rw [hr]
        rcases hF with rfl | ⟨t, u, rfl⟩ <;> simpa using j3
      rw [show r.address = A by rcases hF with rfl | ⟨t, u, rfl⟩ <;> rfl] at f1
      exact Option.some.inj (f1.symm.trans g)
    have hev : (pieceOf x ω u h i r j).events = [e] := by
      have hj := (P865.ring_jump hring).1
      obtain ⟨z1, e1, -, h2, -, h4⟩ := P865.jump_before hr hj j1
      have h5 := (jump_first hj hr j1).1
      rw [Option.some.inj (f1.symm.trans h5)] at f3
      cases h2.symm.trans f3
      exact h4
    subst hfI
    rw [show r.address = A by rcases hF with rfl | ⟨t, u, rfl⟩ <;> rfl] at f2 f3
    obtain ⟨d, hd⟩ := P1118.caller_of_trace f3
    obtain ⟨z', z1, z2, z3, -⟩ := P872.step_data hd f3
    cases f2.symm.trans z1
    have f3' : (requestTrace (x.primary.finite j ω) b)[I j]? = some e := by rw [← P1374.trace_same j2]; exact f3
    rw [show e' = e from Option.some.inj (g1.symm.trans f3')] at g3
    refine ⟨z, e, s, runs, f5, z2, z3, f4, fun o ho => ?_, fun h0 => ?_, f6, hev, f7, f8⟩
    · have := j5 e (List.mem_of_getElem? f3') s runs f4 0 o (Nat.zero_le _) ho
      simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at this
      exact this.le
    · have hdet : detachedCaller (x.primary.finite j ω).2.1 c e = freshCaller (x.primary.finite j ω).2.1 e.child true := by simp [detachedCaller, f4]
      rw [show P598.kid b n = P873.child b n from P1860.kid_child b n, g3, hdet] at c1
      cases c1
      change (true && physicalDirection (x.primary.finite j ω).2.1 e.child.outerFlag) = _ at c3
      rw [P1480.face_side z3 z2 f4 h0, ← c3]
      generalize physicalDirection (x.primary.finite j ω).2.1 e.child.outerFlag = β
      cases β <;> rfl
  have l1 := P2137.floor_end run.outer_top hcut.1
  have l2 := P2137.floor_end run.outer_top (hcut.1.trans hcut.2.le)
  -- the disk behind the ring is not empty
  have live : ∀ᶠ j in atTop, ∀ z e s runs, panelAt x.primary ω u h i r j = facePanel (x.primary.finite j ω).2.1 z e → IsPeelEvent (x.primary.finite j ω).2.1 z e → e.step = .face s runs →
      (∀ o ≤ runs.length, |((runs.take o).sum : ℝ) - o| ≤ |G (path v) τ| / 4 * x.primary.scale j) → 0 < e.child.filling.1 := by
    have hρ := run.pos
    filter_upwards [run.outer.eventually_const_lt (half_lt_self hρ), run.scale.eventually_gt_atTop 0] with j j1 j2 z e s runs r1 r2 r4 r5
    have ho : (panelAt x.primary ω u h i r j).outer = runs.length := by rw [r1]; exact P1481.panel_outer r2 r4
    rw [ho, lt_div_iff₀ j2] at j1
    rw [← (P1343.event_face r2 r4).2.1]
    have q1 := abs_le.1 (r5 _ le_rfl)
    rw [List.take_length] at q1
    have : (0 : ℝ) < runs.sum := by nlinarith [q1.1, mul_pos hρ j2]
    exact_mod_cast this
  refine ⟨_, !v'.2.2.1, ring_at run l1 l2 hcut.2 ?_ ?_ ?_ (fun o ho => seated_of run l1 l2 hcut.2 (fun η hη => ?_) ?_) fun o ho => ?_⟩
  · filter_upwards [ring_ (|G (path v) τ| / 4) (by have := run.pos; positivity), live] with j ⟨z, e, s, runs, r1, r2, r3, r4, r5, r6, r7, r8, _⟩ j2
    rw [← r6 (j2 z e s runs r1 r2 r4 r5)]
    have e1 : Wiring.FoundRight (pieceOf x ω u h i r j) ↔ s = .right := by
      unfold Wiring.FoundRight
      rw [P865.request_eq, r8]
      have : e.step.side = s := by rw [r4]; rfl
      rcases hF with rfl | ⟨t, u, rfl⟩ <;> simp [this]
    rw [decide_eq_decide.2 e1]
    cases s <;> rfl
  · filter_upwards [hout] with j j1
    unfold MosaicPiece.outerCount
    rw [j1.1, j1.2]
  · filter_upwards [hout] with j j1 s t
    have e : (pieceOf x ω u h i r j).request = r := P562.readMosaicPiece_request ..
    rcases hF with rfl | ⟨T, U, rfl⟩
    · simp [MosaicPiece.part, e, cuts]
    · simp only [MosaicPiece.part, e]
      rw [j1.1, j1.2]
  · filter_upwards [ring_ (η / 4) (by positivity), ring_ (|G (path v) τ| / 4) (by have := run.pos; positivity), live] with j ⟨z, e, s, runs, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ ⟨z', e', s', runs', t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ j2 g1 g2 g3
    have ho : (panelAt x.primary ω u h i r j).outer = runs.length := by rw [r1]; exact P1481.panel_outer r2 r4
    rw [ho] at g2 g3 ⊢
    have h0 : 0 < e.child.filling.1 := by
      have e1 : e' = e := by rw [r8] at t8; exact (List.singleton_injective t8).symm
      subst e1
      exact j2 z' e' s' runs' t1 t2 t4 t5
    obtain ⟨w1, w2⟩ := (face_row r2 r3 r4 r5).2 (E := η * x.primary.scale j) g2 r7 g3 (by linarith)
    rw [r1, ← r6 h0]
    interval_cases o
    · rw [r9]; exact w1
    · rw [r10]; exact w2
  · filter_upwards [ring_ 1 one_pos] with j ⟨z, e, s, runs, r1, r2, r3, r4, r5, _⟩
    have ho : (panelAt x.primary ω u h i r j).outer = runs.length := by rw [r1]; exact P1481.panel_outer r2 r4
    rw [ho, r1]
    exact (face_row r2 r3 r4 r5).1
  · filter_upwards [ring_ 1 one_pos] with j ⟨z, e, s, runs, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩
    interval_cases o
    · rw [r9]; exact face_whole r2 r4 r7
    · rw [r10]; exact whole_interface ..

/-- **A slice of the central ring.** -/
theorem central_at (S' : Seen x.primary ω) (hl : P1311.Legal x.primary ω u h) {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.central t t')) : ∃ l d, RingAt x ω u h i (.central t t') l d := by
  obtain ⟨run, hB⟩ := P2137.central_run S'
  obtain ⟨j₀, h0⟩ := (hl.at hr).exists
  obtain ⟨-, -, -, -, -, h1⟩ := P2135.central_cuts h0
  have hp : 0 ≤ mosaicTime u t := (P1514.cuts_nonneg (.inr ⟨t, t', rfl⟩) h0).1
  have hcut : ∀ᶠ j in atTop, ∃ pair, embeddedCut (markedLoop (x.primary.finite j ω)) = some pair := by
    filter_upwards [S'.typ.conv.caller []] with j ⟨c, hc, _⟩
    unfold finiteCaller at hc
    obtain ⟨pair, h1, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨pair, h1⟩
  have bal : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ j in atTop, ∀ o ≤ palmBlue (x.primary.finite j ω), |(innerBefore (centralPanel (x.primary.finite j ω)) o : ℝ) - o| ≤ ε₀ * x.primary.scale j := by
    intro ε₀ hε₀
    filter_upwards [(S'.slice ε₀ hε₀).1, hcut] with j j1 ⟨pair, hpair⟩ o ho
    have h3 := j1 0 o (Nat.zero_le _) ho
    rw [P1681.inner_central hpair ho] at h3
    push_cast at h3
    refine le_of_eq_of_le ?_ h3.le
    congr 1; ring
  have l1 := P2137.floor_end run.outer_top hp
  have l2 := P2137.floor_end run.outer_top (hp.trans h1.le)
  refine ⟨_, true, ring_at run l1 l2 h1 (.of_forall fun j => ?_) ?_ ?_ (fun o ho => seated_of run l1 l2 h1 (fun η hη => ?_) ?_) fun o ho => .of_forall fun j => ?_⟩
  · simp [Wiring.FoundRight, readMosaicPiece]
  · filter_upwards [hB] with j j1
    rw [j1]; rfl
  · filter_upwards [hB] with j j1 s t
    rw [j1]; rfl
  · filter_upwards [bal (η / 4) (by positivity), hcut, hB, hl.at hr] with j j1 ⟨pair, hpair⟩ j3 j4 g1 g2 g3
    rw [j3] at g2 g3 ⊢
    have h9 := (P1648.central_read hr j4 hpair).2.1
    obtain ⟨w1, w2⟩ := (central_row hpair j1).2 (E := η * x.primary.scale j) g2 h9 g3 (by linarith)
    interval_cases o
    · rw [P1648.port_read hr]; exact w1
    · rw [P1648.port_read hr]; exact w2
  · filter_upwards [bal 1 one_pos, hcut, hB] with j j1 ⟨pair, hpair⟩ j3
    rw [j3]
    exact (central_row hpair j1).1
  · rw [P1648.port_read hr]
    interval_cases o <;> exact whole_interface ..

end CriticalFK.P2201
#print axioms CriticalFK.P2201.face_at
#print axioms CriticalFK.P2201.central_at

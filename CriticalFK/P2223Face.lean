import CriticalFK.P2223Rows
import CriticalFK.P2177Slices

/-! P2223, part 4: the two interfaces of a slice of a picked child are `Seated` on its ring, forwards on a left ring and backwards on a right one. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2223
open S08 S03 I01 P1153 P1374 P965 P1514
open P2036 (nd)
open P1995 (TreeName Picks)
open P865 (isRing)
open P1481 (FaceLike)
open P594 (perimOf)
open P2177 (Site)
open P1867 (panelAt RingRun)

section size
variable {x : PalmSample} {P : ℝ} {h i : ℕ} {m : MosaicMarks}

/-- The interfaces of a slice are those of the panel. (The text of `P1648.face_read` with the panel in place of the rims.) -/
theorem face_port {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) :
    ∃ z e s runs f, designatedStep x P (mosaicRequests h) m r.address i = some f ∧ mosaicState x r.address f = some z ∧ (mosaicTrace x r.address)[f]? = some e ∧ e.step = .face s runs ∧
      (readMosaicPiece x P (mosaicRequests h) m i r).panel = facePanel x.2.1 z e ∧ ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ ≤ runs.length ∧
      chartInterface x P h m (i, true, 0) = ((facePanel x.2.1 z e).interface ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ true).filter (fun a => a.1 ∈ e.after.disk.boundary) ∧
      chartInterface x P h m (i, true, 1) = (facePanel x.2.1 z e).interface ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ false := by
  have hj := (P865.ring_jump hr).1
  obtain ⟨z, e, h1, h2, h3, h4⟩ := P865.jump_before hi hj hv
  obtain ⟨c, e', z', s, runs, h5, h6, -, -, -, h7, h8, h9, -⟩ := P865.ring_read hr hv
  cases h2.symm.trans h6
  obtain ⟨o1, o2⟩ := ring_outer hr hv h2 h7
  have hd := (jump_first hj hi hv).1
  rw [o2] at h9
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  have hw' : w = e.after := by
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals
      simp only [readMosaicPiece] at hw h4
      split at hw
      · simp at hw
      · next q hq =>
        simp only [hq] at h4
        simp only [Option.some.injEq] at hw
        rw [← hw]
        simp only [List.cons.injEq, and_true] at h4
        rw [h4]
  subst hw'
  have hP : (readMosaicPiece x P (mosaicRequests h) m i r).panel = facePanel x.2.1 z e := by
    unfold MosaicPiece.panel
    rw [P865.request_eq]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals simp only [h3, h4, List.head?_cons]
  have ho : (readMosaicPiece x P (mosaicRequests h) m i r).outputs =
      [((facePanel x.2.1 z e).interface ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ true).filter (fun a => a.1 ∈ e.after.disk.boundary),
        (facePanel x.2.1 z e).interface ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ false] := by
    unfold MosaicPiece.outputs
    rw [P865.request_eq, hP, o1, o2]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals simp only [hw]
  refine ⟨z, e, s, runs, _, hd, h1, h2, h7, hP, h9, ?_, ?_⟩
  · rw [P1648.port_read hi]; simp only [ite_true, ho]; rfl
  · rw [P1648.port_read hi]; simp only [ite_true, ho]; rfl

/-- One size of an exposed ring. -/
theorem face_row {z : PeelState (ST1.representative x.2.1.1.1)} {e s runs} (hpe : IsPeelEvent x.2.1 z e) (hex : P872.Exact z.disk) (hs : e.step = .face s runs) {e₀ : ℝ} (hb : ∀ o ≤ runs.length, |((runs.take o).sum : ℝ) - o| ≤ e₀) :
    (∀ o < runs.length, ((facePanel x.2.1 z e).slice o (o + 1)).Nonempty) ∧ ∀ {lo hi : ℕ} {E : ℝ}, lo + 2 ≤ hi → hi ≤ runs.length → 2 * e₀ < (hi : ℝ) - lo → 2 * e₀ + 2 ≤ E →
      Row x (facePanel x.2.1 z e) (decide (s = .left)) lo hi E (((facePanel x.2.1 z e).interface lo hi true).filter (fun a => a.1 ∈ e.after.disk.boundary)) ∧
      Row x (facePanel x.2.1 z e) (decide (s = .left)) lo hi E ((facePanel x.2.1 z e).interface lo hi false) := by
  have hF := P1343.event_face hpe hs
  obtain ⟨ρ, -, H⟩ := P1646.face_ring hpe.1.1 hs hF (P874.valid_pos hpe.1)
  have hO : Over x (facePanel x.2.1 z e) := fun i v hv =>
    ⟨edge_in (P1312.panel_label hex le_rfl (Nat.lt_succ_self _) hv), edge_some (let ⟨d, _, hd⟩ := (P1343.label_sits hpe hs hv).1.dart; ⟨d, hd⟩)⟩
  refine ⟨fun o ho => slices_some H hO ho, fun {lo hi E} h1 h2 hw hE => ?_⟩
  have e0 : 0 ≤ e₀ := (abs_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hx : ∃ j, FacePanelIdentification x.2.1 z s runs e.child e.after.disk j := by
    obtain ⟨-, -, -, g, q1, q2, q3, -⟩ := hF; exact ⟨g, q1, q2, q3⟩
  have a1 := fits_outer (E := E) H hO h1 h2 (by linarith) (p := fun a => decide (a.1 ∈ e.after.disk.boundary)) (fun m hm h0 => by
    have hq : (if (!decide (s = .left)) = true then runs.length - hi else lo) + m < runs.length ∧ (if (!decide (s = .left)) = true then runs.length - hi else lo) + m ≠ 0 := by split_ifs <;> omega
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
  have a2 := fits_inner (e := e₀) (E := E) H hO (by omega : lo ≤ hi) h2 (fun o ho => by rw [P1681.inner_face hs hx ho]; exact hb o ho) hw hE
  rw [Bool.not_not] at a1 a2
  exact ⟨a1, a2⟩

end size

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks}

/-- **A slice of a picked child.** -/
theorem chunk_seated (S : Site y ω u) {h i : ℕ} (hl : P1311.Legal y.primary ω u h) {A b : S12.Address} {ε : ℚ} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.chunk A ε t t')) (hb : TreeName (surfaceInput y ω) A b)
    {D : K13.Data} {V : S12.Address → K13.Visit} (T : P2067.Toured (surfaceInput y ω) D V) {n : ℕ} (hn : Picks (surfaceInput y ω) b true ε (u.2[i]?.getD 0) n) {v : S12.PrimaryNode} (hv : (y.primary.limit ω).tree (P598.kid b n) = .inr v) :
    ∃ R lo hi, RingRun y.primary ω (P598.kid b n) (P2067.turned (surfaceInput y ω) (P598.kid b n)) (perimOf ((y.primary.limit ω).tree (P598.kid b n))) R ∧
      Tendsto (fun j => (lo j : ℝ) / (R j).outer) atTop (𝓝 (mosaicTime u t)) ∧ Tendsto (fun j => (hi j : ℝ) / (R j).outer) atTop (𝓝 (mosaicTime u t')) ∧
      ∀ k < 2, Seated y ω R (fun j => chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (i, true, k)) lo hi (!v.2.2.1) := by
  have hF : FaceLike (.chunk A ε t t') A ε := .inr ⟨t, t', rfl⟩
  have Rd := P2137.ready S.fit T
  have hf := P2137.follows_name S.fit Rd A hb
  have hε : 0 < ε := P1311.Positive.asks (b := A) (f := true) hl.positive (List.mem_of_getElem? hr) rfl
  obtain ⟨I, τ, ⟨k, hB⟩, hI, hk⟩ := P2137.pick_step S.fit Rd hε (fun _ _ => Iff.rfl) hn
  have J := P2137.jump_of_born S.fit Rd hB
  have run := (P2137.step_run (h := h) (i := i) (u := u) S.fit S.seen hF hf (P2137.node_nd S.fit Rd b) hI J.1 hk).1
  rw [J.2.1, ← P1860.kid_child] at run
  obtain ⟨j₀, h0⟩ := (hl.at hr).exists
  obtain ⟨-, -, -, -, -, h1⟩ := P2135.chunk_cuts h0
  have hp : 0 ≤ mosaicTime u t := (cuts_nonneg (.inl rfl) h0).1
  -- the ring at one size
  have ring_ : ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ j in atTop, ∃ (z : _) (e : _) (s : F14.Side) (runs : List ℕ), panelAt y.primary ω u h i (.chunk A ε t t') j = facePanel (y.primary.finite j ω).2.1 z e ∧ IsPeelEvent (y.primary.finite j ω).2.1 z e ∧ P872.Exact z.disk ∧
      e.step = .face s runs ∧ (∀ o ≤ runs.length, |((runs.take o).sum : ℝ) - o| ≤ ε₀ * y.primary.scale j) ∧ (0 < e.child.filling.1 → decide (s = .left) = !v.2.2.1) ∧ ⌊(runs.length : ℝ) * mosaicTime u t'⌋₊ ≤ runs.length ∧
      chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (i, true, 0) = ((facePanel (y.primary.finite j ω).2.1 z e).interface ⌊(runs.length : ℝ) * mosaicTime u t⌋₊ ⌊(runs.length : ℝ) * mosaicTime u t'⌋₊ true).filter (fun a => a.1 ∈ e.after.disk.boundary) ∧
      chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (i, true, 1) = (facePanel (y.primary.finite j ω).2.1 z e).interface ⌊(runs.length : ℝ) * mosaicTime u t⌋₊ ⌊(runs.length : ℝ) * mosaicTime u t'⌋₊ false := by
    intro ε₀ hε₀
    obtain ⟨v', hv', hbit⟩ := S.seen.bits (P598.kid b n)
    cases Sum.inr.inj (hv.symm.trans hv')
    filter_upwards [hl.at hr, hf, hk, hbit, (S.seen.slice ε₀ hε₀).2 b] with j j1 j2 ⟨j3, e', c, g1, g2, g3⟩ ⟨c', c1, _, c3⟩ j5
    obtain ⟨z, e, s, runs, f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := face_port hr rfl j1
    have hfI : f = I j := by
      have g : designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A i = some (I j) := by
        rw [← P1374.jumps_same j2] at j3
        unfold designatedStep
        rw [hr]
        simpa using j3
      exact Option.some.inj (f1.symm.trans g)
    subst hfI
    obtain ⟨d, hd⟩ := P1118.caller_of_trace f3
    obtain ⟨z', z1, z2, z3, -⟩ := P872.step_data hd f3
    cases f2.symm.trans z1
    have f3' : (requestTrace (y.primary.finite j ω) b)[I j]? = some e := by rw [← P1374.trace_same j2]; exact f3
    rw [show e' = e from Option.some.inj (g1.symm.trans f3')] at g3
    refine ⟨z, e, s, runs, f5, z2, z3, f4, fun o ho => ?_, fun h0 => ?_, f6, f7, f8⟩
    · have := j5 e (List.mem_of_getElem? f3') s runs f4 0 o (Nat.zero_le _) ho
      simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at this
      exact this.le
    · have hdet : detachedCaller (y.primary.finite j ω).2.1 c e = freshCaller (y.primary.finite j ω).2.1 e.child true := by simp [detachedCaller, f4]
      rw [show P598.kid b n = P873.child b n from P1860.kid_child b n, g3, hdet] at c1
      cases c1
      change (true && physicalDirection (y.primary.finite j ω).2.1 e.child.outerFlag) = _ at c3
      rw [P1480.face_side z3 z2 f4 h0, ← c3]
      generalize physicalDirection (y.primary.finite j ω).2.1 e.child.outerFlag = β
      cases β <;> rfl
  have l1 := P2137.floor_end run.outer_top hp
  have l2 := P2137.floor_end run.outer_top (hp.trans h1.le)
  refine ⟨_, _, _, run, l1, l2, fun k hk => seated_of run l1 l2 h1 (fun η hη => ?_) ?_⟩
  · filter_upwards [ring_ (η / 4) (by positivity)] with j ⟨z, e, s, runs, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ g1 g2 g3
    have ho : (panelAt y.primary ω u h i (.chunk A ε t t') j).outer = runs.length := by rw [r1]; exact P1481.panel_outer r2 r4
    rw [ho] at g2 g3 ⊢
    have h0 : 0 < e.child.filling.1 := by
      rw [← (P1343.event_face r2 r4).2.1]
      have q1 := abs_le.1 (r5 _ le_rfl)
      rw [List.take_length] at q1
      have q2 : (⌊(runs.length : ℝ) * mosaicTime u t'⌋₊ : ℝ) ≤ runs.length := by exact_mod_cast r7
      have q3 : (0 : ℝ) ≤ ⌊(runs.length : ℝ) * mosaicTime u t⌋₊ := Nat.cast_nonneg _
      have : (0 : ℝ) < runs.sum := by linarith [q1.1]
      exact_mod_cast this
    obtain ⟨w1, w2⟩ := (face_row r2 r3 r4 r5).2 (E := η * y.primary.scale j) g2 r7 g3 (by linarith)
    rw [r1, ← r6 h0]
    interval_cases k
    · rw [r8]; exact w1
    · rw [r9]; exact w2
  · filter_upwards [ring_ 1 one_pos] with j ⟨z, e, s, runs, r1, r2, r3, r4, r5, _⟩
    have ho : (panelAt y.primary ω u h i (.chunk A ε t t') j).outer = runs.length := by rw [r1]; exact P1481.panel_outer r2 r4
    rw [ho, r1]
    exact (face_row r2 r3 r4 r5).1

end CriticalFK.P2223
#print axioms CriticalFK.P2223.chunk_seated

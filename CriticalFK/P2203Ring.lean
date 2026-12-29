import CriticalFK.P2253
import CriticalFK.P2249Final

/-! P2203, part 2: the ring of a request `.face` or `.chunk`. `P2249.chunk_ring`, `P2249.chunk_runs` and `P2253.chunk_sits` once more, for both kinds of requests (`FaceLike`): a general chart may ask for a whole ring, which is not a `P1548.Part`. Texts of P2249 and P2253, with `cuts` in place of the two times. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2203
open S08 I01 P1153 P1374 P1514 P1548 P2153 P2179 P2249 P2253
open P965 (innerBefore)
open P865 (isRing)
open P2036 (nd)
open P598 (kid)
open P1995 (TreeName Picks)
open P1481 (FaceLike)
open P2177 (Site)
open P1867 (panelAt RingRun)
open P2223 (near_of over_scale face_port face_row)
open P2178 (Shown SlotAt RimAt sideName)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {b : Block Ω}

/-- What one size knows of the ring of a slice of the child n of b, exposed by the step I. -/
structure Step (y : RawSurfaceData Ω) (ω : Ω) (u : MosaicMarks) (h i : ℕ) (b : S12.Address) (n : ℕ) (r₀ : MosaicRequest) (δ : Bool) (E : ℝ) (j I : ℕ) (r : RingPanel (ST1.representative (y.primary.finite j ω).2.1.1.1))
    (z : PeelState (ST1.representative (y.primary.finite j ω).2.1.1.1)) (e : PeelEvent (ST1.representative (y.primary.finite j ω).2.1.1.1)) (s : F14.Side) (runs : List ℕ) (c : FanCaller (ST1.representative (y.primary.finite j ω).2.1.1.1)) : Prop where
  panel : r = facePanel (y.primary.finite j ω).2.1 z e
  event : IsPeelEvent (y.primary.finite j ω).2.1 z e
  exact : P872.Exact z.disk
  step : e.step = .face s runs
  even : ∀ o ≤ runs.length, |((runs.take o).sum : ℝ) - o| ≤ E
  side : 0 < e.child.filling.1 → decide (s = .left) = δ
  outer : chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (i, true, 0) = ((facePanel (y.primary.finite j ω).2.1 z e).interface ⌊(runs.length : ℝ) * (P1514.cuts u r₀).1⌋₊ ⌊(runs.length : ℝ) * (P1514.cuts u r₀).2⌋₊ true).filter (fun a => a.1 ∈ e.after.disk.boundary)
  inner : chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (i, true, 1) = (facePanel (y.primary.finite j ω).2.1 z e).interface ⌊(runs.length : ℝ) * (P1514.cuts u r₀).1⌋₊ ⌊(runs.length : ℝ) * (P1514.cuts u r₀).2⌋₊ false
  caller : finiteCaller (y.primary.finite j ω) b = some c
  trace : (requestTrace (y.primary.finite j ω) b)[I]? = some e
  state : requestState (y.primary.finite j ω) b (I + 1) = some e.after
  child : finiteCaller (y.primary.finite j ω) (P598.kid b n) = some (detachedCaller (y.primary.finite j ω).2.1 c e)

/-- **The ring of a picked child.** -/
theorem chunk_ring (S : Site y ω u) {h i : ℕ} (hl : P1311.Legal y.primary ω u h) {A b : S12.Address} {ε : ℚ} {r₀ : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r₀) (hF : FaceLike r₀ A ε) (hb : TreeName (surfaceInput y ω) A b)
    {n : ℕ} (hn : Picks (surfaceInput y ω) b true ε (u.2[i]?.getD 0) n) :
    RingRun y.primary ω (P598.kid b n) (P2067.turned (surfaceInput y ω) (P598.kid b n)) (P598.perimOf (nd (surfaceInput y ω) (P598.kid b n))) (panelAt y.primary ω u h i r₀) ∧
      ∃ I : ℕ → ℕ, ∀ ε₀ : ℝ, 0 < ε₀ → ∀ᶠ j in atTop, ∃ z e s runs c, Step y ω u h i b n r₀ (!(nd (surfaceInput y ω) (P598.kid b n)).2.2.1) (ε₀ * y.primary.scale j) j (I j) (panelAt y.primary ω u h i r₀ j) z e s runs c := by
  have hring : isRing r₀ = true := by rcases hF with rfl | ⟨t, t', rfl⟩ <;> rfl
  obtain rfl : r₀.address = A := by rcases hF with rfl | ⟨t, t', rfl⟩ <;> rfl
  have F := P2066.facts_of S.fit
  have hf : P873.Follows y.primary ω r₀.address b := P2135.follows_of S.fit hl hr hb
  have hε : 0 < ε := P1311.Positive.asks (b := r₀.address) (f := true) hl.positive (List.mem_of_getElem? hr) (by rcases hF with e | ⟨t, t', e⟩ <;> rw [e] <;> rfl)
  have ek : P598.kid b n = P873.child b n := P1860.kid_child b n
  have des : ∀ᶠ j in atTop, ∃ f, designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u r₀.address i = some f ∧ (jumpIndices (y.primary.finite j ω) b (y.primary.scale j) ε true)[u.2[i]?.getD 0]? = some f := by
    filter_upwards [hl.at hr, hf] with j j1 j2
    obtain ⟨z, e, s, runs, f, f1, -⟩ := face_port hr hring j1
    refine ⟨f, f1, ?_⟩
    have f1' : designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u r₀.address i = some f := f1
    unfold designatedStep at f1'
    rw [hr] at f1'
    rw [← P1374.jumps_same j2]
    rcases hF with e | ⟨t, t', e⟩ <;> rw [e] at f1' <;> simp only [MosaicRequest.address, ite_true] at f1' ⊢ <;> exact f1'
  obtain ⟨I, τ, n', hI, hk1, hk2, hp, hn'⟩ := P2066.select S.fit b hε (cut := (ε : ℝ)) (by exact_mod_cast hε.le) (fun _ _ => Iff.rfl) (f := true) (r := u.2[i]?.getD 0) (des.mono fun j ⟨f, _, h2⟩ => by rw [h2]; rfl).frequently
  obtain rfl := P2067.picks_unique (P2135.tree_fine S.fit) (by exact_mod_cast hε) hn' hn
  have h0 : G (path (nd (surfaceInput y ω) b)) τ ≠ 0 := by
    obtain ⟨-, k, σ, hB⟩ := picks_sign hn
    obtain ⟨g1, g2⟩ := F.jump_of hB
    exact abs_pos.1 (hp ▸ (g2.symm ▸ abs_pos.2 g1 : 0 < P594.perimOf ((surfaceInput y ω).1 (P873.child b n'))))
  have hv : (y.primary.limit ω).tree b = .inr (nd (surfaceInput y ω) b) := F.tree.node b
  have run := (P2137.step_run (h := h) (i := i) (u := u) S.fit S.seen hF hf hv hI h0 (hk1.and hk2)).1
  have ep : P598.perimOf (nd (surfaceInput y ω) (P598.kid b n')) = |G (path (nd (surfaceInput y ω) b)) τ| := by rw [F.perim, ek]; exact hp
  rw [← ep] at run
  refine ⟨run, I, fun ε₀ hε₀ => ?_⟩
  obtain ⟨w, hw, hbit⟩ := S.seen.bits (P598.kid b n')
  have hw' : (y.primary.limit ω).tree (P598.kid b n') = .inr (nd (surfaceInput y ω) (P598.kid b n')) := F.tree.node _
  cases Sum.inr.inj (hw'.symm.trans hw)
  filter_upwards [hl.at hr, hf, des, hk1, hk2, hbit, (S.seen.slice ε₀ hε₀).2 b] with j j1 j2 ⟨f', d1, d2⟩ j3 ⟨e', c, g1, g2, g3⟩ ⟨c', c1, _, c3⟩ j5
  obtain ⟨z, e, s, runs, f, f1, f2, f3, f4, f5, f6, f7, f8⟩ := face_port hr hring j1
  have hfI : f = I j := Option.some.inj ((f1.symm.trans d1).trans (d2.symm.trans j3))
  subst hfI
  obtain ⟨d, hd⟩ := P1118.caller_of_trace f3
  obtain ⟨z', z1, z2, z3, -⟩ := P872.step_data hd f3
  cases f2.symm.trans z1
  have f3' : (requestTrace (y.primary.finite j ω) b)[I j]? = some e := by rw [← P1374.trace_same j2]; exact f3
  obtain rfl : e' = e := Option.some.inj (g1.symm.trans f3')
  refine ⟨z, e', s, runs, c, f5, z2, z3, f4, fun o ho => ?_, fun h0 => ?_, f7, f8, g2, f3', P1798.state_next f3', by rw [ek]; exact g3⟩
  · have := j5 e' (List.mem_of_getElem? f3') s runs f4 0 o (Nat.zero_le _) ho
    simp only [List.drop_zero, Nat.sub_zero, Nat.cast_zero, sub_zero] at this
    exact this.le
  · have hdet : detachedCaller (y.primary.finite j ω).2.1 c e' = freshCaller (y.primary.finite j ω).2.1 e'.child true := by simp [detachedCaller, f4]
    rw [ek, g3, hdet] at c1
    cases c1
    change (true && physicalDirection (y.primary.finite j ω).2.1 e'.child.outerFlag) = _ at c3
    rw [P1480.face_side z3 z2 f4 h0, ← c3]
    generalize physicalDirection (y.primary.finite j ω).2.1 e'.child.outerFlag = β
    cases β <;> rfl

/-- **A slice of a picked child.** -/
theorem chunk_runs (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) {i : ℕ} {A a : S12.Address} {ε : ℚ} {r₀ : MosaicRequest} (hr : (mosaicRequests b.h)[i]? = some r₀) (hF : FaceLike r₀ A ε) (hb : P1995.TreeName (surfaceInput y b.ω) A a)
    {n : ℕ} (hn : P1995.Picks (surfaceInput y b.ω) a true ε (b.u.2[i]?.getD 0) n) (h0 : 0 ≤ (P1514.cuts b.u r₀).1) (h1 : (P1514.cuts b.u r₀).1 < (P1514.cuts b.u r₀).2) (h2 : (P1514.cuts b.u r₀).2 ≤ 1) :
    (∃ L, ∀ k < 2, b.Reach y (i,true,k) L) ∧ Runs y b (i,true,0) (roof (surfaceInput y b.ω) a) ∧ Runs y b (i,true,1) (kid a n) := by
  obtain ⟨run, I, st⟩ := chunk_ring S hl hr hF hb hn
  have sgn := (picks_sign hn).1
  obtain ⟨ne, ne0⟩ := kid_ne a n
  set g := kid a n with hg
  set ρ := P598.perimOf (nd (surfaceInput y b.ω) g) with hρ
  set δ := !(nd (surfaceInput y b.ω) g).2.2.1 with hδ
  set R := panelAt y.primary b.ω b.u b.h i r₀ with hR
  have hP := run.scale
  have hsz : ∀ d, size (surfaceInput y b.ω) g d = ρ := fun d => by unfold P2179.size; rw [ite_eq_right ne]
  -- balance of the ring
  have B : Balanced y b.ω R := fun η hη => by
    filter_upwards [st η hη] with j ⟨z, e, s, runs, c, X⟩ o ho
    have hx : ∃ f, FacePanelIdentification (y.primary.finite j b.ω).2.1 z s runs e.child e.after.disk f := by
      obtain ⟨-, -, -, f, q1, q2, q3, -⟩ := P1172.event_face X.event X.step
      exact ⟨f, q1, q2, q3⟩
    rw [X.panel] at ho ⊢
    rw [P1481.panel_outer X.event X.step] at ho
    rw [P1681.inner_face X.step hx ho]
    exact X.even o ho
  have C := cuts_of run B h0 h1.le h2
  set α := (P1514.cuts b.u r₀).1 with hα
  set β := (P1514.cuts b.u r₀).2 with hβ
  have ρ0 : 0 < ρ := run.pos
  have αρ : 0 ≤ α * ρ := mul_nonneg h0 ρ0.le
  have βρ : β * ρ ≤ ρ := mul_le_of_le_one_left ρ0.le h2
  have hlt : α * ρ < β * ρ := mul_lt_mul_of_pos_right h1 ρ0
  -- the inner disk is not a point
  have big : ∀ᶠ j in atTop, 0 < (R j).outer ∧ 0 < innerBefore (R j) (R j).outer := by
    filter_upwards [run.outer.eventually_const_lt ρ0, C.inAll.eventually_const_lt ρ0, hP.eventually_gt_atTop 0] with j k1 k2 k3
    rw [lt_div_iff₀ k3, zero_mul] at k1 k2
    exact ⟨by exact_mod_cast k1, by exact_mod_cast k2⟩
  -- lengths of both interfaces
  have len : ∀ k < 2, b.Reach y (i,true,k) (β * ρ - α * ρ) := fun k hk => by
    refine reach_of hP C.size fun η hη => ?_
    filter_upwards [st (η / 4) (by positivity), P2223.near_of hP C.size (show 0 < (β * ρ - α * ρ) / 4 by linarith), hP.eventually_ge_atTop (4 / η), hP.eventually_ge_atTop (4 / (β * ρ - α * ρ)), hP.eventually_gt_atTop 0] with j ⟨z, e, s, runs, c, X⟩ k1 k2 k3 k4
    have k1 := (abs_le.1 k1).1
    have D : 0 < β * ρ - α * ρ := by linarith
    rw [div_le_iff₀ hη] at k2
    rw [div_le_iff₀ D] at k3
    have ho : (R j).outer = runs.length := by rw [X.panel]; exact P1481.panel_outer X.event X.step
    have top := C.top j
    rw [ho] at top k1 ⊢
    set lo := ⌊(runs.length : ℝ) * α⌋₊
    set hi := ⌊(runs.length : ℝ) * β⌋₊
    have f : ∀ q : ℕ, b.face y (i,true,q) j = chartInterface (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u (i,true,q) := fun _ => rfl
    have big2 : lo + 2 ≤ hi := by
      have : (2 : ℝ) < ((hi - lo : ℕ) : ℝ) := by nlinarith
      have : 2 < hi - lo := by exact_mod_cast this
      omega
    by_cases hs : 2 * (η / 4 * y.primary.scale j) < (hi : ℝ) - lo
    · obtain ⟨w1, w2⟩ := (P2223.face_row X.event X.exact X.step X.even).2 (E := η * y.primary.scale j) big2 top hs (by linarith)
      interval_cases k
      · rw [f, X.outer]; exact w1.size
      · rw [f, X.inner]; exact w2.size
    · -- a wide error: compare with a small one
      have hx : ∃ f, FacePanelIdentification (y.primary.finite j b.ω).2.1 z s runs e.child e.after.disk f := by
        obtain ⟨-, -, -, f, q1, q2, q3, -⟩ := P1172.event_face X.event X.step
        exact ⟨f, q1, q2, q3⟩
      obtain ⟨ρ', -, H⟩ := P1646.face_ring X.event.1.1 X.step (P1172.event_face X.event X.step) (P874.valid_pos X.event.1)
      have r0 : 0 < runs.length := by omega
      have le : lo ≤ hi := by omega
      have m0 : ((hi - lo : ℕ) : ℝ) = hi - lo := Nat.cast_sub le
      interval_cases k
      · rw [f, X.outer]
        have g1 := List.length_filter_le (fun a : ℕ × ℕ => decide (a.1 ∈ e.after.disk.boundary)) ((facePanel (y.primary.finite j b.ω).2.1 z e).interface lo hi true)
        rw [P2223.outer_length H le top] at g1
        have g1' : (((((facePanel (y.primary.finite j b.ω).2.1 z e).interface lo hi true).filter fun a => decide (a.1 ∈ e.after.disk.boundary)).length : ℕ) : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast g1
        have g2 : (0 : ℝ) ≤ ((((facePanel (y.primary.finite j b.ω).2.1 z e).interface lo hi true).filter fun a => decide (a.1 ∈ e.after.disk.boundary)).length : ℕ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
      · rw [f, X.inner, P2223.inner_length' H r0 le top, P1681.inner_face X.step hx top, P1681.inner_face X.step hx (le.trans top)]
        have b1 := abs_le.1 (X.even hi top)
        have b2 := abs_le.1 (X.even lo (le.trans top))
        have mono : (runs.take lo).sum ≤ (runs.take hi).sum := by
          rw [← P1681.inner_face X.step hx top, ← P1681.inner_face X.step hx (le.trans top)]; exact P1648.inner_mono _ le
        rw [Nat.cast_sub mono, m0, abs_le]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  refine ⟨⟨_, len⟩, ?_, ?_⟩
  · -- outer side
    have hK : Tendsto (fun j => (((if δ then ((⌊((R j).outer : ℝ) * α⌋₊ : ℕ) : ℤ) - 1 else ((⌊((R j).outer : ℝ) * β⌋₊ : ℕ) : ℤ) - 1 : ℤ)) : ℝ) / y.primary.scale j) atTop (𝓝 (if δ then α * ρ else β * ρ)) := by
      cases δ
      · exact pred_limit hP C.high
      · exact pred_limit hP C.low
    refine runs_of (g := g) (rev := !δ) hP hK C.size (len 0 (by omega)) (.inr ⟨ne, ne0, sgn, .inr ⟨a, n, rfl, rfl⟩⟩) ?_ ?_ ?_
    · unfold P2179.low; cases δ <;> simp <;> linarith
    · rw [hsz]; unfold P2179.high; cases δ <;> simp <;> linarith
    · filter_upwards [st 1 one_pos, big] with j ⟨z, e, s, runs, c, X⟩ ⟨k1, k2⟩ m m1 m2
      have ho : (R j).outer = runs.length := by rw [X.panel]; exact P1481.panel_outer X.event X.step
      have top := C.top j
      rw [ho] at top m2 ⊢
      obtain ⟨κ, rfl⟩ : ∃ κ : Fin 2, s = P1798.sg κ := by cases s; exacts [⟨0, rfl⟩, ⟨1, by simp [P1798.sg]⟩]
      have hx : ∃ f, FacePanelIdentification (y.primary.finite j b.ω).2.1 z (P1798.sg κ) runs e.child e.after.disk f := by
        obtain ⟨-, -, -, f, q1, q2, q3, -⟩ := P1172.event_face X.event X.step
        exact ⟨f, q1, q2, q3⟩
      have hd : decide (P1798.sg κ = .left) = δ := X.side (by
        rw [← (P1172.event_face X.event X.step).2.1]
        rw [ho, X.panel, P1681.inner_face X.step hx le_rfl, List.take_length] at k2
        exact k2)
      obtain ⟨ℓ, x, E, x0, x1, x2, x3⟩ := outer_num X.exact X.event X.step top m1 m2
      refine ⟨ℓ, x, ?_, ?_, ?_⟩
      · change Entry (chartInterface (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u (i,true,0)) m ℓ
        rw [X.outer]; exact E
      · unfold P2179.Ring
        rw [ite_eq_right (not_or.2 ⟨ne, roof_ne _ a n⟩)]
        exact ⟨a, n, rfl, c, e, I j, κ, runs, X.caller, X.trace, X.child, X.step, x0, x1, _, X.state, x3⟩
      · rw [x2]
        by_cases h : P1798.sg κ = .left
        · rw [ite_eq_left h]; rw [← hd]; simp [h]
        · rw [ite_eq_right h]; rw [← hd]; simp [h]
  · -- inner side
    have hK : Tendsto (fun j => (((if δ then ((innerBefore (R j) (R j).outer : ℕ) : ℤ) - innerBefore (R j) ⌊((R j).outer : ℝ) * α⌋₊ else (innerBefore (R j) ⌊((R j).outer : ℝ) * β⌋₊ : ℤ)) : ℤ) : ℝ) / y.primary.scale j) atTop (𝓝 (if δ then ρ - α * ρ else β * ρ)) := by
      cases δ
      · simp only [Bool.false_eq_true, ite_false]; exact C.inHigh
      · simp only [ite_true]; exact (C.inAll.sub C.inLow).congr fun j => by push_cast; rw [sub_div]
    refine runs_of (g := g) (rev := true) hP hK C.inSize (len 1 (by omega)) (.inr ⟨ne, ne0, sgn, .inl rfl⟩) ?_ ?_ ?_
    · unfold P2179.low; cases δ <;> simp <;> linarith
    · rw [hsz]; unfold P2179.high; cases δ <;> simp <;> linarith
    · filter_upwards [st 1 one_pos, big] with j ⟨z, e, s, runs, c, X⟩ ⟨k1, k2⟩ m m1 m2
      have ho : (R j).outer = runs.length := by rw [X.panel]; exact P1481.panel_outer X.event X.step
      have top := C.top j
      have le := C.le j
      rw [ho] at top le m2 k1 k2 ⊢
      rw [X.panel] at m2 k2 ⊢
      have hF := P1172.event_face X.event X.step
      have hx : ∃ f, FacePanelIdentification (y.primary.finite j b.ω).2.1 z s runs e.child e.after.disk f := by
        obtain ⟨-, -, -, f, q1, q2, q3, -⟩ := hF
        exact ⟨f, q1, q2, q3⟩
      have hd : decide (s = .left) = δ := X.side (by
        rw [← hF.2.1]
        rw [P1681.inner_face X.step hx le_rfl, List.take_length] at k2
        exact k2)
      obtain ⟨ρ', -, H⟩ := P1646.face_ring X.event.1.1 X.step hF (P874.valid_pos X.event.1)
      obtain ⟨ℓ, x, E, x1, x2⟩ := inner_num ((P656.boundary_length _).trans hF.2.1.symm) H k1 le top (show 0 < m by omega) (by omega)
      refine ⟨ℓ, x, ?_, ?_, ?_⟩
      · change Entry (chartInterface (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u (i,true,1)) m ℓ
        rw [X.inner]; exact E
      · unfold P2179.Ring
        rw [ite_eq_left (.inr rfl)]
        exact ⟨_, X.child, by rw [P505.detachedCaller_disk]; exact x2⟩
      · rw [x1, H.before_all k1, hd]
        cases δ <;> simp

/-- **A slice of a picked child**: outer side on a side of the mother just after the step, inner side on the rim of the child. -/
theorem chunk_sits (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) {i : ℕ} {A a : S12.Address} {ε : ℚ} {r₀ : MosaicRequest} (hr : (mosaicRequests b.h)[i]? = some r₀) (hF : FaceLike r₀ A ε) (hb : P1995.TreeName (surfaceInput y b.ω) A a)
    {n : ℕ} (hn : P1995.Picks (surfaceInput y b.ω) a true ε (b.u.2[i]?.getD 0) n) (h1 : (P1514.cuts b.u r₀).1 < (P1514.cuts b.u r₀).2) (h2 : (P1514.cuts b.u r₀).2 ≤ 1) : ∀ k < 2, ∃ d,
    ∀ L α β, b.Reach y (i,true,k) L → 0 < α → β < L → ∀ᶠ j in atTop, Sits (y.primary.finite j b.ω) d (b.face y (i,true,k) j) (α * y.primary.scale j) (β * y.primary.scale j) := by
  obtain ⟨run, I, st⟩ := chunk_ring S hl hr hF hb hn
  have hP := run.scale
  have cuts : ∀ R : ℕ, ⌊(R : ℝ) * (P1514.cuts b.u r₀).1⌋₊ ≤ ⌊(R : ℝ) * (P1514.cuts b.u r₀).2⌋₊ ∧ ⌊(R : ℝ) * (P1514.cuts b.u r₀).2⌋₊ ≤ R := fun R =>
    ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)), Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)⟩
  intro k hk
  interval_cases k
  · refine ⟨a, sits_of hP ?_⟩
    filter_upwards [st 1 one_pos] with j ⟨z, e, s, runs, c, X⟩
    obtain ⟨κ, rfl⟩ : ∃ κ : Fin 2, s = P1798.sg κ := by cases s; exacts [⟨0, rfl⟩, ⟨1, by simp [P1798.sg]⟩]
    obtain ⟨c1, c2⟩ := cuts runs.length
    set lo := ⌊(runs.length : ℝ) * (P1514.cuts b.u r₀).1⌋₊
    set hi := ⌊(runs.length : ℝ) * (P1514.cuts b.u r₀).2⌋₊
    have hf : b.face y (i,true,0) j = _ := X.outer
    obtain ⟨ρ', -, H⟩ := P1646.face_ring X.event.1.1 X.step (P1172.event_face X.event X.step) (P874.valid_pos X.event.1)
    have hlen : (b.face y (i,true,0) j).length ≤ hi - lo := by rw [hf]; exact (List.length_filter_le _ _).trans_eq (P2223.outer_length H c1 c2)
    set N := (e.after.frame.sideList (P1798.sg κ)).length with hN
    refine ⟨_, if P1798.sg κ = .left then -1 else 1, if P1798.sg κ = .left then (N : ℤ) - (lo - 1) else (N : ℤ) - (hi - 1), side_place (k := κ) X.state, by split_ifs <;> simp, fun ℓ m hm m1 m2 => ?_⟩
    obtain ⟨ℓ', r, E, r0, -, r2, r3⟩ := P2249.outer_num X.exact X.event X.step c2 m1 (m2.trans hlen)
    rw [hf] at hm
    obtain rfl : ℓ = ℓ' := E.2 _ hm rfl
    have hl := label_len (k := κ) r3
    refine ⟨N - r, P2217.label_back _ κ r0 hl r3, ?_⟩
    rw [Nat.cast_sub hl, r2]
    split_ifs <;> ring
  · refine ⟨kid a n, sits_of hP ?_⟩
    filter_upwards [st 1 one_pos, run.outer_top.eventually_gt_atTop 0] with j ⟨z, e, s, runs, c, X⟩ k1
    have ho : (P1867.panelAt y.primary b.ω b.u b.h i r₀ j).outer = runs.length := by rw [X.panel]; exact P1481.panel_outer X.event X.step
    rw [ho] at k1
    have k1 : 0 < runs.length := by exact_mod_cast k1
    obtain ⟨c1, c2⟩ := cuts runs.length
    set lo := ⌊(runs.length : ℝ) * (P1514.cuts b.u r₀).1⌋₊
    set hi := ⌊(runs.length : ℝ) * (P1514.cuts b.u r₀).2⌋₊
    have hF := P1172.event_face X.event X.step
    have hf : b.face y (i,true,1) j = _ := X.inner
    obtain ⟨ρ', -, H⟩ := P1646.face_ring X.event.1.1 X.step hF (P874.valid_pos X.event.1)
    have hlen := P2223.inner_length' H k1 c1 c2
    rw [← hf] at hlen
    refine ⟨_, -1, if (!decide (s = .left)) = true then (innerBefore (facePanel (y.primary.finite j b.ω).2.1 z e) hi : ℤ) else (runs.sum : ℤ) - innerBefore (facePanel (y.primary.finite j b.ω).2.1 z e) lo, .inl ⟨_, X.child, rfl⟩, .inr rfl, fun ℓ m hm m1 m2 => ?_⟩
    obtain ⟨ℓ', r, E, r1, r2⟩ := P2249.inner_num ((P656.boundary_length _).trans hF.2.1.symm) H k1 c1 c2 (show 0 < m by omega) (by omega)
    rw [hf] at hm
    obtain rfl : ℓ = ℓ' := E.2 _ hm rfl
    exact ⟨r, by rw [P505.detachedCaller_disk]; exact r2, by rw [r1]; ring⟩

end CriticalFK.P2203

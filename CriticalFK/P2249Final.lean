import CriticalFK.P2249Site
import CriticalFK.P2179Plan

/-! P2249, part 4: **`P2179.Gap2`** (slices create slots of their ring). Outer side of the ring of a picked child: on a left ring the number is κ + depth with κ = begin of the slice, on a right ring κ - depth with κ = end of the slice. Inner side: always κ - depth, from the root of the child.
Central ring: κ + depth on the blue side, κ - depth on the red side. No exploration is used. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2249
open I01 S08 P1548 P2153 P2179
open P965 (innerBefore)
open P2036 (nd)
open P2177 (Site)
open P598 (kid)
open P1867 (panelAt RingRun)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω}

theorem kid_ne (a : S12.Address) (n : ℕ) : kid a n ≠ [] ∧ kid a n ≠ [0] := by
  rw [P2066.kid_child]; unfold P873.child
  split_ifs with h
  · exact ⟨by simp, by simp⟩
  · refine ⟨by simp, fun e => ?_⟩
    have := congrArg List.length e
    simp at this
    exact h this

theorem roof_ne (v : SurfaceInput) (a : S12.Address) (n : ℕ) : roof v a ≠ kid a n := fun e => by
  have h1 := congrArg List.length e
  have h2 : (kid a n).length = a.length + 1 := by
    rw [P2066.kid_child]; unfold P873.child
    split_ifs with h
    · simp [h]
    · simp
  unfold roof at h1
  rw [List.length_take, h2] at h1
  omega

/-- **A slice of a picked child.** -/
theorem chunk_runs (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) {i : ℕ} {A a : S12.Address} {ε : ℚ} {t t' : MosaicTime} (hr : (mosaicRequests b.h)[i]? = some (.chunk A ε t t')) (hb : P1995.TreeName (surfaceInput y b.ω) A a)
    {n : ℕ} (hn : P1995.Picks (surfaceInput y b.ω) a true ε (b.u.2[i]?.getD 0) n) (h0 : 0 ≤ mosaicTime b.u t) (h1 : mosaicTime b.u t < mosaicTime b.u t') (h2 : mosaicTime b.u t' ≤ 1) :
    Runs y b (i,true,0) (roof (surfaceInput y b.ω) a) ∧ Runs y b (i,true,1) (kid a n) := by
  obtain ⟨run, I, st⟩ := chunk_ring S hl hr hb hn
  have sgn := (picks_sign hn).1
  obtain ⟨ne, ne0⟩ := kid_ne a n
  set g := kid a n with hg
  set ρ := P598.perimOf (nd (surfaceInput y b.ω) g) with hρ
  set δ := !(nd (surfaceInput y b.ω) g).2.2.1 with hδ
  set R := panelAt y.primary b.ω b.u b.h i (.chunk A ε t t') with hR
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
  set α := mosaicTime b.u t with hα
  set β := mosaicTime b.u t' with hβ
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
  constructor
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

/-- **A slice of the central ring.** -/
theorem central_runs (S : Site y b.ω b.u) {i : ℕ} {t t' : MosaicTime} (hr : (mosaicRequests b.h)[i]? = some (.central t t'))
    (h0 : 0 ≤ mosaicTime b.u t) (h1 : mosaicTime b.u t < mosaicTime b.u t') (h2 : mosaicTime b.u t' ≤ 1) : Runs y b (i,true,0) [] ∧ Runs y b (i,true,1) [0] := by
  have F := P2066.facts_of S.fit
  obtain ⟨run, hB⟩ := P2137.central_run S.seen
  rw [(P2232.rim_length S.fit (F.node_at [])).2] at run
  set ρ := P598.perimOf (nd (surfaceInput y b.ω) []) with hρ
  set R := fun j => centralPanel (y.primary.finite j b.ω) with hR
  have hP := run.scale
  have B : Balanced y b.ω R := fun η hη => by
    filter_upwards [P2232.central_balance S.seen hη, hB] with j j1 j2 o ho
    exact j1 o (j2 ▸ ho)
  have C := cuts_of run B h0 h1.le h2
  set α := mosaicTime b.u t with hα
  set β := mosaicTime b.u t' with hβ
  have ρ0 : 0 < ρ := run.pos
  have αρ : 0 ≤ α * ρ := mul_nonneg h0 ρ0.le
  have βρ : β * ρ ≤ ρ := mul_le_of_le_one_left ρ0.le h2
  have hlt : α * ρ < β * ρ := mul_lt_mul_of_pos_right h1 ρ0
  have red : ∀ {j : ℕ} {pair}, embeddedCut (markedLoop (y.primary.finite j b.ω)) = some pair → pair.2.filling.1 = palmRed (y.primary.finite j b.ω) := by
    intro j pair h1
    unfold embeddedCut at h1
    obtain ⟨q, -, h1⟩ := Option.bind_eq_some_iff.mp h1
    split_ifs at h1 with h
    cases Option.some.inj h1
    rfl
  have big : ∀ᶠ j in atTop, 0 < palmBlue (y.primary.finite j b.ω) := by
    filter_upwards [hB, run.outer_top.eventually_gt_atTop 0] with j h1 h2
    rw [h1] at h2; exact_mod_cast h2
  -- both roots have the same length
  have eρ : P598.perimOf (nd (surfaceInput y b.ω) [0]) = ρ := by
    obtain ⟨⟨f, f1, f2⟩, -⟩ := P2232.rim_length S.fit (F.node_at [0])
    refine tendsto_nhds_unique f1 (C.inAll.congr' ?_)
    filter_upwards [P2232.roots S.seen, big, hB] with j ⟨pair, p1, _, p2⟩ j1 j2
    rw [f2 j _ p2, show (freshCaller (y.primary.finite j b.ω).2.1 pair.2 true).disk.filling.1 = _ from red p1, j2, (P1646.central_ring p1).before_all j1]
  have face : ∀ {j : ℕ}, (centralPanel (y.primary.finite j b.ω)).outer = palmBlue (y.primary.finite j b.ω) → ∀ k < 2,
      b.face y (i,true,k) j = (R j).interface ⌊((R j).outer : ℝ) * α⌋₊ ⌊((R j).outer : ℝ) * β⌋₊ (decide (k = 0)) := by
    intro j hj k hk
    change chartInterface (y.primary.finite j b.ω) (y.primary.scale j) b.h b.u (i,true,k) = _
    rw [P1648.port_read hr]
    simp only [hR]
    rw [hj]
    interval_cases k <;> rfl
  constructor
  · refine runs_of (g := []) (rev := false) hP (K := fun j => (⌊((R j).outer : ℝ) * α⌋₊ : ℤ)) (by simpa using C.low) C.size ?_ (.inl ⟨rfl, .inl rfl⟩) ?_ ?_ ?_
    · refine reach_of hP C.size fun η hη => ?_
      filter_upwards [P2232.roots S.seen, hB, hP.eventually_gt_atTop 0] with j ⟨pair, p1, _, _⟩ j2 j3
      rw [face j2 0 (by omega)]
      have := P2223.outer_length (P1646.central_ring p1) (C.le j) (j2 ▸ C.top j)
      simp only [decide_true]
      rw [show ((R j).interface _ _ true).length = _ from this, sub_self, abs_zero]
      positivity
    · unfold P2179.low; simp; linarith
    · unfold P2179.high P2179.size; simp; linarith
    · filter_upwards [P2232.roots S.seen, hB] with j ⟨pair, p1, p2, _⟩ j2 m m1 m2
      have bl : pair.1.boundary.length = palmBlue (y.primary.finite j b.ω) := (P656.boundary_length _).trans (P1178.blue_perimeter p2)
      obtain ⟨ℓ, E, x⟩ := blue_num (m := m) (lo := ⌊((R j).outer : ℝ) * α⌋₊) (hi := ⌊((R j).outer : ℝ) * β⌋₊) bl (P1646.central_ring p1) ((C.top j).trans_eq j2) (by omega)
      refine ⟨ℓ, ⌊((R j).outer : ℝ) * α⌋₊ + m, ?_, ?_, by simp⟩
      · rw [face j2 0 (by omega)]; exact E
      · unfold P2179.Ring
        rw [ite_eq_left (.inl rfl)]
        exact ⟨_, p2, x⟩
  · refine runs_of (g := []) (rev := true) hP (K := fun j => (innerBefore (R j) (R j).outer : ℤ) - innerBefore (R j) ⌊((R j).outer : ℝ) * α⌋₊) (κ := ρ - α * ρ) ((C.inAll.sub C.inLow).congr fun j => by push_cast; rw [sub_div]) C.inSize ?_ (.inl ⟨rfl, .inr rfl⟩) ?_ ?_ ?_
    · refine reach_of hP C.inSize fun η hη => ?_
      filter_upwards [P2232.roots S.seen, hB, hP.eventually_gt_atTop 0, big] with j ⟨pair, p1, _, _⟩ j2 j3 j4
      rw [face j2 1 (by omega)]
      have := P2223.inner_length' (P1646.central_ring p1) j4 (C.le j) (j2 ▸ C.top j)
      simp only [one_ne_zero, decide_false]
      rw [show ((R j).interface _ _ false).length = _ from this, sub_self, abs_zero]
      positivity
    · unfold P2179.low; simp; linarith
    · unfold P2179.high P2179.size; simp; linarith
    · filter_upwards [P2232.roots S.seen, hB, big] with j ⟨pair, p1, _, p2⟩ j2 j4 m m1 m2
      have H := P1646.central_ring p1
      obtain ⟨ℓ, x, E, x1, x2⟩ := inner_num (lo := ⌊((R j).outer : ℝ) * α⌋₊) (hi := ⌊((R j).outer : ℝ) * β⌋₊) ((P656.boundary_length _).trans (red p1)) H j4 (C.le j) ((C.top j).trans_eq j2) (show 0 < m by omega) (show m < innerBefore (R j) _ - innerBefore (R j) _ by omega)
      refine ⟨ℓ, x, ?_, ?_, ?_⟩
      · rw [face j2 1 (by omega)]; exact E
      · unfold P2179.Ring
        rw [ite_eq_left (.inl rfl)]
        exact ⟨_, p2, x2⟩
      · rw [x1]
        simp only [Bool.false_eq_true, ite_false, ite_true, hR]
        rw [j2, H.before_all j4]

/-- **One good block.** -/
theorem slices_block (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) (e : surfaceInput y b.ω = b.r.1.1) (hR : ReadsAll b.r.1.1 b.h b.u b.J b.π) :
    ∀ p i P c f f', b.Spot p i P → ArcOf P c f f' → ∀ k < 2, Runs y b (i,true,k) (Under b.r.1.1 P k) := by
  intro p i P c α β hs hA k hk
  have hP : Reads b.r.1.1 (mosaicRequests b.h) b.u i P := by
    obtain ⟨l1, h1⟩ := List.getElem?_eq_some_iff.1 hs.1
    obtain ⟨l2, h2⟩ := List.getElem?_eq_some_iff.1 hs.2
    rw [← h1, ← h2]
    exact (List.forall₂_iff_get.1 hR).2 p l1 l2
  rw [← e] at hP ⊢
  rcases hA with ⟨a, n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨A, ε, t, t', hr, hA, hn, k1, k2⟩ := hP
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    obtain ⟨-, -, -, -, q1, q2⟩ := P2135.chunk_cuts h0
    obtain ⟨w1, w2⟩ := chunk_runs S hl hr hA hn (P1514.cuts_nonneg (.inl rfl) h0).1 q2 q1
    interval_cases k
    · exact w1
    · exact w2
  · obtain ⟨t, t', hr, k1, k2⟩ := hP
    obtain ⟨j₀, h0⟩ := (hl.at hr).exists
    obtain ⟨-, -, -, -, q1, q2⟩ := P2135.central_cuts h0
    obtain ⟨w1, w2⟩ := central_runs S hr (P1514.cuts_nonneg (.inr ⟨t, t', rfl⟩) h0).1 q2 q1
    interval_cases k
    · exact w1
    · exact w2

/-- **`P2179.Gap2`.** The two hypotheses are the named steps of `P2179.Gap4_plan`. -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2179.Gap2 := by
  intro Ω _ _ y hy q _ K W _ _
  refine ⟨{ω | ∀ᵐ u ∂mosaicMarkLaw, Site y ω u}, univ, P2177.site_ae h1 h3 hy, .of_forall fun _ => trivial, fun ω hω r _ e => ?_⟩
  filter_upwards [hω] with u S c J π H
  obtain ⟨bound, hb⟩ := H.1.1.2.1
  exact slices_block (b := ⟨ω,r,u,c,J,π⟩) S (hb.mono fun j hj => hj.2.1.2.1) e H.2.2.1

end CriticalFK.P2249
#print axioms CriticalFK.P2249.Gap2_of
#check (CriticalFK.P2249.Gap2_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2179.Gap2)

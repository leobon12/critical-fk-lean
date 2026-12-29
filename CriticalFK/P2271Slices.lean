import CriticalFK.P2203Ring
import CriticalFK.P2249Final

/-! P2271, part 6: a slice of a ring follows ONE side of one ring with ONE shift on all windows inside (`Whole`). `P2179.Runs` says this only for small windows; the proofs of `P2249.runs_of`, `P2203.chunk_runs` and `P2249.central_runs` give the stronger form,
so their texts are here once more with this end. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open S08 I01 P1153 P1374 P1514 P1548 P2153 P2179 P2249 P2203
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

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {q : BoundaryPort} {g d : S12.Address} {rev : Bool}

/-- One side of one ring, one shift, all windows inside. -/
def Whole (y : RawSurfaceData Ω) (b : Block Ω) (q : BoundaryPort) : Prop :=
  ∀ L, b.Reach y q L → ∃ g d rev κ, ∀ u w, 0 < u → u < w → w < L → Follows y b q g d rev κ u w

/-- Exact numbers give a run along the ring, on every inner window (text of `P2249.runs_of`). -/
theorem whole_of (hP : Tendsto y.primary.scale atTop atTop) {K : ℕ → ℤ} {M : ℕ → ℕ} {κ L : ℝ} (hK : Tendsto (fun j => (K j : ℝ) / y.primary.scale j) atTop (𝓝 κ)) (hM : Tendsto (fun j => (M j : ℝ) / y.primary.scale j) atTop (𝓝 L))
    (hL : b.Reach y q L) (side : Sides (surfaceInput y b.ω) g d) (h0 : 0 ≤ low rev κ 0 L) (h1 : high rev κ 0 L ≤ size (surfaceInput y b.ω) g d) (H : Num y b q g d rev K M) : Whole y b q := by
  intro L' hL'
  obtain rfl := tendsto_nhds_unique hL' hL
  refine ⟨g, d, rev, κ, fun u' w' u0 a2 wL => ?_⟩
  -- all sizes at once, for a small error
  have key : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ᶠ j in atTop, |(K j : ℝ) - κ * y.primary.scale j| ≤ η * y.primary.scale j ∧ (∀ m : ℕ, (u' - η) * y.primary.scale j ≤ m → (m : ℝ) ≤ (w' + η) * y.primary.scale j → 2 ≤ m ∧ m + 2 ≤ M j) ∧
      ∀ m, 2 ≤ m → m + 2 ≤ M j → ∃ ℓ X : ℕ, ((ℓ,m) ∈ b.face y q j ∧ ∀ a ∈ b.face y q j, a.2 = m → a.1 = ℓ) ∧ Ring y b.ω j g d X ℓ ∧ (X : ℤ) = if rev then K j - m else K j + m := by
    intro ε hε
    set η := min ε (min (u' / 2) ((L' - w') / 4)) with hη
    have b1 : η ≤ ε := min_le_left _ _
    have b2 : η ≤ u' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have b3 : η ≤ (L' - w') / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have b0 : 0 < η := lt_min hε (lt_min (by linarith) (by linarith))
    refine ⟨η, b0, b1, ?_⟩
    filter_upwards [near_of hP hK b0, near_of hP hM b0, H, hP.eventually_ge_atTop (2 / η), hP.eventually_gt_atTop 0] with j c1 c2 c3 c4 c5
    rw [div_le_iff₀ b0] at c4
    refine ⟨c1, fun m m1 m2 => ?_, c3⟩
    have d1 : η * y.primary.scale j ≤ (u' - η) * y.primary.scale j := mul_le_mul_of_nonneg_right (by linarith) c5.le
    have d2 : (w' + η) * y.primary.scale j + 2 * (η * y.primary.scale j) ≤ L' * y.primary.scale j := by
      have := mul_le_mul_of_nonneg_right (show w' + η + 2 * η ≤ L' by linarith) c5.le
      linarith
    have d3 := (abs_le.1 c2).1
    constructor
    · have : (2 : ℝ) ≤ m := by linarith
      exact_mod_cast this
    · have : (m : ℝ) + 2 ≤ M j := by linarith
      exact_mod_cast this
  refine ⟨side, ?_, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · unfold low at h0 ⊢; split_ifs at h0 ⊢ <;> linarith
  · unfold high at h1 ⊢; split_ifs at h1 ⊢ <;> linarith
  · obtain ⟨η, b0, b1, hη⟩ := key ε hε
    filter_upwards [hη, hP.eventually_gt_atTop 0] with j ⟨c1, c2, c3⟩ c5 a ha m1 m2
    have e0 : 0 < η * y.primary.scale j := mul_pos b0 c5
    obtain ⟨n1, n2⟩ := c2 a.2 (by linarith [sub_mul u' η (y.primary.scale j)]) (by linarith [add_mul w' η (y.primary.scale j)])
    obtain ⟨ℓ, X, ⟨-, e1⟩, e2, e3⟩ := c3 a.2 n1 n2
    refine ⟨X, by rw [e1 a ha rfl]; exact e2, ?_⟩
    have e4 : (X : ℝ) - spot rev (κ * y.primary.scale j) a.2 = K j - κ * y.primary.scale j := by
      have : (X : ℝ) = if rev then (K j : ℝ) - a.2 else K j + a.2 := by
        cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e3 ⊢ <;> exact_mod_cast e3
      rw [this]; unfold spot; split_ifs <;> ring
    rw [e4]
    exact c1.trans (mul_le_mul_of_nonneg_right b1 c5.le)
  · obtain ⟨η, b0, b1, hη⟩ := key ε hε
    filter_upwards [hη, hP.eventually_gt_atTop 0] with j ⟨c1, c2, c3⟩ c5 X m1 m2
    have k1 := abs_le.1 c1
    have e0 : 0 < η * y.primary.scale j := mul_pos b0 c5
    -- the number in the interface
    set v : ℤ := if rev then K j - X else X - K j with hv
    have hvr : (v : ℝ) = if rev then (K j : ℝ) - X else X - K j := by rw [hv]; split_ifs <;> push_cast <;> rfl
    have r1 : (u' - η) * y.primary.scale j ≤ v ∧ (v : ℝ) ≤ (w' + η) * y.primary.scale j := by
      rw [hvr]; unfold low at m1; unfold high at m2
      split_ifs at m1 m2 ⊢ <;> constructor <;> linarith [k1.1, k1.2, sub_mul u' η (y.primary.scale j), add_mul w' η (y.primary.scale j), sub_mul κ w' (y.primary.scale j), sub_mul κ u' (y.primary.scale j), add_mul κ u' (y.primary.scale j), add_mul κ w' (y.primary.scale j)]
    have v0 : 0 ≤ v := by
      have p1 : 0 ≤ (u' - η) * y.primary.scale j ∨ (u' - η) < 0 := by
        rcases le_or_gt 0 (u' - η) with h | h
        · exact .inl (mul_nonneg h c5.le)
        · exact .inr h
      by_contra hn
      have hv1 : (v : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      rcases p1 with p1 | p1
      · linarith [r1.1]
      · have := (c2 0 (by push_cast; exact (mul_neg_of_neg_of_pos p1 c5).le) (by push_cast; exact mul_nonneg (by linarith) c5.le)).1
        omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le v0
    rw [hm] at r1 hv
    push_cast at r1
    obtain ⟨n1, n2⟩ := c2 m r1.1 r1.2
    obtain ⟨ℓ, X', ⟨e1, -⟩, e2, e3⟩ := c3 m n1 n2
    have e4 : X' = X := by
      have hv' : (m : ℤ) = _ := hv
      split_ifs at hv' e3 <;> omega
    subst e4
    refine ⟨_, e1, e2, ?_⟩
    have e5 : (X' : ℝ) - spot rev (κ * y.primary.scale j) (m : ℝ) = K j - κ * y.primary.scale j := by
      have : (X' : ℝ) = if rev then (K j : ℝ) - m else K j + m := by
        cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] at e3 ⊢ <;> exact_mod_cast e3
      rw [this]; unfold spot; split_ifs <;> ring
    change |(X' : ℝ) - spot rev (κ * y.primary.scale j) (m : ℝ)| ≤ _
    rw [e5]
    exact c1.trans (mul_le_mul_of_nonneg_right b1 c5.le)

/-- **A slice of a picked child** (text of `P2203.chunk_runs`). -/
theorem chunk_whole (S : Site y b.ω b.u) (hl : P1311.Legal y.primary b.ω b.u b.h) {i : ℕ} {A a : S12.Address} {ε : ℚ} {r₀ : MosaicRequest} (hr : (mosaicRequests b.h)[i]? = some r₀) (hF : FaceLike r₀ A ε) (hb : P1995.TreeName (surfaceInput y b.ω) A a)
    {n : ℕ} (hn : P1995.Picks (surfaceInput y b.ω) a true ε (b.u.2[i]?.getD 0) n) (h0 : 0 ≤ (P1514.cuts b.u r₀).1) (h1 : (P1514.cuts b.u r₀).1 < (P1514.cuts b.u r₀).2) (h2 : (P1514.cuts b.u r₀).2 ≤ 1) :
    (∃ L, ∀ k < 2, b.Reach y (i,true,k) L) ∧ Whole y b (i,true,0) ∧ Whole y b (i,true,1) := by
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
    refine whole_of (g := g) (rev := !δ) hP hK C.size (len 0 (by omega)) (.inr ⟨ne, ne0, sgn, .inr ⟨a, n, rfl, rfl⟩⟩) ?_ ?_ ?_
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
    refine whole_of (g := g) (rev := true) hP hK C.inSize (len 1 (by omega)) (.inr ⟨ne, ne0, sgn, .inl rfl⟩) ?_ ?_ ?_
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

/-- **A slice of the central ring** (text of `P2249.central_runs`). -/
theorem central_whole (S : Site y b.ω b.u) {i : ℕ} {t t' : MosaicTime} (hr : (mosaicRequests b.h)[i]? = some (.central t t'))
    (h0 : 0 ≤ mosaicTime b.u t) (h1 : mosaicTime b.u t < mosaicTime b.u t') (h2 : mosaicTime b.u t' ≤ 1) : Whole y b (i,true,0) ∧ Whole y b (i,true,1) := by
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
  · refine whole_of (g := []) (rev := false) hP (K := fun j => (⌊((R j).outer : ℝ) * α⌋₊ : ℤ)) (by simpa using C.low) C.size ?_ (.inl ⟨rfl, .inl rfl⟩) ?_ ?_ ?_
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
  · refine whole_of (g := []) (rev := true) hP (K := fun j => (innerBefore (R j) (R j).outer : ℤ) - innerBefore (R j) ⌊((R j).outer : ℝ) * α⌋₊) (κ := ρ - α * ρ) ((C.inAll.sub C.inLow).congr fun j => by push_cast; rw [sub_div]) C.inSize ?_ (.inl ⟨rfl, .inr rfl⟩) ?_ ?_ ?_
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

end CriticalFK.P2271

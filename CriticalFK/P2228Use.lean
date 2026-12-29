import CriticalFK.P2228Form
import CriticalFK.P1345Consume

/-! P2228: the lines of every creating port and every sweep or terminal have the form `Frm`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2228
open P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P1345 (Sg read_sweep read_terminal sideOf)
open P1648 (Eater port_read)
open P2051 (sgn)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem Sg.neg' {a : ℤ} (h : Sg a) : Sg (-a) := by rcases h with rfl | rfl <;> simp [Sg]

/-- The values which the compiler takes, for one pair of ports. -/
theorem vals_ev (G : Good p ω h m) {i k i' k' : ℕ} (L : List (ℕ → ℤ)) {τ : ℤ} (hτ : Sg τ) {Y D : ℕ → ℤ}
    (hc : ∀ᶠ j in atTop, ∀ v e b, (v, e) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) → (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') →
      ∃ a ∈ L, ∃ l ∈ ({-1, 0, 1} : Finset ℤ), (e : ℤ) = (a j + Y j + l * D j) + τ * b) :
    ∀ᶠ j in atTop, ∀ rev, rev = transportReversed (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (chartInterface (p.finite j ω) (p.scale j) h m (i', false, k')) →
      ∀ z ∈ transportValues (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (chartInterface (p.finite j ω) (p.scale j) h m (i', false, k')) rev,
        ∃ a ∈ L, ∃ l : ℤ, |l| ≤ 1 ∧ z = -(sgn rev * (a j + Y j + l * D j)) := by
  filter_upwards [hc, P1684.spread_of G ((3 * L.length) * (3 * L.length) + 1) i k i' k'] with j h1 h2 rev hr z hz
  subst hr
  let V : Finset ℤ := (L.toFinset ×ˢ ({-1, 0, 1} : Finset ℤ)).image fun x => x.1 j + Y j + x.2 * D j
  have hV : V.card ≤ 3 * L.length := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, mul_comm]
    exact Nat.mul_le_mul Finset.card_le_three (List.toFinset_card_le L)
  obtain ⟨c, hc, e⟩ := value_of hτ (V := V) (fun v e b h3 h4 => by
    obtain ⟨a, ha, l, hl, he⟩ := h1 v e b h3 h4
    exact ⟨_, Finset.mem_image.2 ⟨(a, l), Finset.mem_product.2 ⟨List.mem_toFinset.2 ha, hl⟩, rfl⟩, he⟩)
    (h2.imp (fun h => lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.mul_le_mul hV hV)) h) id) hz
  obtain ⟨⟨a, l⟩, hx, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨ha, hl⟩ := Finset.mem_product.1 hx
  refine ⟨a, List.mem_toFinset.1 ha, l, ?_, e⟩
  have hl : l = -1 ∨ l = 0 ∨ l = 1 := by simpa using hl
  rcases hl with rfl | rfl | rfl <;> simp

/-- The size of a terminal disk. -/
theorem terminal_size {x : PalmSample} {P : ℝ} {i : ℕ} {t : MosaicTime} {d : FanCaller (ST1.representative x.2.1.1.1)} (hd : mosaicCaller x n = some d)
    (h0 : 0 < (mosaicTrace x n).length) {w} (hw : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some w) {D : S08.Filling}
    (hD : (readMosaicPiece x P (mosaicRequests h) m i (.terminal n t)).terminalDisk = some D) :
    (D.1 : ℤ) = (w.frame.sideList .left).length + (w.frame.sideList .right).length + 2 := by
  have size : ∀ {N : ℕ+} {M : ST1.Decorated N} (D : EmbeddedDisk M) (k : ℕ), (D.rerootAt k).filling.1 = D.filling.1 := by
    intro N M D k; unfold EmbeddedDisk.rerootAt; split <;> rfl
  have e : D.1 = w.disk.filling.1 := by
    have h1 : (readMosaicPiece x P (mosaicRequests h) m i (.terminal n t)).after = some w := hw
    unfold MosaicPiece.terminalDisk MosaicPiece.terminalCell at hD
    rw [h1] at hD
    simp only [Option.map_some, Option.some.injEq] at hD
    rw [← hD]
    split_ifs
    · rfl
    · simp only [PeelState.pointedDisk, size]
  obtain ⟨-, -, i, hr⟩ := valid_state hd h0 hw
  have := congrArg List.length hr
  simp only [SlotFrame.slots, SlotFrame.sideList, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this ⊢
  rw [e, ← P656.boundary_length]; omega

/-- The lines of the creating port (i,k) and the consumer number i' (request r') with the rim y, at the size number j. -/
def Wl (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i k i' : ℕ) (r' : MosaicRequest) (y j : ℕ) (σ w : ℤ) : Prop :=
  ∃ y' rev z, rev = transportReversed (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (chartInterface (p.finite j ω) (p.scale j) h m (i', false, y')) ∧
    z ∈ transportValues (chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (chartInterface (p.finite j ω) (p.scale j) h m (i', false, y')) rev ∧
    match r' with
    | .sweep _ _ _ => y' = y ∧ σ = sgn rev ∧ w = z
    | .terminal _ _ => (y' = 0 ∧ σ = sgn rev ∧ w = z) ∨ (y' = 1 ∧ σ = -sgn rev ∧
        ∃ D, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').terminalDisk = some D ∧ w = D.1 - z)
    | _ => False

theorem Frm.none {W : ℕ → ℤ → ℤ → Prop} (H : ∀ᶠ j in atTop, ∀ σ w, ¬ W j σ w) : Frm p ω h m n W :=
  ⟨[], .start, .nil, .start, 1, 1, .inl rfl, .inl rfl, fun _ => 0, H.mono fun j hj σ w hw => (hj σ w hw).elim⟩

/-- No common label, no line. -/
theorem Wl.none {i k i' : ℕ} {r' : MosaicRequest} {y : ℕ} (H : ∀ᶠ j in atTop, ∀ v e b y', (v, e) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) →
    (v, b) ∉ chartInterface (p.finite j ω) (p.scale j) h m (i', false, y')) : Frm p ω h m n (Wl p ω h m i k i' r' y) := by
  refine .none (H.mono fun j hj σ w ⟨y', rev, z, _, hz, _⟩ => ?_)
  obtain ⟨v, a, b, h1, h2, -⟩ := P1684.mem_values.1 hz
  exact hj v a b y' h1 h2

theorem Rd.mem {x : PalmSample} {w : PeelState (ST1.representative x.2.1.1.1)} (vw : w.Valid) {s : F14.Side} {v b : ℕ} (H : Rd w s v b) : v ∈ w.disk.boundary := by
  refine (mem_boundary vw).2 ?_
  rcases H with H | ⟨-, H, -⟩
  · rcases mem_sideLabels.1 H with ⟨-, h2⟩ | ⟨q, -, h2⟩
    exacts [.inl h2, .inr (.inr ⟨s, q, h2⟩)]
  · exact .inr (.inl H)

theorem rd_fresh {k : ℕ+} {M : ST1.Decorated k} {w : PeelState M} {L : List ℕ} {i v b : ℕ} (H : (v, b) ∈ ((w.freshSides L)[i]?).getD []) : Rd w (sideOf i) v b := by
  rcases i with - | - | i
  · exact .inl (List.mem_filter.1 H).1
  · exact .inl (List.mem_filter.1 H).1
  · exact (List.not_mem_nil H).elim

theorem rd_terminal {k : ℕ+} {M : ST1.Decorated k} {w : PeelState M} {i v b : ℕ}
    (H : (v, b) ∈ ([(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right][i]?).getD []) : Rd w (sideOf i) v b := by
  rcases i with - | - | i
  · have e2 : (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx = sideLabels w.frame .left ++ [(w.frame.target, w.frame.left.length + 1)] := by
      rw [List.zipIdx_append]
      simp [sideLabels, SlotFrame.sideList]
    change (v, b) ∈ (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx at H
    rw [e2, List.mem_append, List.mem_singleton] at H
    rcases H with H | H
    · exact .inl H
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj H
      exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inl H
  · exact (List.not_mem_nil H).elim

/-- **A sweep.** -/
theorem sweep_frm (G : Good p ω h m) {i k i' y : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) {t u : MosaicTime}
    (hi' : (mosaicRequests h)[i']? = some (.sweep n t u)) : Frm p ω h m n (Wl p ω h m i k i' (.sweep n t u) y) := by
  have E := G.env
  have st := sweep_states E hi'
  have W : Eater p ω h m i' (.sweep n t u) t :=
    { get := hi', cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inl rfl⟩
      cut := .sweep_first (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl
      live := st.mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
  have rd : ∀ᶠ j in atTop, ∃ x : PeelState _, x.Valid ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some x ∧ ∀ y v b,
      (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i', false, y) → Rd x (sideOf y) v b := by
    filter_upwards [st] with j ⟨d, x, w, h1, h2, h3, h4, h5⟩
    exact ⟨x, valid_state h1 h2 h3, h3, fun y v b hb => rd_fresh (by rwa [read_sweep hi' y h3 h4] at hb)⟩
  rcases source_seenD G hi k W with A | ⟨A, -⟩
  · refine Wl.none ?_
    filter_upwards [A, rd] with j k1 ⟨x, vx, hx, k2⟩ v e b y' he hb
    exact k1 x hx v (List.mem_map.2 ⟨_, he, rfl⟩) ((k2 y' v b hb).mem vx)
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.port
  have V := vals_ev G (i := i) (k := k) (i' := i') (k' := y) L (τ := -(ρ * dir (sideOf y))) (Sg.neg' (hρ.mul (P1345.dir_sg (sideOf y))))
    (Y := fun j => ρ * dir (sideOf y) * (1 + sideLen (p.finite j ω) n (stp p ω h m n t j) (sideOf y))) (D := sz p ω h m n t) (by
      filter_upwards [hc, rd] with j k1 ⟨x, vx, hx, k2⟩ v e b he hb
      exact k1 x hx _ v e b he (k2 y v b hb))
  refine ⟨L, t, hL, W.cut, 1, -1, .inl rfl, .inr rfl, fun j => ρ * dir (sideOf y) * (1 + sideLen (p.finite j ω) n (stp p ω h m n t j) (sideOf y)), ?_⟩
  filter_upwards [V] with j k1 σ w ⟨y', rev, z, hr, hz, h1⟩
  obtain ⟨rfl, rfl, rfl⟩ := h1
  obtain ⟨a, ha, l, hl, e⟩ := k1 rev hr _ hz
  refine ⟨sgn_sg _, a, ha, -(sgn rev * l), ?_, by rw [e]; ring⟩
  rw [abs_neg, (sgn_sg rev).abs]; omega

/-- **A terminal disk.** -/
theorem terminal_frm (G : Good p ω h m) {i k i' y : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) {t : MosaicTime}
    (hi' : (mosaicRequests h)[i']? = some (.terminal n t)) : Frm p ω h m n (Wl p ω h m i k i' (.terminal n t) y) := by
  have E := G.env
  have hv := E.set.legal.at hi'
  have hc : ¬ IsCentral (.terminal n t) := by rintro ⟨_, _, h⟩; cases h
  have hl : Live p ω h m n t := live_of E hi' hc (hv.mono fun j hj => hj.2.2.1)
  have W : Eater p ω h m i' (.terminal n t) t :=
    { get := hi', cen := hc, fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inr (.inr ⟨t, rfl⟩)⟩
      cut := .stop (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl, live := hl }
  obtain ⟨g, hg⟩ := fresh_fixed E (named_of_occurs (occurs_of hi' hc))
  have A := source_seenD G hi k W
  by_cases h0 : t = .start ∧ g
  · -- the rim of a fresh caller
    obtain ⟨rfl, hg0⟩ := h0
    have rd : ∀ᶠ j in atTop, ∃ d, ∃ w : PeelState _, mosaicCaller (p.finite j ω) n = some d ∧ w.disk = d.disk ∧ mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some w ∧
        ∀ y, chartInterface (p.finite j ω) (p.scale j) h m (i', false, y) = ([d.disk.boundary.zipIdx][y]?).getD [] := by
      filter_upwards [hl, hg] with j ⟨d, _, h1, h2, _⟩ h4
      obtain ⟨w, R, hw⟩ := rim_of h1 h2
      refine ⟨d, w, h1, hw, R.state, fun y => ?_⟩
      rw [read_terminal hi' y (w := w) R.state, ite_eq_left ⟨rfl, h4.2 hg0⟩, hw]
    have rd1 : ∀ᶠ j in atTop, ∀ d, mosaicCaller (p.finite j ω) n = some d → ∀ y v b, (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i', false, y) →
        y = 0 ∧ d.disk.boundary[b]? = some v := by
      filter_upwards [rd] with j ⟨d, w, h1, _, _, h2⟩ d' h3 y v b hb
      cases h1.symm.trans h3
      rw [h2] at hb
      rcases y with - | y
      · exact ⟨rfl, List.mem_zipIdx_iff_getElem?.1 (show (v, b) ∈ d.disk.boundary.zipIdx from hb)⟩
      · exact (List.not_mem_nil hb).elim
    rcases A with A | ⟨-, A | A⟩
    · refine Wl.none ?_
      filter_upwards [A, rd, rd1] with j k1 ⟨d, w, h1, h2, h3, _⟩ k3 v e b y' he hb
      refine k1 w h3 v (List.mem_map.2 ⟨_, he, rfl⟩) ?_
      rw [h2]; exact List.mem_of_getElem? (k3 d h1 y' v b hb).2
    · obtain ⟨j, hj⟩ := A.exists; exact (Nat.lt_irrefl _ hj).elim
    obtain ⟨ρ, hρ, L, hL, hc⟩ := A.rim
    have V := vals_ev G (i := i) (k := k) (i' := i') (k' := 0) L hρ (Y := fun _ => 0) (D := sz p ω h m n .start) (by
      filter_upwards [hc, rd, rd1] with j k1 ⟨d, _, h1, _⟩ k3 v e b he hb
      obtain ⟨a, ha, e1⟩ := k1 d h1 b v e (k3 d h1 0 v b hb).2 he
      exact ⟨a, ha, 0, by simp, by rw [e1]; ring⟩)
    refine ⟨L, .start, hL, .start, 1, -1, .inl rfl, .inr rfl, fun _ => 0, ?_⟩
    filter_upwards [V, rd, rd1] with j k1 ⟨d, _, h1, _⟩ k3 σ w ⟨y', rev, z, hr, hz, h2⟩
    have hy : y' = 0 := by
      obtain ⟨v, a, b, _, h4, -⟩ := P1684.mem_values.1 hz
      exact (k3 d h1 y' v b h4).1
    subst hy
    rcases h2 with ⟨-, rfl, rfl⟩ | ⟨h2, -⟩
    · obtain ⟨a, ha, l, hl, e⟩ := k1 rev hr _ hz
      refine ⟨sgn_sg _, a, ha, -(sgn rev * l), ?_, by rw [e]; ring⟩
      rw [abs_neg, (sgn_sg rev).abs]; omega
    · cases h2
  -- the two sides at the time t
  have rd : ∀ᶠ j in atTop, ∃ d, ∃ x : PeelState _, mosaicCaller (p.finite j ω) n = some d ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n (stp p ω h m n t j) = some x ∧ ∀ y v b, (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i', false, y) → Rd x (sideOf y) v b := by
    filter_upwards [hl, hg, hv] with j ⟨d, x, h1, h2, h3⟩ h4 h5
    refine ⟨d, x, h1, h2, h3, fun y v b hb => rd_terminal ?_⟩
    rwa [read_terminal hi' y h3, ite_eq_right] at hb
    rintro ⟨h6, h7⟩
    refine h0 ⟨?_, h4.1 h7⟩
    by_contra ht
    exact (h5.2.2.2.2 ht : 0 < stp p ω h m n t j).ne' h6
  rcases A with A | ⟨A, -⟩
  · refine Wl.none ?_
    filter_upwards [A, rd] with j k1 ⟨d, x, h1, h2, hx, k2⟩ v e b y' he hb
    exact k1 x hx v (List.mem_map.2 ⟨_, he, rfl⟩) ((k2 y' v b hb).mem (valid_state h1 h2 hx))
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.port
  have V := fun y => vals_ev G (i := i) (k := k) (i' := i') (k' := y) L (τ := -(ρ * dir (sideOf y))) (Sg.neg' (hρ.mul (P1345.dir_sg (sideOf y))))
    (Y := fun j => ρ * dir (sideOf y) * (1 + sideLen (p.finite j ω) n (stp p ω h m n t j) (sideOf y))) (D := sz p ω h m n t) (by
      filter_upwards [hc, rd] with j k1 ⟨d, x, _, _, hx, k2⟩ v e b he hb
      exact k1 x hx _ v e b he (k2 y v b hb))
  refine ⟨L, t, hL, W.cut, 1, -1, .inl rfl, .inr rfl, fun j => ρ * dir .left * (1 + sideLen (p.finite j ω) n (stp p ω h m n t j) .left), ?_⟩
  filter_upwards [V 0, V 1, rd] with j k0 k1 ⟨d, x, h1, h2, hx, _⟩ σ w ⟨y', rev, z, hr, hz, h3⟩
  rcases h3 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, D, hD, rfl⟩
  · obtain ⟨a, ha, l, hl, e⟩ := k0 rev hr _ hz
    refine ⟨sgn_sg _, a, ha, -(sgn rev * l), ?_, by rw [e]; simp only [sideOf, ite_true]; ring⟩
    rw [abs_neg, (sgn_sg rev).abs]; omega
  · obtain ⟨a, ha, l, hl, e⟩ := k1 rev hr _ hz
    have e1 : (D.1 : ℤ) = sz p ω h m n t j := by
      rw [terminal_size h1 h2 hx hD]; simp only [sz]; rw [sideLen_eq hx, sideLen_eq hx]
    refine ⟨by rcases sgn_sg rev with h | h <;> rw [h] <;> simp [Sg], a, ha, 1 + sgn rev * l + sgn rev * ρ, ?_, ?_⟩
    · have := abs_le.1 hl
      rw [abs_le]
      rcases sgn_sg rev with h | h <;> rcases hρ with h' | h' <;> rw [h, h'] <;> constructor <;> omega
    · rw [e1, e]; simp only [sideOf, sz, dir, one_ne_zero, ite_false]; ring

end CriticalFK.P2228

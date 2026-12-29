import CriticalFK.P2263Rings
import CriticalFK.P1648Outer

/-! P2263, part 7: the outer side of a slice of a designated ring, on the sides of the caller just after the jump: one arc on the side of the jump, empty or long. Its ends are a mark, or the
length of the side before the jump, or its length after the jump. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2263
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647
open P2254 (Clear Wn lw Ext lows_clear)
open P1681 (Piece Legit ringNum ringLen ring_limits ringLen_chunk Reach)
open P1648 (ring_side ring_times ringTimes ring_state outer_one low0 act0 slot_rel slot_place)

/-- The target carries no label if its place on the boundary carries none. -/
theorem has_rel {B : List ℕ} {S : List (ℕ × ℕ)} {q v : ℕ} (hq : B[q]? = some v) {d : ℤ} (H : Has S v d) : Rel B S q d := by
  obtain ⟨e, h1, h2⟩ := H
  exact ⟨q, v, e, rfl, h1, hq, h2⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- One sample: the outer labels on the two sides, with the target at the place 0. `L`: length of the side of the ring after the jump. -/
theorem outer_ext {k : ℕ+} {M : ST1.Decorated k} {w : PeelState M} (hw : w.Valid) {s : F14.Side} {N lo hi : ℕ} (hN : N ≤ (w.frame.sideList s).length + 2) (h2 : 2 ≤ N) (hl : lo ≤ hi) (hh : hi ≤ N)
    (ha : w.disk.boundary[act0 s N]? = some w.frame.active) {S : List (ℕ × ℕ)}
    (hR : ∀ k d, Rel w.disk.boundary S k d ↔ max (low0 s N lo hi : ℤ) 1 - 1 ≤ k ∧ k < (low0 s N lo hi : ℤ) + (hi - lo : ℕ) - 1 ∧ d = 1 - (low0 s N lo hi : ℤ) + 1 * k) (k d : ℤ) :
    (∀ s', s' ≠ s → ¬ Ext w.frame s' S k d) ∧
    (s = .left → (Ext w.frame .left S k d ↔ ((w.frame.sideList .left).length : ℤ) - hi + 3 ≤ k ∧
      k < min ((w.frame.sideList .left).length + 1 : ℤ) ((w.frame.sideList .left).length + 3 - lo) ∧ d = (w.frame.sideList .left).length + 2 - lo + -1 * k)) ∧
    (s = .right → (Ext w.frame .right S k d ↔ max ((w.frame.sideList .right).length + 2 - hi : ℤ) ((w.frame.sideList .right).length + 3 - N) ≤ k ∧
      k < min ((w.frame.sideList .right).length + 1 : ℤ) ((w.frame.sideList .right).length + 2 - lo) ∧ d = hi - (w.frame.sideList .right).length - 2 + 1 * k)) := by
  obtain ⟨hL, -, q, h16, h17⟩ := slot_place hw ha
  have hT : ¬ Has S w.frame.target d := fun H => by
    have := (hR _ _).1 (has_rel h16 H)
    unfold low0 at this; unfold act0 at h17
    cases s <;> simp only [SlotFrame.sideList, reduceCtorEq, ite_true, ite_false] at * <;> omega
  have key : ∀ s', Ext w.frame s' S k d ↔ Rel (w.frame.sideList s') S (k - 1) d := fun s' => ⟨fun h => h.resolve_left fun h => hT h.2, .inr⟩
  refine ⟨fun s' h => ?_, ?_, ?_⟩
  · rw [key, slot_rel hw ha, hR, hR, hR]
    unfold low0 act0
    cases s <;> cases s' <;> first | exact (h rfl).elim | skip
    all_goals simp only [SlotFrame.sideList, P1648.sg, reduceCtorEq, ite_true, ite_false] at *; omega
  · rintro rfl
    rw [key, slot_rel hw ha, hR, hR, hR]
    unfold low0 act0
    simp only [SlotFrame.sideList, P1648.sg, ite_true] at *; omega
  · rintro rfl
    rw [key, slot_rel hw ha, hR, hR, hR]
    unfold low0 act0
    simp only [SlotFrame.sideList, P1648.sg, reduceCtorEq, ite_false] at *; omega

/-- A reading without ring cuts is a reading. -/
theorem seen_true {ring : Bool} (hr : ring = false) {y : ℕ → ℤ} (H : Seen ring (fun j => p.finite j ω) p.scale h m n y) : Seen true (fun j => p.finite j ω) p.scale h m n y := by
  induction H with
  | const n c => exact .const n c
  | low ht hu => exact .low ht hu
  | source n => exact .source n
  | sub _ _ ih ih' => exact ih.sub ih'
  | congr _ he ih => exact ih.congr he
  | up hr ha hj _ hb ih => exact .up hr ha hj ih hb
  | slice h0 => rw [hr] at h0; cases h0
  | blue h0 => rw [hr] at h0; cases h0
  | red h0 => rw [hr] at h0; cases h0
  | inner h0 => rw [hr] at h0; cases h0

variable (E : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
include E hi hr

/-- **The outer side of a slice** just after the jump. -/
theorem outer_long : Mine p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r.address (.afterJump i) := by
  have hj := (ring_jump hr).1
  have T := E.gen.env.set
  have C := E.kk r.address
  have P := E.gen.scale
  have O := P1648.outer_anch E.gen.env hi hr
  have hn : Here p ω r.address := live_here O.live
  obtain ⟨s, hs⟩ := ring_side E.gen.env hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  obtain ⟨o1, o2, o3⟩ := ring_order E.marks hi hr
  have ca : IsCut h r.address (.afterJump i) := .after hi rfl hj
  have cb : IsCut h r.address (.beforeJump i) := .before hi rfl hj
  -- lengths of the side before and after
  set L : ℕ → ℤ := lw p ω h m r.address s (.afterJump i) (.afterJump i) with hLdef
  set H : ℕ → ℤ := lw p ω h m r.address s (.beforeJump i) (.beforeJump i) with hHdef
  have G : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some e.after ∧
      e.step = .face s runs ∧ runs.length = N ∧ e.after.Valid ∧ L j = (e.after.frame.sideList s).length ∧ L j + 2 = H j + N ∧ 0 ≤ H j ∧ 3 ≤ N ∧
      ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ≤ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ≤ N ∧
      e.after.disk.boundary[act0 s N]? = some e.after.frame.active ∧
      ∀ k d, Rel e.after.disk.boundary (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) k d ↔
        max (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) 1 - 1 ≤ k ∧
        k < (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) +
          (⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℕ) - 1 ∧
        d = 1 - (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) + 1 * k := by
    filter_upwards [ring_state E.gen.env hi hr, T.legal.at hi, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    have hw := valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    rw [hcut] at k1 k2 k5
    have q1 : L j = (e.after.frame.sideList s).length := by rw [hLdef, lw_len, sideLen_eq h5]
    have q2 : H j = (z.frame.sideList s).length := by rw [hHdef, lw_len, sideLen_eq h3.1]
    exact ⟨runs.length, z, e, runs, h3, h5, h7, rfl, hw, q1, by omega, by omega, h8, k1, k2, k3, k5⟩
  obtain ⟨N, G⟩ := G.choice
  set u : ℕ → ℤ := fun j => (⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℤ) with hu
  set w : ℕ → ℤ := fun j => (⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) with hwd
  have bas : ∀ᶠ j in atTop, L j + 2 = H j + N j ∧ 0 ≤ H j ∧ 3 ≤ N j ∧ 0 ≤ u j ∧ u j ≤ w j ∧ w j ≤ N j := by
    filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, _, h1, h2, h3, h4, h5, _⟩
    simp only [hu, hwd]; omega
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length := by
    filter_upwards [G] with j ⟨z, e, runs, h3, _, h5, h6, _⟩; exact ⟨z, e, runs, h3, h5, h6.symm⟩
  have W0 : Wn p ω h m r.address (.afterJump i) (.afterJump i) := .one ca
  have W1 : Wn p ω h m r.address (.beforeJump i) (.beforeJump i) := .one cb
  have k0L : P2254.K0 p ω h m r.address L := .low ca ca
  have k0H : P2254.K0 p ω h m r.address H := .low cb cb
  have kL : KK p ω h m r.address L := .low ca ca
  have kH : KK p ω h m r.address H := .low cb cb
  have kN : KK p ω h m r.address fun j => (N j : ℤ) := C.congr (C.addc (C.sub kL kH) 2) (bas.mono fun j hj => by omega)
  have kt : ∀ t, RingCut h i r.address t → KK p ω h m r.address fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht =>
    C.congr (C.sub (C.add kH kN) (seen_slice T ht hNj)) (.of_forall fun j => by simp only [hHdef, lw]; ring)
  have ku : KK p ω h m r.address u := kt _ c1
  have kw : KK p ω h m r.address w := kt _ c2
  -- a mark is far from every number without marks
  have far : ∀ t, RingCut h i r.address t → t = .start ∨ t = .stop ∨ ∀ (y : ℕ → ℤ) (e : ℤ), P2254.K0 p ω h m r.address y → e ≠ 0 →
      Clear p.scale fun j => y j + e * (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := by
    intro t ht
    rcases ring_ends E.marks.legal ht with h1 | h1 | ⟨ε, a, b, hr', ht', hneu⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · refine .inr (.inr fun y e hy he => ?_)
      have hleg : Legit p ω h r.address (e, false, i, t) := ⟨⟨_, hr', .inr ⟨_, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using ht'⟩, hneu, .outside E.marks.ready hr' hn⟩
      have num : ∀ᶠ j in atTop, (ringNum (p.finite j ω) (p.scale j) h m false i t : ℤ) = ⌊(N j : ℝ) * mosaicTime m t⌋₊ := by
        filter_upwards [hNj] with j ⟨z, e, runs, h1, h2, h3⟩
        simp only [ringNum, ringLen_chunk hr' h1 h2, h3, Bool.false_eq_true, ite_false]
      have k0 : KK p ω h m r.address y := seen_true rfl hy
      refine .of_not P (E.tm (C.add k0 (Seen.zsmul (kt t ht) e))) fun ⟨c, hc⟩ => mark_far E.marks hy hleg he ⟨c, ?_⟩
      filter_upwards [hc, num] with j h1 h2
      rw [h2]; exact h1
  -- limits
  have lN : ∃ y : ℝ, 0 < y ∧ Tendsto (fun j => ((N j : ℤ) : ℝ) / p.scale j) atTop (𝓝 y) := by
    rcases lows_clear (s := s) E.gen hn W0 W1 with h1 | ⟨y, hy, h1⟩
    · obtain ⟨j, h1, h2⟩ := (h1.and bas).exists
      change L j - H j ≤ 0 at h1; omega
    · refine ⟨y, hy, ?_⟩
      have h2 := h1.add ((tendsto_const_nhds (x := (2:ℝ))).div_atTop P)
      rw [add_zero] at h2
      refine h2.congr' (bas.mono fun j hj => ?_)
      have : (N j : ℤ) = L j - H j + 2 := by omega
      change ((L j - H j : ℤ) : ℝ) / _ + 2 / _ = ((N j : ℤ) : ℝ) / _
      rw [this]; push_cast; ring
  obtain ⟨y, hy, lN⟩ := lN
  have lt : ∀ t, 0 ≤ mosaicTime m t → Tendsto (fun j => ((⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) : ℝ) / p.scale j) atTop (𝓝 (y * mosaicTime m t)) := fun t h0 => by
    have := P1311.floor_limit P ((lN.mul_const (mosaicTime m t)).congr fun j => by push_cast; ring : Tendsto (fun j => ((N j : ℝ) * mosaicTime m t) / p.scale j) atTop (𝓝 (y * mosaicTime m t)))
    rw [max_eq_left (mul_nonneg hy.le h0)] at this
    exact this.congr fun j => by push_cast; rfl
  have Q : Cutn p.scale (fun j => (N j : ℤ)) u w := ⟨⟨y, _, _, hy, o1, o2, o3, lN, lt _ o1, lt _ (o1.trans o2.le)⟩, bas.mono fun j hj => hj.2.2.2⟩
  -- distances to the least lengths
  have above : ∀ (a : ℤ) (t t'), -2 ≤ a → Wn p ω h m r.address t t' → Clear p.scale fun j => min (lw p ω h m r.address s t t' j - H j) (lw p ω h m r.address s t t' j - L j + a + w j) := fun a t t' ha W => by
    have q1 : Clear p.scale fun j => lw p ω h m r.address s t t' j - H j := lows_clear (s := s) E.gen hn W W1
    rcases far _ c2 with h1 | h1 | h1
    · rw [h1] at o2; change _ < (0:ℝ) at o2; linarith
    · refine q1.congr (bas.mono fun j hj => ?_)
      have : w j = N j := by simp [hwd, h1, mosaicTime]
      omega
    · exact q1.min P ((h1 (fun j => lw p ω h m r.address s t t' j - L j + a) 1 (((Seen.low W.fst W.lst).sub k0L).addc a) one_ne_zero).congr (.of_forall fun j => by rw [one_mul]))
  have below : ∀ (a : ℤ) (t t'), 1 ≤ a → Wn p ω h m r.address t t' → Clear p.scale fun j => min (L j - lw p ω h m r.address s t t' j) (L j + a - lw p ω h m r.address s t t' j - u j) := fun a t t' ha W => by
    have q1 : Clear p.scale fun j => L j - lw p ω h m r.address s t t' j := lows_clear (s := s) E.gen hn W0 W
    rcases far _ c1 with h1 | h1 | h1
    · refine q1.congr (.of_forall fun j => ?_)
      have : u j = 0 := by simp [hu, h1, mosaicTime]
      omega
    · rw [h1] at o2; change (1:ℝ) < _ at o2; linarith
    · exact q1.min P ((h1 (fun j => L j + a - lw p ω h m r.address s t t' j) (-1) ((k0L.addc a).sub (Seen.low W.fst W.lst)) (by norm_num)).congr (.of_forall fun j => by ring))
  have cT : Clear p.scale fun j => L j + 1 := lw_top E.gen hn s W0 1
  have cH : ∀ a : ℤ, Clear p.scale fun j => L j + a - u j := fun a => by
    obtain ⟨c, hc, h1⟩ := E.gen.pos r.address s _ _ hn W1
    obtain ⟨⟨y, x1, x2, z1, z2, z3, z4, z5, z6, -⟩, -⟩ := Q
    refine (Clear.addc P (c := c + (y - y * x1)) (by nlinarith) ((h1.add (z5.sub z6)).congr fun j => ?_ : Tendsto (fun j => ((H j + (N j - u j) : ℤ) : ℝ) / p.scale j) _ _) (a - 2)).congr
      (bas.mono fun j hj => by omega)
    push_cast; ring
  have QL : QS p ω h m r.address s (fun j => L j - w j + 3) fun j => min (L j + 1) (L j + 3 - u j) := by
    refine ⟨C.addc (C.sub kL kw) 3, C.min (C.addc kL 1) (C.sub (C.addc kL 3) ku), ?_, cT.min P (cH 3), fun t t' W => ?_, fun t t' W => ?_⟩
    · exact ((Q.top P (-2)).min P (Q.len P 0)).congr (.of_forall fun j => by omega)
    · refine (above (-2) t t' le_rfl W).congr (bas.mono fun j hj => ?_)
      omega
    · exact (below 2 t t' (by omega) W).congr (.of_forall fun j => by omega)
  have QR' : QS p ω h m r.address s (fun j => max (L j + 2 - w j) (L j + 3 - N j)) fun j => min (L j + 1) (L j + 2 - u j) := by
    refine ⟨C.max (C.sub (C.addc kL 2) kw) (C.sub (C.addc kL 3) kN), C.min (C.addc kL 1) (C.sub (C.addc kL 2) ku), ?_, cT.min P (cH 2), fun t t' W => ?_, fun t t' W => ?_⟩
    · have cN : Clear p.scale fun j => (N j : ℤ) + -2 := .addc P hy lN _
      exact (((Q.top P (-1)).min P (Q.len P 0)).min P (cN.min P (Q.bot P (-1)))).congr (.of_forall fun j => by omega)
    · exact (above (-1) t t' (by omega) W).congr (bas.mono fun j hj => by omega)
    · exact (below 1 t t' le_rfl W).congr (.of_forall fun j => by omega)
  refine ⟨O, fun s' => ?_⟩
  by_cases e0 : s' = s
  swap
  · refine ⟨1, .inl rfl, .none ?_⟩
    filter_upwards [G] with j ⟨z, e, runs, _, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ k d
    rw [AtS.iff h4]
    exact (outer_ext h7 (by omega) (by omega) h12 h13 h14 h15 k d).1 s' e0
  subst e0
  cases s' with
  | left =>
    refine ⟨-1, .inr rfl, .one (c := fun j => L j + 2 - u j) QL ?_⟩
    filter_upwards [G] with j ⟨z, e, runs, _, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ k d
    rw [AtS.iff h4, (outer_ext h7 (by omega) (by omega) h12 h13 h14 h15 k d).2.1 rfl, ← h8]
  | right =>
    refine ⟨1, .inl rfl, .one (c := fun j => w j - L j - 2) QR' ?_⟩
    filter_upwards [G] with j ⟨z, e, runs, _, h4, _, _, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ k d
    rw [AtS.iff h4, (outer_ext h7 (by omega) (by omega) h12 h13 h14 h15 k d).2.2 rfl, ← h8]

end CriticalFK.P2263
#print axioms CriticalFK.P2263.outer_long

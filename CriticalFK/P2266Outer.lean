import CriticalFK.P2266Strip
import CriticalFK.P2266Mid
import CriticalFK.P2266Far
import CriticalFK.P2181Full

/-! P2266, part 6. The outer side of a slice against the rim of a fresh caller behind bridges (`outer_strip`). All labels which the jump created sit there as one arc with ends which are readings without ring cuts (`Strip`); the slice is the part of them between two marks, and marks are far from such readings
(`mark_far`). So the common slots are none or one long interval (`Mid`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2266
open I01 S08 P799 P965 P1645 P872 P1514 P1647 P1648 P2254
open P1681 (ringNum ringLen ringLen_chunk ring_limits Legit)
open P873 (IsCentral child)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ A : S12.Address} {h i : ℕ} {ε : ℚ} {a b : MosaicTime}

/-- A cut of the slice is not at a reading without ring cuts, inside of the ring. -/
theorem cut_far (M : P1681.Site p ω h m) (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) (hn : Here p ω n) {y : ℝ} {t : MosaicTime} (ht : t = a ∨ t = b) (hj : t.isJumpCut = false)
    (hy : Tendsto (fun j => (ringNum (p.finite j ω) (p.scale j) h m false i t : ℝ) / p.scale j) atTop (𝓝 (y * mosaicTime m t)))
    {X : ℕ → ℤ} (hX : K0 p ω h m n₁ X) {x : ℝ} (hx : Tendsto (fun j => (X j : ℝ) / p.scale j) atTop (𝓝 x)) (h0 : 0 < x) (h1 : x < y) : x ≠ y * mosaicTime m t := by
  intro e
  rcases ends_of hj with rfl | rfl | hN
  · rw [show mosaicTime m .start = 0 from rfl, mul_zero] at e; exact h0.ne' e
  · rw [show mosaicTime m .stop = 1 from rfl, mul_one] at e; exact h1.ne e
  · have hl : Legit p ω h n (1, false, i, t) := ⟨⟨_, hi, .inr ⟨n, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hN, .outside M.ready hi hn⟩
    exact mark_far M hX hl hx (e ▸ hy)

/-- The labels which the jump creates on the side of the ring. -/
abbrev Born (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) (s : F14.Side) (j : ℕ) : List (ℕ × ℕ) :=
  newLabels (p.finite j ω) (p.scale j) h m n (.beforeJump i) (.afterJump i) s

/-- The direction of the numbers along the rim. -/
def way (s : F14.Side) : ℤ := if s = .left then 1 else -1

/-- The numbers of the slice. -/
theorem outer_num (E : Env p ω h m) (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ runs, e.step = .face s runs) :
    ∀ᶠ j in atTop, ringNum (p.finite j ω) (p.scale j) h m false i a ≤ ringNum (p.finite j ω) (p.scale j) h m false i b ∧ ∀ v d,
      (Has (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) v d ↔ ∃ d0, Has (Born p ω h m n i s j) v d0 ∧ 0 ≤ d ∧
        d < ringNum (p.finite j ω) (p.scale j) h m false i b - ringNum (p.finite j ω) (p.scale j) h m false i a ∧
        d = if s = .left then d0 + 1 - ringNum (p.finite j ω) (p.scale j) h m false i a else ringNum (p.finite j ω) (p.scale j) h m false i b - 1 - d0) ∧
      ∀ d0, Has (Born p ω h m n i s j) v d0 → 0 ≤ d0 ∧ d0 + 2 ≤ ringLen (p.finite j ω) (p.scale j) h m i := by
  have hr : P865.isRing (.chunk n ε a b) = true := rfl
  filter_upwards [ring_state E hi hr, E.set.legal.at hi, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
  obtain ⟨runs', h10⟩ := h9 z e h3
  cases h7.symm.trans h10
  have hS : Born p ω h m n i s j = (sideLabels e.after.frame s).filter fun a => a.1 ∉ z.disk.boundary := newLabels_eq h3.1 h5
  have key := fun v d => slice_num hi hr hv h1 h2 h3 h7 (by omega) (valid_state h1 h2 h5) h4 hS (N := runs.length) rfl rfl rfl v d
  have e1 : ∀ t, ringNum (p.finite j ω) (p.scale j) h m false i t = ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ := fun t => by
    simp only [ringNum, ringLen_chunk hi h3 h7, Bool.false_eq_true, ite_false]
  rw [e1, e1, ringLen_chunk hi h3 h7]
  exact ⟨(key 0 0).1, fun v d => (key v d).2.2⟩

/-- The slice has a last number. -/
theorem outer_last (E : Env p ω h m) (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) : ∀ᶠ j in atTop,
    2 ≤ ringNum (p.finite j ω) (p.scale j) h m false i b - ringNum (p.finite j ω) (p.scale j) h m false i a →
      ∃ v, (v, ringNum (p.finite j ω) (p.scale j) h m false i b - ringNum (p.finite j ω) (p.scale j) h m false i a - 1) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0) := by
  have hr : P865.isRing (.chunk n ε a b) = true := rfl
  filter_upwards [ring_state E hi hr, E.set.legal.at hi] with j ⟨c, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv
  obtain ⟨-, -, -, -, f5, -⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) (valid_state h1 h2 h5) h4
  have e1 : ringNum (p.finite j ω) (p.scale j) h m false i b - ringNum (p.finite j ω) (p.scale j) h m false i a =
      ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).1⌋₊ := by
    simp only [ringNum, ringLen_chunk hi h3 h7, Bool.false_eq_true, ite_false]; rfl
  rw [e1]
  generalize ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).2⌋₊ - ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).1⌋₊ = D at f5 ⊢
  intro hD
  obtain ⟨q, v, u, -, q2, -, q4⟩ := (f5 (((D - 1 : ℕ) : ℤ) + low0 s runs.length ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).1⌋₊ ⌊(runs.length : ℝ) * (cuts m (.chunk n ε a b)).2⌋₊ - 1) (D - 1 : ℕ)).2
    ⟨by omega, by omega, by ring⟩
  obtain rfl : u = D - 1 := by exact_mod_cast q2
  exact ⟨v, q4⟩

/-- **The outer side of a slice and one arc.** -/
theorem outer_strip (E : Gen p ω h m) (M : P1681.Site p ω h m) (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) (hn : Here p ω n) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ runs, e.step = .face s runs) (A' : Strip p ω h m (Born p ω h m n i s) (way s) n₁ A)
    {G : ℕ → List (ℕ × ℕ)} (hG : ∀ᶠ j in atTop, G j = (rimB (p.finite j ω) A).zipIdx) :
    Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) G) := by
  have hP : Tendsto p.scale atTop atTop := E.site.ready.base.scale
  have C := cls0 E n₁
  have hc : P1681.Cuts (.chunk n ε a b) := .inr ⟨n, ε, a, b, rfl⟩
  obtain ⟨hF, L, hL, hlen⟩ := P2181.slice_full E.env M.slice hi hc (k := 0) (by omega)
  obtain ⟨y, hy, hy1, hy2⟩ := ring_limits M.ready M.slice M.legal hi hc
  obtain ⟨j₀, h0⟩ := (E.env.set.legal.at hi).exists
  obtain ⟨-, -, ja, jb, tb, tab⟩ := P2135.chunk_cuts h0
  have ta : 0 ≤ mosaicTime m a := (cuts_nonneg (.inl rfl) h0).1
  have num := outer_num E.env hi hs
  have la := hy2 false a ta (tab.le.trans tb)
  have lb := hy2 false b (ta.trans tab.le) tb
  have sorted : ∀ᶠ j in atTop, (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)).Pairwise fun a b => a.2 < b.2 := by
    obtain ⟨_, _, _, _, _, h, _⟩ := P2181.slice_runs E.env hi rfl (k := 0) (by omega) 0 0
    exact h
  set F : ℕ → List (ℕ × ℕ) := fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0) with hFdef
  set ma : ℕ → ℕ := fun j => ringNum (p.finite j ω) (p.scale j) h m false i a with hma
  set mb : ℕ → ℕ := fun j => ringNum (p.finite j ω) (p.scale j) h m false i b with hmb
  have la : Tendsto (fun j => (((ma j : ℕ) : ℤ) : ℝ) / p.scale j) atTop (𝓝 (y * mosaicTime m a)) := by simpa using la
  have lb : Tendsto (fun j => (((mb j : ℕ) : ℤ) : ℝ) / p.scale j) atTop (𝓝 (y * mosaicTime m b)) := by simpa using lb
  have hD : Tendsto (fun j => (((mb j : ℤ) - ma j : ℤ) : ℝ) / p.scale j) atTop (𝓝 (y * mosaicTime m b - y * mosaicTime m a)) := (lb.sub la).congr fun j => by push_cast; ring
  have ab : y * mosaicTime m a < y * mosaicTime m b := mul_lt_mul_of_pos_left tab hy
  have a0 : 0 ≤ y * mosaicTime m a := mul_nonneg hy.le ta
  have b1 : y * mosaicTime m b ≤ y := by nlinarith
  have hN : Tendsto (fun j => (((ringLen (p.finite j ω) (p.scale j) h m i : ℕ) : ℤ) : ℝ) / p.scale j) atTop (𝓝 y) := by simpa using hy1
  -- the length of the slice
  have hlen' : Tendsto (fun j => (((F j).length : ℤ) : ℝ) / p.scale j) atTop (𝓝 L) := by simpa using hlen
  obtain ⟨lo, hi', K, Q, hK, ev⟩ := A'
  have eL : L = y * mosaicTime m b - y * mosaicTime m a := by
    have big := lt_of_lim hP (x := fun _ => 3) (by simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop hP) hlen' hL
    have big' := lt_of_lim hP (x := fun _ => 3) (by simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop hP) hD (by linarith)
    refine le_antisymm (le_of_lim hP hlen' hD (Eventually.frequently ?_)) (le_of_lim hP (x := fun j => ((mb j : ℤ) - ma j) - 1) ?_ hlen' (Eventually.frequently ?_))
    · filter_upwards [big, hF.2, num] with j g1 g2 ⟨_, g3⟩
      obtain ⟨v, hv⟩ := g2.1 ((F j).length - 1) (by omega) (by omega)
      obtain ⟨d0, -, -, g4, -⟩ := ((g3 v ((F j).length - 1 : ℕ)).1).1 ⟨_, rfl, hv⟩
      change _ < (mb j : ℤ) - ma j at g4
      omega
    · have := hD.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP)
      rw [sub_zero] at this
      exact this.congr fun j => by push_cast; ring
    · filter_upwards [big', hF.2, outer_last E.env hi] with j g1 g2 g3
      change 2 ≤ mb j - ma j → ∃ v, (v, mb j - ma j - 1) ∈ F j at g3
      obtain ⟨v, hv⟩ := g3 (by omega)
      have := g2.2 _ _ hv
      omega
  obtain ⟨l, hl⟩ := (E.tame _ _ Q.klo).limit hP
  obtain ⟨r, hr⟩ := (E.tame _ _ Q.khi).limit hP
  obtain ⟨k, hk⟩ := (E.tame _ _ hK).limit hP
  have hlr : (∀ᶠ j in atTop, hi' j ≤ lo j) ∨ l < r := by
    rcases Q.len with h1 | ⟨c, hc, h1⟩
    · exact .inl (h1.mono fun j hj => by dsimp only at hj; omega)
    · have := tendsto_nhds_unique h1 ((hr.sub hl).congr fun j => by push_cast; ring)
      exact .inr (by linarith)
  have hone : Tendsto (fun j => ((1 : ℤ) : ℝ) / p.scale j) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hP
  have fin : ∀ (K' : ℕ → ℤ) (κ : ℝ), Tendsto (fun j => (K' j : ℝ) / p.scale j) atTop (𝓝 κ) →
      (∀ᶠ j in atTop, ∀ c d0 : ℤ, d0 = K j + way s * c → ∀ d : ℤ, (d = if s = .left then d0 + 1 - ma j else mb j - 1 - d0) ↔ d = c + K' j) →
      (l < r → l + κ ≠ L) → (l < r → r + κ ≠ 0) → Facts p.scale F G (Turn p.scale F G) := by
    intro K' κ h1 h2 h3 h4
    refine Mid.facts (lo := lo) (hi := hi') (K := K') (D := fun j => (mb j : ℤ) - ma j) (l := l) (r := r) (κ := κ) (L := L) ⟨hl, hr, h1, eL ▸ hD, hlen, ?_, ?_, ?_⟩ hP hF hL hlr h3 h4
    · filter_upwards [hG, ev, num, h2] with j g ⟨c, c1, c2, c3, c4⟩ ⟨_, g2⟩ g3 d q
      rw [g, hit_rel, rimB_eq c1, rel_nat]
      constructor
      · rintro ⟨v, v1, v2⟩
        obtain ⟨d0, w1, w2, w3, w4⟩ := ((g2 v d).1).1 v2
        obtain ⟨u1, u2, u3⟩ := (c4 q d0).1 (rel_nat.2 ⟨v, v1, w1⟩)
        exact ⟨u1, u2, (g3 _ _ u3 _).1 w4, w3⟩
      · rintro ⟨u1, u2, u3, u4⟩
        obtain ⟨v, v1, v2⟩ := rel_nat.1 ((c4 q _).2 ⟨u1, u2, rfl⟩)
        exact ⟨v, v1, ((g2 v d).1).2 ⟨_, v2, Int.natCast_nonneg _, u4, (g3 _ _ rfl _).2 u3⟩⟩
    · filter_upwards [hG, ev, Q.lo0, Q.hiN] with j g ⟨c, c1, _⟩ g1 g2
      refine ⟨g1, g2.trans ?_⟩
      rw [g, List.length_zipIdx, rimB_eq c1, rimLen_eq c1, P656.boundary_length]
    · filter_upwards [sorted] with j g x hx x' hx' e
      exact List.inj_on_of_nodup_map (by rw [List.Nodup, List.pairwise_map]; exact g.imp fun h => h.ne) hx hx' e
  -- numbers of the arc at its two ends
  have ends : l < r → (∀ᶠ j in atTop, (0 ≤ K j + way s * lo j ∧ K j + way s * lo j + 2 ≤ ringLen (p.finite j ω) (p.scale j) h m i) ∧
      0 ≤ K j + way s * (hi' j - 1) ∧ K j + way s * (hi' j - 1) + 2 ≤ ringLen (p.finite j ω) (p.scale j) h m i) := fun h1 => by
    filter_upwards [lt_of_lim hP hl hr h1, ev, num] with j g1 ⟨c, c1, c2, c3, c4⟩ ⟨_, g2⟩
    have bd : ∀ q d0, Rel c.disk.boundary (Born p ω h m n i s j) q d0 → 0 ≤ d0 ∧ d0 + 2 ≤ ringLen (p.finite j ω) (p.scale j) h m i := fun q d0 ⟨_, v, e, _, h2, _, h3⟩ =>
      (g2 v d0).2 d0 ⟨e, h2, h3⟩
    exact ⟨bd _ _ ((c4 (lo j) _).2 ⟨le_rfl, g1, rfl⟩), bd _ _ ((c4 (hi' j - 1) _).2 ⟨by omega, by omega, rfl⟩)⟩
  have zero : Tendsto (fun j => (((0 : ℤ)) : ℝ) / p.scale j) atTop (𝓝 0) := by simp
  cases s with
  | left =>
    have e1 : way .left = 1 := rfl
    have x1 : Tendsto (fun j => ((K j + lo j : ℤ) : ℝ) / p.scale j) atTop (𝓝 (k + l)) := (hk.add hl).congr fun j => by push_cast; ring
    have x2 : Tendsto (fun j => ((K j + hi' j : ℤ) : ℝ) / p.scale j) atTop (𝓝 (k + r)) := (hk.add hr).congr fun j => by push_cast; ring
    have bds : l < r → 0 ≤ k + l ∧ k + r ≤ y := fun h1 => by
      have := ends h1; rw [e1] at this
      exact ⟨le_of_lim hP zero x1 (this.mono fun j hj => by omega).frequently, le_of_lim hP x2 hN (this.mono fun j hj => by omega).frequently⟩
    refine fin (fun j => K j + 1 - ma j) (k - y * mosaicTime m a) (by simpa only [add_zero] using ((hk.add hone).sub la).congr (f₂ := fun j => ((K j + 1 - ma j : ℤ) : ℝ) / p.scale j) fun j => by push_cast; ring) ?_ (fun h1 h2 => ?_) fun h1 h2 => ?_
    · filter_upwards [] with j c d0 h0 d
      rw [ite_eq_left rfl, h0, e1]; constructor <;> intro h <;> omega
    · obtain ⟨c1, c2⟩ := bds h1
      exact cut_far M hi hn (.inr rfl) jb (by simpa using lb) (C.add hK Q.klo) x1 (by linarith) (by linarith) (by linarith)
    · obtain ⟨c1, c2⟩ := bds h1
      exact cut_far M hi hn (.inl rfl) ja (by simpa using la) (C.add hK Q.khi) x2 (by linarith) (by linarith) (by linarith)
  | right =>
    have e1 : way .right = -1 := rfl
    have x1 : Tendsto (fun j => ((K j - lo j : ℤ) : ℝ) / p.scale j) atTop (𝓝 (k - l)) := (hk.sub hl).congr fun j => by push_cast; ring
    have x2 : Tendsto (fun j => ((K j - hi' j : ℤ) : ℝ) / p.scale j) atTop (𝓝 (k - r)) := (hk.sub hr).congr fun j => by push_cast; ring
    have x3 : Tendsto (fun j => ((K j - hi' j + 1 : ℤ) : ℝ) / p.scale j) atTop (𝓝 (k - r)) := by
      have := x2.add hone
      rw [add_zero] at this
      exact this.congr fun j => by push_cast; ring
    have bds : l < r → 0 ≤ k - r ∧ k - l ≤ y := fun h1 => by
      have := ends h1; rw [e1] at this
      exact ⟨le_of_lim hP zero x3 (this.mono fun j hj => by omega).frequently, le_of_lim hP x1 hN (this.mono fun j hj => by omega).frequently⟩
    refine fin (fun j => mb j - 1 - K j) (y * mosaicTime m b - k) (by simpa only [sub_zero] using ((lb.sub hone).sub hk).congr (f₂ := fun j => ((mb j - 1 - K j : ℤ) : ℝ) / p.scale j) fun j => by push_cast; ring) ?_ (fun h1 h2 => ?_) fun h1 h2 => ?_
    · filter_upwards [] with j c d0 h0 d
      rw [ite_eq_right (by simp), h0, e1]; constructor <;> intro h <;> omega
    · obtain ⟨c1, c2⟩ := bds h1
      exact cut_far M hi hn (.inl rfl) ja (by simpa using la) (C.sub hK Q.klo) x1 (by linarith) (by linarith) (by linarith)
    · obtain ⟨c1, c2⟩ := bds h1
      exact cut_far M hi hn (.inr rfl) jb (by simpa using lb) (C.sub hK Q.khi) x2 (by linarith) (by linarith) (by linarith)

end CriticalFK.P2266

import CriticalFK.P2263Chain
import CriticalFK.P1648Source

/-! P2263, part 5: the labels which a slice of a ring creates on a rim: the blue and the red side of the central ring, and the inner side of a designated ring. They are arcs with ends at
the root or at a mark; an arc which passes the root is read up to the place N. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2263
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647
open P2254 (Clear Wn lw)
open P873 (IsCentral)
open P1681 (Piece Legit ringNum ringLen ring_limits ringNum_chunk ringLen_chunk ringNum_central ringLen_central Reach)
open P1648 (rimB rimB_eq disk_inj arc_mem arc_mem_back inner_mono central_ev central_read face_read ring_side ring_times ringTimes ring_state fwd_rel back_rel)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- The two cuts of a slice are different times. -/
theorem cut_order (S : P1681.Site p ω h m) {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) {a b : MosaicTime} (hc : r = .central a b ∨ ∃ n ε, r = .chunk n ε a b) :
    0 ≤ mosaicTime m a ∧ mosaicTime m a < mosaicTime m b ∧ mosaicTime m b ≤ 1 := by
  obtain ⟨j, hj⟩ := S.adm.exists
  have h1 := hj.2.2.2.2.1
  have h3 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).instruction (p.scale j) m i ∈ (finiteMosaic (p.finite j ω) (p.scale j) h m).schedule := by
    refine List.mem_map.2 ⟨(_, i), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩
    simp [finiteMosaicPieces, List.getElem?_zipIdx, hi]
  have h4 := h1 _ h3
  unfold MosaicPiece.instruction at h4
  rw [P562.readMosaicPiece_request] at h4
  rcases hc with rfl | ⟨n, ε, rfl⟩ <;> exact h4

theorem ring_order (S : P1681.Site p ω h m) {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    0 ≤ mosaicTime m (ringTimes r).1 ∧ mosaicTime m (ringTimes r).1 < mosaicTime m (ringTimes r).2 ∧ mosaicTime m (ringTimes r).2 ≤ 1 := by
  cases r <;> simp only [isRing, Bool.false_eq_true] at hr
  · simp [ringTimes, mosaicTime]
  · exact cut_order S hi (.inr ⟨_, _, rfl⟩)

/-- Two cuts u < w of a ring of length N, of the order of the scale. -/
structure Cutn (P : ℕ → ℝ) (N u w : ℕ → ℤ) : Prop where
  lims : ∃ y a b : ℝ, 0 < y ∧ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ Tendsto (fun j => (N j : ℝ) / P j) atTop (𝓝 y) ∧ Tendsto (fun j => (u j : ℝ) / P j) atTop (𝓝 (y * a)) ∧
    Tendsto (fun j => (w j : ℝ) / P j) atTop (𝓝 (y * b))
  le : ∀ᶠ j in atTop, 0 ≤ u j ∧ u j ≤ w j ∧ w j ≤ N j

section cutn
variable {P : ℕ → ℝ} {N u w : ℕ → ℤ} (Q : Cutn P N u w)
include Q

theorem Cutn.flip : Cutn P N (fun j => N j - w j) fun j => N j - u j := by
  obtain ⟨⟨y, a, b, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := Q
  refine ⟨⟨y, 1 - b, 1 - a, h1, by linarith, by linarith, by linarith, h5, ?_, ?_⟩, h8.mono fun j hj => by omega⟩
  · exact ((h5.sub h7).congr fun j => by push_cast; ring).trans (by rw [show y * (1 - b) = y - y * b by ring])
  · exact ((h5.sub h6).congr fun j => by push_cast; ring).trans (by rw [show y * (1 - a) = y - y * a by ring])

theorem Cutn.len (hP : Tendsto P atTop atTop) (c : ℤ) : Clear P fun j => w j - u j + c := by
  obtain ⟨⟨y, a, b, h1, h2, h3, h4, h5, h6, h7⟩, -⟩ := Q
  exact .addc hP (c := y * b - y * a) (by nlinarith) ((h7.sub h6).congr fun j => by push_cast; ring) c

theorem Cutn.top (hP : Tendsto P atTop atTop) (c : ℤ) : Clear P fun j => w j + c := by
  obtain ⟨⟨y, a, b, h1, h2, h3, h4, h5, h6, h7⟩, -⟩ := Q
  exact .addc hP (by nlinarith) h7 c

theorem Cutn.bot (hP : Tendsto P atTop atTop) (c : ℤ) : Clear P fun j => N j - u j + c := by
  obtain ⟨⟨y, a, b, h1, h2, h3, h4, h5, h6, h7⟩, -⟩ := Q
  exact .addc hP (c := y - y * a) (by nlinarith) ((h5.sub h6).congr fun j => by push_cast; ring) c

theorem Cutn.congr {N' u' w' : ℕ → ℤ} (e : ∀ᶠ j in atTop, N j = N' j ∧ u j = u' j ∧ w j = w' j) : Cutn P N' u' w' := by
  obtain ⟨⟨y, a, b, h1, h2, h3, h4, h5, h6, h7⟩, h8⟩ := Q
  exact ⟨⟨y, a, b, h1, h2, h3, h4, h5.congr' (e.mono fun j hj => by rw [hj.1]), h6.congr' (e.mono fun j hj => by rw [hj.2.1]), h7.congr' (e.mono fun j hj => by rw [hj.2.2])⟩,
    by filter_upwards [e, h8] with j a b; omega⟩
end cutn

theorem Ab.congr {A A' : ℕ → ℤ} (H : Ab p ω h m n A) (e : ∀ᶠ j in atTop, A j = A' j) : Ab p ω h m n A' := by
  obtain ⟨h1, A₀, k, l, h2, h3, h4⟩ := H
  exact ⟨h1.congr e, A₀, k, l, h2, h3, by filter_upwards [e, h4] with j a b; rw [← a, b]⟩

/-- The end of a slice on a rim: the root or a mark. -/
theorem ab_num {y : ℕ → ℤ} (hk : KK p ω h m n y) (H : (∀ᶠ j in atTop, y j = 0) ∨ (∀ᶠ j in atTop, y j = rimLen (p.finite j ω) n) ∨
    ∃ b i t, Legit p ω h n (1, b, i, t) ∧ ∀ᶠ j in atTop, y j = ringNum (p.finite j ω) (p.scale j) h m b i t) : Ab p ω h m n y := by
  have z : Fixed fun _ : ℕ => (0 : ℤ) := ⟨0, .of_forall fun _ => rfl⟩
  refine ⟨hk, fun _ => 0, ?_⟩
  rcases H with H | H | ⟨b, i, t, h1, H⟩
  · exact ⟨0, [], .inl z, by simp, H.mono fun j hj => by simp [hj, nums, P1681.numSum]⟩
  · exact ⟨1, [], .inl z, by simp, H.mono fun j hj => by simp [hj, nums, P1681.numSum]⟩
  · exact ⟨0, [(1, b, i, t)], .inl z, by simpa using h1, H.mono fun j hj => by simp [hj, nums, P1681.numSum]⟩

section rims
variable (E : Sure p ω h m)
include E

/-- An arc which is read forwards. -/
theorem rim_fwd {u w : ℕ → ℤ} (Q : Cutn p.scale (fun j => rimLen (p.finite j ω) n) u w) (hu : Ab p ω h m n u) (hw : Ab p ω h m n w) (R : RimOK p ω h m S n)
    (e : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → ∀ k d, Rel c.disk.boundary (S j) k d ↔ u j ≤ k ∧ k < w j ∧ d = -(u j) + 1 * k) : Rimmed p ω h m S n := by
  have P := E.gen.scale
  refine ⟨R, 1, .inl rfl, _, .one (lo := u) (hi := w) (c := fun j => - u j) ⟨hu, hw, Q.le.mono fun j hj => hj.1, Q.le.mono fun j hj => by omega,
    (Q.len P 0).congr (.of_forall fun j => by ring), (Q.top P 0).congr (.of_forall fun j => by ring), (Q.bot P 0).congr (.of_forall fun j => by ring)⟩ (.of_forall fun _ _ _ => Iff.rfl), ?_⟩
  filter_upwards [e, Q.le] with j h1 h2 c hc k d
  rw [h1 c hc]; omega

/-- An arc which is read backwards from the root. -/
theorem rim_back {u w : ℕ → ℤ} (Q : Cutn p.scale (fun j => rimLen (p.finite j ω) n) u w) (hu : Ab p ω h m n u) (hw : Ab p ω h m n w) (R : RimOK p ω h m S n)
    (e : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → ∀ k d, Rel c.disk.boundary (S j) k d ↔
      (rimLen (p.finite j ω) n - w j + 1 ≤ k ∧ k < min (rimLen (p.finite j ω) n) (rimLen (p.finite j ω) n - u j + 1) ∧ d = rimLen (p.finite j ω) n - u j + -1 * k) ∨
      (max 0 (u j) ≤ k ∧ k < min 1 (w j) ∧ d = 0 + -1 * k)) : Rimmed p ω h m S n := by
  have P := E.gen.scale
  have hn := R.here
  have neg : ∀ {A : ℕ → ℤ}, Ab p ω h m n A → Ab p ω h m n fun j => rimLen (p.finite j ω) n - A j + 1 := fun hA =>
    ((neg_ab E hn hA 1).shift E hn 0 1).congr (.of_forall fun j => by ring)
  refine ⟨R, -1, .inr rfl, _, .one (lo := fun j => rimLen (p.finite j ω) n - w j + 1) (hi := fun j => rimLen (p.finite j ω) n - u j + 1) (c := fun j => rimLen (p.finite j ω) n - u j)
    ⟨neg hw, neg hu, Q.le.mono fun j hj => by omega, Q.le.mono fun j hj => by omega,
    (Q.len P 0).congr (.of_forall fun j => by ring), Q.bot P 1, (Q.top P (-1)).congr (.of_forall fun j => by ring)⟩ (.of_forall fun _ _ _ => Iff.rfl), ?_⟩
  filter_upwards [e, Q.le] with j h1 h2 c hc k d
  rw [h1 c hc]; omega

section central
variable {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b))
include hi

/-- **The blue side of a slice of the central ring.** -/
theorem blue_long : Rimmed p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) [] := by
  have hm := List.mem_of_getElem? hi
  have T := E.gen.env.set
  obtain ⟨o1, o2, o3⟩ := cut_order E.marks hi (.inl rfl)
  obtain ⟨y, hy, l1, l2⟩ := ring_limits E.marks.ready E.marks.slice E.marks.legal hi (.inl ⟨a, b, rfl⟩)
  have num : ∀ j t, ringNum (p.finite j ω) (p.scale j) h m false i t = ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ := fun j t => by
    simp only [ringNum, ringLen_central hi, Bool.false_eq_true, ite_false]
  have rd : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) [] = some c ∧ c.disk.boundary.Nodup ∧ c.disk.boundary.length = palmBlue (p.finite j ω) ∧
      ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ < ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ∧
      ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ palmBlue (p.finite j ω) ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0) = (arc c.disk.boundary id ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊
        ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊).zipIdx := by
    filter_upwards [central_ev E.gen.env hi, T.legal.at hi] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv
    obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
    exact ⟨c, h1, P656.boundary_nodup _ (disk_inj h1 h3), by rw [P656.boundary_length, h2, (P874.central_split _ hp).2.1], k1, k2, by rw [h2]; exact k3⟩
  have ab : ∀ t, t = a ∨ t = b → Ab p ω h m [] fun j => (⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht => by
    refine ab_num (seen_blue T hm ht) ?_
    rcases central_ends E.marks.legal hm ht with rfl | rfl | hn
    · exact .inl (.of_forall fun j => by simp [mosaicTime])
    · exact .inr (.inl ((palm_blue T.ready).mono fun j hj => by simp [mosaicTime, hj.1]))
    · exact .inr (.inr ⟨false, i, t, ⟨⟨_, hi, .inl ⟨a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hn, (Reach.root hi).1⟩, .of_forall fun j => by rw [num]⟩)
  have Q : Cutn p.scale (fun j => rimLen (p.finite j ω) []) (fun j => (⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ : ℤ)) fun j => (⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ : ℤ) := by
    refine ⟨⟨y, _, _, hy, o1, o2, o3, l1.congr' ((palm_blue T.ready).mono fun j hj => by dsimp only; rw [ringLen_central hi, hj.1]; rfl),
      (l2 false a o1 (by linarith)).congr fun j => by rw [num]; rfl, (l2 false b (by linarith) o3).congr fun j => by rw [num]; rfl⟩, ?_⟩
    filter_upwards [rd, palm_blue T.ready] with j ⟨c, _, _, _, k1, k2, _⟩ hj
    rw [hj.1]; omega
  refine rim_fwd E Q (ab a (.inl rfl)) (ab b (.inr rfl)) (P1648.blue_rim E.gen.env hi).1 ?_
  filter_upwards [rd] with j ⟨c, h1, h2, h3, h4, h5, h6⟩ c' h7 k d
  cases h1.symm.trans h7
  exact fwd_rel h2 (h3 ▸ h5) h6 k d

/-- **The red side of a slice of the central ring.** -/
theorem red_long : Rimmed p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) [0] := by
  have hm := List.mem_of_getElem? hi
  have T := E.gen.env.set
  have C := E.kk (n := [0])
  obtain ⟨o1, o2, o3⟩ := cut_order E.marks hi (.inl rfl)
  obtain ⟨y, hy, l1, l2⟩ := ring_limits E.marks.ready E.marks.slice E.marks.legal hi (.inl ⟨a, b, rfl⟩)
  have num : ∀ j t, ringNum (p.finite j ω) (p.scale j) h m true i t = innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ :=
    fun j t => ringNum_central hi
  have rd : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) [0] = some c ∧ c.disk.boundary.Nodup ∧ c.disk.boundary.length = palmRed (p.finite j ω) ∧
      innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ ≤ innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ∧
      innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ palmRed (p.finite j ω) ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc c.disk.boundary (fun r => (palmRed (p.finite j ω) - r) % palmRed (p.finite j ω))
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊)
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊)).zipIdx := by
    filter_upwards [central_ev E.gen.env hi, T.legal.at hi, palm_blue T.ready] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv hb
    obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
    exact ⟨c', h4, P656.boundary_nodup _ (disk_inj h4 h6), by rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1], inner_mono _ k1.le, (inner_mono _ k2).trans hb.2.2.le,
      by rw [h5]; exact k3⟩
  have hN : KK p ω h m [0] fun j => (palmRed (p.finite j ω) : ℤ) := (seen_rim T (here_root T.ready).2).congr ((palm_blue T.ready).mono fun j hj => hj.2.1)
  have ab : ∀ t, t = a ∨ t = b → Ab p ω h m [0] fun j => (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht => by
    refine ab_num (C.congr (C.sub hN (seen_red T hm ht)) (.of_forall fun j => by ring)) ?_
    rcases central_ends E.marks.legal hm ht with rfl | rfl | hn
    · exact .inl (.of_forall fun j => by simp [mosaicTime, innerBefore])
    · exact .inr (.inl ((palm_blue T.ready).mono fun j hj => by simp [mosaicTime, hj.2.1, hj.2.2]))
    · exact .inr (.inr ⟨true, i, t, ⟨⟨_, hi, .inl ⟨a, b, rfl⟩, by simpa [MosaicRequest.times] using ht⟩, hn, (Reach.root hi).2⟩, .of_forall fun j => by rw [num]⟩)
  have Q : Cutn p.scale (fun j => rimLen (p.finite j ω) [0]) (fun j => (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊ : ℤ))
      fun j => (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ : ℤ) := by
    refine ⟨⟨y, _, _, hy, o1, o2, o3, ?_, (l2 true a o1 (by linarith)).congr fun j => by rw [num]; rfl, (l2 true b (by linarith) o3).congr fun j => by rw [num]; rfl⟩, ?_⟩
    · have := l2 true .stop (by simp [mosaicTime]) (by simp [mosaicTime])
      rw [show mosaicTime m .stop = 1 from rfl, mul_one] at this
      refine this.congr' ((palm_blue T.ready).mono fun j hj => ?_)
      dsimp only
      rw [num, hj.2.1, show mosaicTime m .stop = 1 from rfl, mul_one, Nat.floor_natCast, hj.2.2]; rfl
    · filter_upwards [rd, palm_blue T.ready] with j ⟨c, _, _, _, k1, k2, _⟩ hj
      rw [hj.2.1]; omega
  refine rim_back E Q (ab a (.inl rfl)) (ab b (.inr rfl)) (P1648.red_rim E.gen.env hi).1 ?_
  filter_upwards [rd, palm_blue T.ready] with j ⟨c, h1, h2, h3, h4, h5, h6⟩ hj c' h7 k d
  cases h1.symm.trans h7
  rw [hj.2.1]
  exact back_rel h2 h3 h5 h6 k d
end central
end rims

end CriticalFK.P2263
#print axioms CriticalFK.P2263.red_long

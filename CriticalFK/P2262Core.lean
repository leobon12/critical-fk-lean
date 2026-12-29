import CriticalFK.P2262Data
import CriticalFK.P2262Point
import CriticalFK.P2152Tree
import CriticalFK.P2251

/-! P2262, part 15: **a slice and a bridge at one good block.** `landing`: the only common slot is the partner of the active slot; it lies on a side of a ring at a number r away from the root, and its edges tend to the point of the jump. `meets`: the limits of the places of common slots are the places of `Land`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 P1548 P2153 P2179
open P2036 (nd)
open P2067 (ringPath)
open P1480 (turnTo)
open P2177 (Site)
open P598 (kid BornAt)
open P1867 (RingRun)
open P2148 (Fine point tt)
open P2181 (Hit Trace Land)
open P2178 (trace)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {b : Block Ω} {V : S12.Address → K13.Visit}

/-- What is used of one good block. -/
structure Scene (y : RawSurfaceData Ω) (b : Block Ω) (V : S12.Address → K13.Visit) : Prop where
  site : Site y b.ω b.u
  legal : P1311.Legal y.primary b.ω b.u b.h
  same : surfaceInput y b.ω = b.r.1.1
  reads : ReadsAll b.r.1.1 b.h b.u b.J b.π
  adm : P2176.Admitted y b
  fine : Fine (surfaceInput y b.ω, b.r.2) V
  tidy : Tidy y b.ω
  labels : Labels y b.ω
  env : P1647.Env y.primary b.ω b.h b.u
  balance : SliceBalance y.primary b.ω
  new : P2261.New y.primary b.ω b.h b.u
  free : Free (surfaceInput y b.ω, b.r.2) V b.u

theorem Scene.scale (S : Scene y b V) : Tendsto y.primary.scale atTop atTop := S.site.fit.sam.fine.base.scale

theorem Scene.read (S : Scene y b V) {p i : ℕ} {P : Part} (hs : b.Spot p i P) : Reads (surfaceInput y b.ω) (mosaicRequests b.h) b.u i P := by
  obtain ⟨l1, h1⟩ := List.getElem?_eq_some_iff.1 hs.1
  obtain ⟨l2, h2⟩ := List.getElem?_eq_some_iff.1 hs.2
  rw [← h1, ← h2, S.same]
  exact (List.forall₂_iff_get.1 S.reads).2 p l1 l2

/-- The slot on which the bridge number jj lands. -/
structure Lands (y : RawSurfaceData Ω) (b : Block Ω) (V : S12.Address → K13.Visit) (jj i k : ℕ) (c : S12.Address) (m : ℕ) (κ : Fin 2) (τ : ℝ≥0) (g : S12.Address) (r : ℝ) (ℓ : ℕ → ℕ) : Prop where
  born : BornAt (surfaceInput y b.ω) c m κ τ
  side : Sides (surfaceInput y b.ω) g (roof (surfaceInput y b.ω) c)
  pos : 0 < r
  lt : r < size (surfaceInput y b.ω) g (roof (surfaceInput y b.ω) c)
  ring : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ n : ℕ, Ring y b.ω j g (roof (surfaceInput y b.ω) c) n (ℓ j) ∧ |(n : ℝ) - r * y.primary.scale j| ≤ ε * y.primary.scale j
  at_ : At y b.ω ℓ (point (surfaceInput y b.ω, b.r.2) V c τ)
  body : body b.r (.bridge c m) = {point (surfaceInput y b.ω, b.r.2) V c τ}
  slot : ∀ᶠ j in atTop, (ℓ j, 0) ∈ b.face y (jj,false,κ.val) j
  hit : ∀ᶠ j in atTop, ∀ l < 2, ∀ d e, Hit (b.face y (i,true,k) j) (b.face y (jj,false,l) j) d e → e = 0 ∧ l = κ.val ∧ (ℓ j, d) ∈ b.face y (i,true,k) j

theorem landing (S : Scene y b V) {s p jj i m : ℕ} {P : Part} {c : S12.Address} (hs : b.Spot s jj (.bridge c m)) (hp : b.Spot p i P) (hc : b.isChunk i = true) {k : ℕ} (hk : k < 2) : ∃ κ τ g r ℓ, Lands y b V jj i k c m κ τ g r ℓ := by
  have hQ := S.read hs
  have hP := S.read hp
  rw [S.same] at hP
  obtain ⟨q, hq, hcut⟩ := P2181.chunk_cuts hP hc
  have hq' : q.isChunk = true := by rcases hcut with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩ <;> rfl
  obtain ⟨A, ε, hr, hb, hn⟩ := hQ
  have F := S.site.fit
  have hε : 0 < ε := P1311.Positive.asks (b := A) (f := false) S.legal.positive (List.mem_of_getElem? hr) rfl
  obtain ⟨κ, τ, I, hB, hsg, hI, ℓ, hℓ⟩ := bridge_slots F S.env hr hb hn
  obtain ⟨g, r, h1, h2, h3, h4⟩ := settled S.tidy hB hsg hI
  have off := P2261.slice_off S.env S.new hq hq' hk hr rfl
  obtain ⟨t0, t1⟩ := P2148.born_alive hB
  -- the point of the jump
  have hturn : P1548.turn (surfaceInput y b.ω) c τ = {point (surfaceInput y b.ω, b.r.2) V c τ} := P2148.turn_point S.fine t0 t1
  have hpiece : P1995.pieceAt y b.h (b.ω,b.u) jj = {point (surfaceInput y b.ω, b.r.2) V c τ} := by
    have hJ : P2067.JumpIs (surfaceInput y b.ω) (mosaicRequests b.h) b.u jj A c m κ τ := ⟨_, _, _, hr, rfl, rfl, hε, hn, hB⟩
    rw [((P2136.at_sample F).2 b.h b.u jj _ hr c hb).1 rfl (fun _ _ => point (surfaceInput y b.ω, b.r.2) V c τ) _ ⟨m, κ, τ, hJ, rfl⟩, ← hturn]
    exact P2152.tip_turn (r := ((surfaceInput y b.ω, b.r.1.2), b.r.2)) S.fine t0 t1
  refine ⟨κ, τ, g, r, ℓ, hB, h1, h2, h3, fun ε hε => ?_, ⟨?_, fun ε hε => ?_⟩, ?_, ?_, ?_⟩
  · filter_upwards [h4 ε hε, hℓ] with j k1 ⟨⟨z, k2, k3⟩, _⟩
    exact k1 z _ k2 k3
  · filter_upwards [hℓ] with j ⟨_, ⟨d, hd⟩, _⟩
    exact ⟨_, mem_image_of_mem _ (mem_iUnion₂.2 ⟨d, hd, P506.sideOrigin_mem_trace _ _⟩)⟩
  · have := near_upper ((P2176.rim_sub S.adm jj κ.val false 0 1).trans hpiece.subset) hε
    filter_upwards [this, hℓ, S.scale.eventually_gt_atTop 0] with j k1 ⟨_, _, k2, _⟩ k3 p ⟨z, hz, hp⟩
    refine k1 p ⟨z, mem_iUnion₂.2 ⟨(ℓ j, 0), ⟨k2, by simp, by simp [k3.le]⟩, hz⟩, hp⟩
  · rw [← hturn, S.same]
    exact P2148.bridge_body (S.same ▸ S.fine.tree) (S.same ▸ hB)
  · filter_upwards [hℓ] with j ⟨_, _, k, _⟩ using k
  · filter_upwards [hℓ, off] with j ⟨_, _, _, z, k1, k2⟩ k3 l hl d e ⟨v, w1, w2⟩
    obtain ⟨e0, h | ⟨h, h'⟩⟩ := k2 l hl _ w2
    · exact absurd (List.mem_map.2 ⟨_, w1, h⟩) (k3 z k1)
    · exact ⟨e0, h, by rw [← show v = ℓ j from h']; exact w1⟩

omit [MeasurableSpace Ω] in
theorem arc_of {v : SurfaceInput} {i : ℕ} {P : Part} (h : Reads v (mosaicRequests b.h) b.u i P) (hc : b.isChunk i = true) : ∃ g f f', ArcOf P g f f' := by
  unfold Block.isChunk at hc
  change ((((mosaicRequests b.h)[i]?).map MosaicRequest.isChunk).getD false) = true at hc
  cases P with
  | sweep a e f => obtain ⟨A, t, t', h1, -⟩ := h; rw [h1] at hc; cases hc
  | rest a e => obtain ⟨A, t, h1, -⟩ := h; rw [h1] at hc; cases hc
  | bridge a n => obtain ⟨A, ε, h1, -⟩ := h; rw [h1] at hc; cases hc
  | slice a n e f => exact ⟨_, e, f, .inl ⟨a, n, rfl, rfl⟩⟩
  | central e f => exact ⟨_, e, f, .inr ⟨rfl, rfl⟩⟩

variable {q : BoundaryPort} {d g : S12.Address} {rev : Bool} {K : ℕ → ℤ} {M : ℕ → ℕ} {κ₀ L φ : ℝ}

/-- Inner places are inside of the exact part. -/
theorem Line.wide (N : Line y b q d g rev K M κ₀ L) (hP : Tendsto y.primary.scale atTop atTop) {η : ℝ} (h0 : 0 < η) (h1 : 4 * η ≤ φ) (h2 : 4 * η ≤ L - φ) :
    ∀ᶠ j in atTop, 0 < y.primary.scale j ∧ |(K j : ℝ) - κ₀ * y.primary.scale j| ≤ η * y.primary.scale j ∧ ∀ n : ℕ, |(n : ℝ) - φ * y.primary.scale j| ≤ 2 * (η * y.primary.scale j) → 2 ≤ n ∧ n + 2 ≤ M j := by
  filter_upwards [P2223.near_of hP N.start h0, P2223.near_of hP N.many h0, hP.eventually_ge_atTop (2 / η), hP.eventually_gt_atTop 0] with j k1 k2 k3 k4
  rw [div_le_iff₀ h0] at k3
  refine ⟨k4, k1, fun n hn => ?_⟩
  have m1 := mul_le_mul_of_nonneg_right h1 k4.le
  have m2 := mul_le_mul_of_nonneg_right h2 k4.le
  rw [abs_le] at hn k2
  constructor
  · have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have : (n : ℝ) + 2 ≤ M j := by linarith
    exact_mod_cast this

theorem Line.spot_in (N : Line y b q d g rev K M κ₀ L) (h0 : 0 < φ) (h1 : φ < L) : 0 < spot rev κ₀ φ ∧ spot rev κ₀ φ < size (surfaceInput y b.ω) g d := by
  have a := N.low
  have b := N.high
  cases rev <;> simp only [P2179.low, P2179.high, spot, Bool.false_eq_true, ite_false, ite_true] at a b ⊢ <;> constructor <;> linarith

/-- The rim around an inner place lies on the ring around its number. -/
theorem Line.rim (N : Line y b q d g rev K M κ₀ L) (hP : Tendsto y.primary.scale atTop atTop) (h0 : 0 < φ) (h1 : φ < L) {x : ST1.Sphere} (hx : ∀ α β, 0 ≤ α → α < φ → φ < β → β < L → x ∈ b.rim y q α β)
    {u w : ℝ} (hu : u < spot rev κ₀ φ) (hw : spot rev κ₀ φ < w) : x ∈ ringRim y b.ω g d u w := by
  obtain ⟨η, e0, e1⟩ := exists_between (show 0 < min (min (φ / 4) ((L - φ) / 4)) (min ((spot rev κ₀ φ - u) / 2) ((w - spot rev κ₀ φ) / 2)) from
    lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  simp only [lt_min_iff] at e1
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e1
  refine P2078.upper_mono ?_ (hx (φ - η) (φ + η) (by linarith) (by linarith) (by linarith) (by linarith))
  filter_upwards [N.wide hP (φ := φ) e0 (by linarith) (by linarith), N.num] with j ⟨k1, k2, k3⟩ k4
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, ⟨a1, a2, a3⟩, hz⟩ := mem_iUnion₂.1 hz
  have m0 : 0 < η * y.primary.scale j := mul_pos e0 k1
  rw [sub_mul] at a2; rw [add_mul] at a3
  obtain ⟨n1, n2⟩ := k3 a.2 (by rw [abs_le]; constructor <;> linarith)
  obtain ⟨ℓ', X, ⟨-, h5⟩, h6, h7⟩ := k4 a.2 n1 n2
  have hX : (X : ℝ) = if rev then (K j : ℝ) - a.2 else K j + a.2 := by
    cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h7 ⊢ <;> exact_mod_cast h7
  have m1 := mul_lt_mul_of_pos_right e3 k1
  have m2 := mul_lt_mul_of_pos_right e4 k1
  rw [abs_le] at k2
  refine mem_iUnion₂.2 ⟨(a.1, X), ⟨by rw [h5 a a1 rfl]; exact h6, ?_, ?_⟩, mem_image_of_mem _ hz⟩
  · change u * _ ≤ (X : ℝ)
    rw [hX]; cases rev <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] at m1 m2 ⊢ <;> linarith [sub_mul κ₀ φ (y.primary.scale j), add_mul κ₀ φ (y.primary.scale j), k2.1, k2.2]
  · change (X : ℝ) ≤ w * _
    rw [hX]; cases rev <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] at m1 m2 ⊢ <;> linarith [sub_mul κ₀ φ (y.primary.scale j), add_mul κ₀ φ (y.primary.scale j), k2.1, k2.2]

/-- A slot of the ring near the number over an inner place stands in the interface near this place. -/
theorem Line.back (N : Line y b q d g rev K M κ₀ L) (hP : Tendsto y.primary.scale atTop atTop) (hl : Labels y b.ω) (h0 : 0 < φ) (h1 : φ < L) {ℓ : ℕ → ℕ}
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ n : ℕ, Ring y b.ω j g d n (ℓ j) ∧ |(n : ℝ) - spot rev κ₀ φ * y.primary.scale j| ≤ ε * y.primary.scale j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ n : ℕ, (ℓ j, n) ∈ b.face y q j ∧ |(n : ℝ) - φ * y.primary.scale j| ≤ ε * y.primary.scale j := by
  obtain ⟨η, e0, e1⟩ := exists_between (show 0 < min (ε / 2) (min (φ / 4) ((L - φ) / 4)) from lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  simp only [lt_min_iff] at e1
  obtain ⟨e1, e2, e3⟩ := e1
  filter_upwards [N.wide hP (φ := φ) e0 (by linarith) (by linarith), N.num, hr η e0, hl.one g d N.side] with j ⟨k1, k2, k3⟩ k4 ⟨n, h5, h6⟩ k7
  have m0 : 0 < η * y.primary.scale j := mul_pos e0 k1
  have m1 := mul_lt_mul_of_pos_right e1 k1
  have m2 := mul_lt_mul_of_pos_right e2 k1
  rw [abs_le] at k2 h6
  have near : |(((if rev then K j - n else n - K j : ℤ)) : ℝ) - φ * y.primary.scale j| ≤ 2 * (η * y.primary.scale j) := by
    cases rev <;> simp only [spot, Bool.false_eq_true, ite_false, ite_true] at h6 ⊢ <;> push_cast <;> rw [abs_le] <;> constructor <;>
      linarith [sub_mul κ₀ φ (y.primary.scale j), add_mul κ₀ φ (y.primary.scale j), h6.1, h6.2, k2.1, k2.2]
  have hpos : 0 ≤ (if rev then K j - n else n - K j : ℤ) := by
    have : (0 : ℝ) ≤ ((if rev then K j - n else n - K j : ℤ) : ℝ) := by linarith [(abs_le.1 near).1]
    exact_mod_cast this
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos
  rw [hm] at near
  push_cast at near
  obtain ⟨n1, n2⟩ := k3 m near
  obtain ⟨ℓ', X, ⟨w1, -⟩, w2, w3⟩ := k4 m n1 n2
  have hm' : (m : ℤ) = _ := hm.symm
  obtain rfl : X = n := by split_ifs at hm' w3 <;> omega
  rw [← k7 _ _ _ w2 h5]
  exact ⟨m, w1, near.trans (by linarith)⟩

end CriticalFK.P2262

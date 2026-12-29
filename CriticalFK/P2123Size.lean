import CriticalFK.P2123Kid
import CriticalFK.P2123Ring
import CriticalFK.P1684Here
import CriticalFK.P1189Key

/-! P2123: the perimeter of the child of a designated jump, read from the scales of the chart. A bridge has its own
coordinate; the perimeter behind a ring is the sum of the outer coordinates of its slices, up to the discrepancies. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2123
open I01 S08 F14 P564 P1192

def cutoffOf : MosaicRequest → ℚ
  | .bridge _ ε | .face _ ε | .chunk _ ε _ _ => ε
  | _ => 1

def stepWeight : Step → ℕ
  | .bridge _ j => j
  | .face _ runs => max runs.length runs.sum

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests}

theorem jump_index {i r} (hr : r.isJump = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    0 < cutoffOf r ∧ ∃ e, (readMosaicPiece x P q m i r).events = [e] ∧ (cutoffOf r : ℝ) * P < stepWeight e.step ∧
      (P865.isRing r = false → ∃ s j, e.step = .bridge s j) ∧ (P865.isRing r = true → ∃ s l, e.step = .face s l) := by
  have key : ∀ a ε f k j e, mosaicJump x a P ε f k = some (j, e) → (ε : ℝ) * P < stepWeight e.step ∧
      (f = false → ∃ s j, e.step = .bridge s j) ∧ (f = true → ∃ s l, e.step = .face s l) := by
    intro a ε f k j e h
    obtain ⟨j', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', h3, h2⟩ := Option.bind_eq_some_iff.mp h2
    cases Option.some.inj h2
    have h4 := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
    rw [h3] at h4
    cases hs : e.step with
    | bridge s j => simp_all [stepWeight]
    | face s l => simp_all [stepWeight]
  have h0 : 0 < cutoffOf r := by
    unfold MosaicPiece.Valid at hv
    rw [P865.request_eq] at hv
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hr
    all_goals exact hv.2.2.2.1
  refine ⟨h0, ?_⟩
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hr
  case bridge a ε =>
    cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨k1, k2, k3⟩ := key _ _ _ _ _ _ hj
      exact ⟨je.2, by simp only [readMosaicPiece, MosaicRequest.address, hj], k1, fun _ => k2 rfl, fun h => by simp [P865.isRing] at h⟩
  case face a ε =>
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨k1, k2, k3⟩ := key _ _ _ _ _ _ hj
      exact ⟨je.2, by simp only [readMosaicPiece, MosaicRequest.address, hj], k1, fun h => by simp [P865.isRing] at h, fun _ => k3 rfl⟩
  case chunk a ε u v =>
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨k1, k2, k3⟩ := key _ _ _ _ _ _ hj
      exact ⟨je.2, by simp only [readMosaicPiece, MosaicRequest.address, hj], k1, fun h => by simp [P865.isRing] at h, fun _ => k3 rfl⟩

/-- What `childCaller` and `beforePoint` read at a designated jump. -/
theorem jump_all (hx : c.Realized x P m) {t r} (ht : requestAt c t = some r) (hr : r.isJump = true) :
    ∃ e z d, childCaller c t x P m = some (detachedCaller x.2.1 d e) ∧ mosaicCaller x r.address = some d ∧
      beforePoint c t x P m = some (d, pointed z) ∧ IsPeelEvent x.2.1 z e ∧ (cutoffOf r : ℝ) * P < stepWeight e.step ∧
      (mosaicTrace x r.address)[P865.firstAt x P m (P865.reqs c) t]? = some e ∧
      (P865.isRing r = false → ∃ s j, e.step = .bridge s j) ∧ (P865.isRing r = true → ∃ s l, e.step = .face s l) := by
  have A : P865.Adm x P (P865.reqs c) m := P865.adm_of hx.1
  have ht' : (P865.reqs c)[t]? = some r := ht
  have hv := A.valid t r ht'
  have hp : (finiteMosaicPieces x P c.key.requests m)[t]? = some (readMosaicPiece x P (P865.reqs c) m t r) := by
    rw [P865.pieces_get, P865.pieceAt, ht']; rfl
  obtain ⟨z, e, h1, h2, h3, h4⟩ := P865.jump_before ht' hr hv
  obtain ⟨-, e', h5, h6, h7, h8⟩ := jump_index hr hv
  obtain rfl : e = e' := by rw [h4] at h5; simpa using h5
  have hc : ¬ P873.IsCentral r := by cases r <;> simp_all [MosaicRequest.isJump, P873.IsCentral]
  obtain ⟨d, hd⟩ := P865.caller_of hv hc
  obtain ⟨z', hz', hv', -⟩ := P872.step_data hd h2
  obtain rfl : z = z' := Option.some.inj (h1.symm.trans hz')
  have hq := P865.request_eq (x := x) (P := P) (q := P865.reqs c) (m := m) t r
  refine ⟨e, z, d, ?_, hd, ?_, hv', h6, by rw [P865.firstAt_eq ht']; exact h2, h7, h8⟩
  · simp only [childCaller, hp]
    change (mosaicCaller x (readMosaicPiece x P (P865.reqs c) m t r).request.address).bind _ = _
    rw [hq, hd]
    simp [h4]
  · simp only [beforePoint, hp]
    change (mosaicCaller x (readMosaicPiece x P (P865.reqs c) m t r).request.address).bind _ = _
    rw [hq, hd]
    simp [h3]

theorem outer_read {i : ℕ} {r} (hi : (P865.reqs c)[i]? = some r) (hr : P865.isRing r = true) :
    coordinate c (.outer (chunkRank (P865.reqs c) i)) (finiteScales c x P m) = (P865.outerAt x P m (P865.reqs c) i : ℝ) / P := by
  have hc : r.isChunk = true := by cases r <;> simp_all [P865.isRing, MosaicRequest.isChunk]
  have hk : S12.CoordinateKey.outer (chunkRank (P865.reqs c) i) ∈ c.key.schema.first :=
    P881.key_mem hi (by cases r <;> simp_all [P865.isRing, requestCoordinates]) (by simp)
  rw [coordinate_read hk]
  simp only [mosaicFirstValue, chunk_value hi hc]
  simp [P865.outerAt, P865.pieceAt, hi]

theorem chunk_disc (hc : c.Separable) (hx : c.Realized x P m) (hk : KeyTypical c P (rawChartKey c x P m)) {i : ℕ} {r}
    (hi : (P865.reqs c)[i]? = some r) (hr : P865.isRing r = true) :
    |((P865.innerAt x P m (P865.reqs c) i : ℤ) : ℝ) - (P865.outerAt x P m (P865.reqs c) i : ℤ)| ≤ P ^ (3/4 : ℝ) := by
  have hch : r.isChunk = true := by cases r <;> simp_all [P865.isRing, MosaicRequest.isChunk]
  have h1 := chunk_value (x := x) (P := P) (m := m) hi hch
  have hlt : chunkRank (P865.reqs c) i < c.key.schema.chunks := by
    have h2 := (List.getElem?_eq_some_iff.1 (filter_rank MosaicRequest.isChunk (P865.reqs c) hi hch)).1
    exact h2
  have h3 := hk.1 ⟨_, hlt⟩
  rw [P1189.key_discrepancy hc hx] at h3
  have h4 : (chartCoordinates c.key x P m).e ⟨_, hlt⟩ = P865.innerAt x P m (P865.reqs c) i - P865.outerAt x P m (P865.reqs c) i := by
    change mosaicInner x P c.key.requests m ⟨_, hlt⟩ - mosaicOuter x P c.key.requests m ⟨_, hlt⟩ = _
    simp only [mosaicInner, mosaicOuter, h1]
    simp [P865.innerAt, P865.outerAt, P865.pieceAt, hi]
  rw [h4] at h3
  simpa using h3

theorem bridge_read (hx : c.Realized x P m) {t a ε} (ht : requestAt c t = some (.bridge a ε)) {e} {s} {j : ℕ}
    (hs : e.step = .bridge s j)
    (he : (mosaicTrace x a)[P865.firstAt x P m (P865.reqs c) t]? = some e) :
    coordinate c (.bridge t) (finiteScales c x P m) = (j : ℝ) / P := by
  have hk : S12.CoordinateKey.bridge t ∈ c.key.schema.first := P881.key_mem ht (by simp [requestCoordinates]) (by simp)
  rw [coordinate_read hk]
  obtain ⟨p, z', e', s', j', h1, h2, -, -, h5, -, h7, h8⟩ := bridge_data hx ht
  have : P865.firstAt x P m (P865.reqs c) t = p.first := by
    have := P865.pieces_get x P c.key.requests m t
    rw [h1] at this
    simp only [P865.firstAt, P865.reqs, ← this]; rfl
  rw [this, h8] at he
  cases Option.some.inj he
  simp only [mosaicFirstValue, h1, Option.bind_some, h5, List.head?_cons, Option.map_some, hs]
  simp

/-- **The perimeter of the child**, as a continuous function of the scales. -/
theorem size_read (hc : c.Separable) {x₀ P₀ m₀} (N : P1684.Nice c x₀ P₀ m₀) (hD : Distinct m₀) (hm₀ : MarksSeparate (P865.reqs c) m₀)
    {t r} (ht : requestAt c t = some r) (hr : r.isJump = true) : ∃ (J : ChartScales → ℝ) (K : ℕ), Continuous J ∧
      ∀ x P m, 0 < P → c.Realized x P m → KeyTypical c P (rawChartKey c x P m) → ∀ d, childCaller c t x P m = some d →
        |(d.disk.filling.1 : ℝ) / P - J (finiteScales c x P m)| ≤ K * (P ^ (3/4 : ℝ) / P) ∧
        (cutoffOf r : ℝ) ≤ d.disk.filling.1 / P + K * (P ^ (3/4 : ℝ) / P) := by
  cases hring : P865.isRing r with
  | false =>
    obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r <;> simp_all [P865.isRing, MosaicRequest.isJump]
    refine ⟨coordinate c (.bridge t), 0, coordinate_continuous c _, fun x P m hP hx _ d hd => ?_⟩
    obtain ⟨e, z, d₀, h1, h2, h3, h4, h5, h6, h7, -⟩ := jump_all hx ht hr
    obtain ⟨s, j, hs⟩ := h7 rfl
    cases Option.some.inj (hd.symm.trans h1)
    have hsize : (detachedCaller x.2.1 d₀ e).disk.filling.1 = j := by
      have e1 : (detachedCaller x.2.1 d₀ e).disk = e.child := by
        rcases P957.detached_shape x.2.1 d₀ e with ⟨pos, h⟩ | ⟨-, h⟩ <;> simp only [h, freshCaller]
      rw [e1, ← P656.boundary_length]
      exact (kid_part h4 hs).len
    rw [bridge_read hx ht hs h6, hsize]
    rw [hs] at h5
    refine ⟨by simp, ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact ((lt_div_iff₀ hP).2 h5).le
  | true =>
    let q := P865.reqs c
    let R := ringOf x₀ P₀ m₀ q r.address t
    have ht0 : t ∈ P865.rings q r.address := P865.mem_rings.2 ⟨r, ht, hring, rfl⟩
    have hR : ∀ i ∈ R, ∃ r', q[i]? = some r' ∧ P865.isRing r' = true := fun i hi => by
      obtain ⟨r', a1, a2, -⟩ := P865.mem_rings.1 (Finset.mem_filter.1 hi).1
      exact ⟨r', a1, a2⟩
    refine ⟨fun s => ∑ i ∈ R, coordinate c (.outer (chunkRank q i)) s, R.card, continuous_finsetSum _ fun _ _ => coordinate_continuous c _,
      fun x P m hP hx hk d hd => ?_⟩
    obtain ⟨e, z, d₀, h1, h2, h3, h4, h5, h6, -, h7⟩ := jump_all hx ht hr
    obtain ⟨s, l, hs⟩ := h7 hring
    cases Option.some.inj (hd.symm.trans h1)
    have A : P865.Adm x P q m := P865.adm_of hx.1
    have hcode : ringOf x P m q r.address t = R := ring_code N.adm N.sit hD hm₀ A hx.1.1.2.2 ht0
    have hsize : (detachedCaller x.2.1 d₀ e).disk.filling.1 = l.sum := by
      have e1 : (detachedCaller x.2.1 d₀ e).disk = e.child := by
        rcases P957.detached_shape x.2.1 d₀ e with ⟨pos, h⟩ | ⟨-, h⟩ <;> simp only [h, freshCaller]
      rw [e1]
      exact (P1172.event_face h4 hs).2.1.symm
    obtain ⟨g1, g2⟩ := P865.ring_lengths A ht0 h6 hs
    change ∑ i ∈ ringOf x P m q r.address t, _ = _ at g1
    change ∑ i ∈ ringOf x P m q r.address t, _ = _ at g2
    rw [hcode] at g1 g2
    have hdiff : |(l.sum : ℝ) - l.length| ≤ R.card * P ^ (3/4 : ℝ) := by
      have e2 : (l.sum : ℝ) - l.length = ∑ i ∈ R, (((P865.innerAt x P m q i : ℤ) : ℝ) - (P865.outerAt x P m q i : ℤ)) := by
        rw [Finset.sum_sub_distrib, ← Int.cast_sum, ← Int.cast_sum, g1, g2, Int.cast_natCast, Int.cast_natCast]
      rw [e2]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul R _ _ fun i hi => ?_).trans (by rw [nsmul_eq_mul]))
      obtain ⟨r', a1, a2⟩ := hR i hi
      exact chunk_disc hc hx hk a1 a2
    have hJ : ∑ i ∈ R, coordinate c (.outer (chunkRank q i)) (finiteScales c x P m) = (l.length : ℝ) / P := by
      have e3 : ∀ i ∈ R, coordinate c (.outer (chunkRank q i)) (finiteScales c x P m) = ((P865.outerAt x P m q i : ℤ) : ℝ) / P := fun i hi => by
        obtain ⟨r', a1, a2⟩ := hR i hi
        exact outer_read a1 a2
      rw [Finset.sum_congr rfl e3, ← Finset.sum_div, ← Int.cast_sum, g1]
      simp
    dsimp only
    rw [hJ, hsize, ← sub_div, abs_div, abs_of_pos hP, ← mul_div_assoc, ← add_div]
    refine ⟨div_le_div_of_nonneg_right hdiff hP.le, (le_div_iff₀ hP).2 (h5.le.trans ?_)⟩
    rw [hs]
    obtain ⟨k1, k2⟩ := abs_le.1 hdiff
    have : 0 ≤ (R.card : ℝ) * P ^ (3/4 : ℝ) := (abs_nonneg _).trans hdiff
    simp only [stepWeight, Nat.cast_max]
    exact max_le (by linarith) (by linarith)

end CriticalFK.P2123
#print axioms CriticalFK.P2123.size_read

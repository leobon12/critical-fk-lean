import CriticalFK.P2199Sample
import CriticalFK.P1376Kid
import CriticalFK.P1374Base

/-! P2199: `Halts` follows from `Smooth`. The rim which is left at a stop is the left side, the target and the right side. Slots of one side are near each other by `Smooth`; the last slots of both sides meet the target edge (`rim_meet`), and one edge is small (`edge_small`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2199
open I01 S03 S08 P2178 P1376
open P598 (nodeAt sideOf perimOf lifeOf)
open P1823 (Stop)

/-- States of a caller with a run are good. -/
theorem good_state {x : PalmSample} {a n : S12.Address} (hf : mosaicCaller x n = finiteCaller x a) {i : ℕ} {z} (h0 : 0 < (requestTrace x a).length) (hz : requestState x a i = some z) : z.Valid ∧ P872.Exact z.disk ∧ Vert z.disk := by
  have hz' : mosaicState x n i = some z := by rw [P873.state_same hf]; exact hz
  have h0' : 0 < (mosaicTrace x n).length := by rw [P873.trace_same hf]; exact h0
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 hz'
  refine ⟨P1649.valid_state hc h0' hz', ?_, vert_state hz'⟩
  cases i with
  | zero =>
    obtain ⟨z', h2, -, h3, -⟩ := P872.step_data hc (List.getElem?_eq_getElem h0')
    cases hz'.symm.trans h2; exact h3
  | succ i =>
    unfold mosaicState at hz'
    simp only [hc, Option.bind_eq_bind, Option.bind_some, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hz'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz'
    exact (P872.exact_after (P872.exact_mosaic hc) (List.mem_of_getElem? he)).2

/-- Slots of the rim which follow each other meet. -/
theorem rim_meet {k : ℕ+} {M : ST1.Decorated k} {z : PeelState M} (hz : z.Valid ∧ P872.Exact z.disk ∧ Vert z.disk) {j u v : ℕ} (hu : (P656.frameRim z.frame)[j]? = some u)
    (hw : (P656.frameRim z.frame)[j + 1]? = some v) : Meet M u v := by
  obtain ⟨⟨-, -, i, hi⟩, hx, hv⟩ := hz
  rw [← P656.frameRim_rotate, hi, List.rotate_rotate] at hu hw
  exact rotate_meet hx hv hu hw

theorem left_of_rim {b : SlotFrame} {n ℓ : ℕ} (hn : n ≤ b.left.length) (h : (P656.frameRim b)[n]? = some ℓ) : (sideLabels b .left)[n]? = some (ℓ,n) := by
  have e : P656.frameRim b = (b.active :: b.left.reverse) ++ b.target :: b.right := rfl
  rw [e, List.getElem?_append_left (by simp; omega)] at h
  change ((b.active :: b.left.reverse).zipIdx)[n]? = _
  rw [List.getElem?_zipIdx, h]; simp

theorem right_of_rim {b : SlotFrame} {n ℓ : ℕ} (hn : b.left.length + 2 ≤ n) (h : (P656.frameRim b)[n]? = some ℓ) :
    n < (P656.frameRim b).length ∧ (sideLabels b .right)[(P656.frameRim b).length - n]? = some (ℓ,(P656.frameRim b).length - n) := by
  have hl := (List.getElem?_eq_some_iff.1 h).1
  refine ⟨hl, ?_⟩
  have e : P656.frameRim b = (b.active :: b.left.reverse ++ [b.target]) ++ b.right := by simp [P656.frameRim]
  have el : (b.active :: b.left.reverse ++ [b.target]).length = b.left.length + 2 := by simp
  rw [rim_length] at hl ⊢
  rw [e, List.getElem?_append_right (by rw [el]; omega), el] at h
  obtain ⟨m, hm⟩ : ∃ m, b.left.length + b.right.length + 2 - n = m + 1 := ⟨b.left.length + b.right.length + 2 - n - 1, by omega⟩
  change ((b.active :: b.right.reverse).zipIdx)[_]? = _
  rw [hm, List.getElem?_zipIdx, List.getElem?_cons_succ, List.getElem?_reverse (by omega), show b.right.length - 1 - m = n - (b.left.length + 2) by omega, h]; simp

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

theorem mem_trace {j ℓ : ℕ} {w : ST1.Sphere} : w ∈ trace y ω j ℓ ↔ ∃ q, (∃ s, sideNumber s = ℓ ∧ q ∈ tutteSideTrace (ST1.representative (y.primary.finite j ω).2.1.1.1) s) ∧ gaugePlacement .marks y ω j q = w := by
  unfold trace; simp only [mem_image, mem_iUnion, exists_prop]

/-- One edge is small. -/
theorem edge_small (S : P1860.Fit y ω) {η : ℝ} (hη : 0 < η) : ∀ᶠ j in atTop, ∀ ℓ, ∀ w ∈ trace y ω j ℓ, ∀ w' ∈ trace y ω j ℓ, dist w w' < η := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (P2078.Φ y ω).continuous) η hη
  filter_upwards [S.sam.fine.flags _ (half_pos hδ)] with j hj ℓ w hw w' hw'
  obtain ⟨q, ⟨s, h1, h2⟩, rfl⟩ := mem_trace.1 hw
  obtain ⟨q', ⟨s', h1', h2'⟩, rfl⟩ := mem_trace.1 hw'
  cases P656.sideNumber_injective (h1.trans h1'.symm)
  obtain ⟨m, hm⟩ := P873.trace_small (y.primary.placement ω j) hj s
  refine hu ?_
  linarith [dist_triangle_right (y.primary.placement ω j q) (y.primary.placement ω j q') m, hm q h2, hm q' h2']

theorem Meet.traces {j u v : ℕ} (h : Meet (ST1.representative (y.primary.finite j ω).2.1.1.1) u v) : ∃ w, w ∈ trace y ω j u ∧ w ∈ trace y ω j v := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨_, mem_trace.2 ⟨p, h1, rfl⟩, mem_trace.2 ⟨p, h2, rfl⟩⟩

/-- **`Halts` follows.** -/
theorem halts_of (S : P1860.Fit y ω) (H : Smooth y ω) : Halts y ω := by
  intro a p s f hp hs hf ε hε
  have h4 : 0 < ε / 4 := by positivity
  obtain ⟨δ₀, d0, e0⟩ := H.side a p s f hp hs hf.1 0 _ h4
  obtain ⟨δ₁, d1, e1⟩ := H.side a p s f hp hs hf.1 1 _ h4
  obtain ⟨n₀, hn₀⟩ := P1640.name_exists (P1160.present_all S.sam.fine.good) S.sam.fine.requests a
  have hv := P1160.present_all S.sam.fine.good a
  refine ⟨min δ₀ δ₁, lt_min d0 d1, ?_⟩
  filter_upwards [e0, e1, hn₀, edge_small S h4, (P872.present_ae (S.sam.fine.base.node a)).2 _ hv.choose_spec (P1160.node_good S.sam.fine.good hv.choose_spec).life_pos, S.sam.fine.base.scale.eventually_gt_atTop 0] with j e0 e1 hn sm ⟨c, hc, hl⟩ hP
  have hl' : 0 < (requestTrace (y.primary.finite j ω) a).length := by simpa [requestTrace, hc] using hl
  -- both orders
  suffices main : ∀ n m ℓ ℓ' : ℕ, n ≤ m → LeftAt y ω j a (f j) n ℓ → LeftAt y ω j a (f j) m ℓ' → |(n : ℝ) - m| ≤ min δ₀ δ₁ * y.primary.scale j → ∀ w ∈ trace y ω j ℓ, ∀ w' ∈ trace y ω j ℓ', dist w w' < ε by
    intro n m ℓ ℓ' h1 h2 h3 w hw w' hw'
    rcases le_total n m with h | h
    · exact main n m ℓ ℓ' h h1 h2 h3 w hw w' hw'
    · rw [dist_comm]; exact main m n ℓ' ℓ h h2 h1 (by rwa [abs_sub_comm]) w' hw' w hw
  rintro n m ℓ ℓ' hnm ⟨z, h1, h2⟩ ⟨z', h1', h3⟩ hd w hw w' hw'
  cases h1.symm.trans h1'
  have G := good_state hn hl' h1
  have hd' : (m : ℝ) - n ≤ min δ₀ δ₁ * y.primary.scale j := by rw [abs_sub_comm] at hd; exact (le_abs_self _).trans hd
  have k0 : min δ₀ δ₁ * y.primary.scale j ≤ δ₀ * y.primary.scale j := by gcongr; exact min_le_left _ _
  have k1 : min δ₀ δ₁ * y.primary.scale j ≤ δ₁ * y.primary.scale j := by gcongr; exact min_le_right _ _
  have hL := rim_length z.frame
  set L := z.frame.left.length
  set R := (P656.frameRim z.frame).length
  -- the two sides
  have A : ∀ {n m ℓ ℓ' : ℕ}, n ≤ m → m ≤ L → (m : ℝ) - n ≤ min δ₀ δ₁ * y.primary.scale j → (P656.frameRim z.frame)[n]? = some ℓ → (P656.frameRim z.frame)[m]? = some ℓ' → ∀ w ∈ trace y ω j ℓ, ∀ w' ∈ trace y ω j ℓ', dist w w' < ε / 4 := by
    intro n m ℓ ℓ' h h' hd h2 h3
    refine e0 n m ℓ ℓ' ⟨z, h1, left_of_rim (h.trans h') h2⟩ ⟨z, h1, left_of_rim h' h3⟩ ?_
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have B : ∀ {n m ℓ ℓ' : ℕ}, n ≤ m → L + 2 ≤ n → (m : ℝ) - n ≤ min δ₀ δ₁ * y.primary.scale j → (P656.frameRim z.frame)[n]? = some ℓ → (P656.frameRim z.frame)[m]? = some ℓ' → ∀ w ∈ trace y ω j ℓ, ∀ w' ∈ trace y ω j ℓ', dist w w' < ε / 4 := by
    intro n m ℓ ℓ' h h' hd h2 h3
    obtain ⟨a1, a2⟩ := right_of_rim h' h2
    obtain ⟨b1, b2⟩ := right_of_rim (h'.trans h) h3
    refine e1 (R - n) (R - m) ℓ ℓ' ⟨z, h1, a2⟩ ⟨z, h1, b2⟩ ?_
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    rw [Nat.cast_sub a1.le, Nat.cast_sub b1.le, show ((R : ℝ) - n) - (R - m) = m - n by ring, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨T, hT⟩ : ∃ T, (P656.frameRim z.frame)[L + 1]? = some T := ⟨_, List.getElem?_eq_getElem (show L + 1 < R by omega)⟩
  have nm : (n : ℝ) ≤ m := by exact_mod_cast hnm
  rcases le_or_gt m L with q | q
  · linarith [A hnm q hd' h2 h3 w hw w' hw']
  rcases le_or_gt (L + 2) n with q' | q'
  · linarith [B hnm q' hd' h2 h3 w hw w' hw']
  -- the target edge is between them
  have u1 : ∃ v ∈ trace y ω j T, dist w v < ε / 4 := by
    rcases Nat.lt_or_ge L n with r | r
    · cases (show n = L + 1 by omega)
      cases h2.symm.trans hT
      exact ⟨w, hw, by simpa using h4⟩
    · obtain ⟨T', hT'⟩ : ∃ T, (P656.frameRim z.frame)[L]? = some T := ⟨_, List.getElem?_eq_getElem (show L < R by omega)⟩
      obtain ⟨v, v1, v2⟩ := Meet.traces (rim_meet G hT' hT)
      have : (L : ℝ) ≤ m := by exact_mod_cast q.le
      exact ⟨v, v2, A r le_rfl (by linarith) h2 hT' w hw v v1⟩
  have u2 : ∃ v ∈ trace y ω j T, dist v w' < ε / 4 := by
    rcases Nat.lt_or_ge (L + 1) m with r | r
    · have hm := (List.getElem?_eq_some_iff.1 h3).1
      obtain ⟨T', hT'⟩ : ∃ T, (P656.frameRim z.frame)[L + 1 + 1]? = some T := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      obtain ⟨v, v1, v2⟩ := Meet.traces (rim_meet G hT hT')
      have : (n : ℝ) ≤ (L + 1 + 1 : ℕ) := by exact_mod_cast q'.le
      exact ⟨v, v1, B r le_rfl (by linarith) hT' h3 v v2 w' hw'⟩
    · cases (show m = L + 1 by omega)
      cases h3.symm.trans hT
      exact ⟨w', hw', by simpa using h4⟩
  obtain ⟨v, v1, v2⟩ := u1
  obtain ⟨v', v1', v2'⟩ := u2
  linarith [sm T v v1 v' v1', dist_triangle4 w v v' w']

end CriticalFK.P2199

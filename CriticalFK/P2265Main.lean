import CriticalFK.P2265Reach
import CriticalFK.P2265Source
import CriticalFK.P2181Slots

/-! P2265, part 7: from `Seen1` to `P2181.Lone`, for passages and remaining cells which do not read their rim in one list. One good sample. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2265
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P2254
open P873 (IsCentral)
open P2181 (Hit Last Full Com)

section lists
variable {P : ℕ → ℝ} {F G : ℕ → List (ℕ × ℕ)}

/-- Two common slots: the numbers in G differ by ± the numbers in F, up to an offset which is 0 or large. -/
def Sep (P : ℕ → ℝ) (F G : ℕ → List (ℕ × ℕ)) : Prop :=
  ∃ w, Big P w ∧ ∀ᶠ j in atTop, ∃ ρ : ℤ, ∀ d c d' c', Hit (F j) (G j) d c → Hit (F j) (G j) d' c' →
    ∃ o : ℤ, (c' : ℤ) - c = ρ * ((d' : ℤ) - d) + o ∧ (o = 0 ∨ (w j ≤ |o| ∧ w j ≤ |(d' : ℤ) - d|))

/-- A long run fixes the sign. -/
theorem com_sign (hP : Tendsto P atTop atTop) (hF : Full P F) {σ : Bool} {o φ : ℝ} (h : Com P F G σ o φ) :
    ∀ᶠ j in atTop, ∃ d c c', Hit (F j) (G j) d c ∧ Hit (F j) (G j) (d + 1) c' ∧ (c' : ℤ) - c = P2181.sg σ := by
  obtain ⟨L, hL, α, β, h0, h1, h2, h3, v, -, h4⟩ := h
  have big : ∀ {a : ℝ}, 0 < a → ∀ᶠ j in atTop, 1 ≤ a * P j := fun ha => (hP.const_mul_atTop ha).eventually_ge_atTop 1
  filter_upwards [h4, hF.2, hL.eventually_const_lt h3, hP.eventually_gt_atTop 0, big (sub_pos.2 h1), big (sub_pos.2 h2), big (h0.trans_lt h1)] with j a1 a2 a3 a4 a5 a6 a7
  rw [lt_div_iff₀ a4] at a3
  have f1 := Nat.floor_le (show 0 ≤ φ * P j by linarith)
  have f2 := Nat.lt_floor_add_one (φ * P j)
  have f3 : 1 ≤ ⌊φ * P j⌋₊ := Nat.le_floor (by simpa using a7)
  generalize ⌊φ * P j⌋₊ = d at *
  have l1 : d + 1 < (F j).length := by
    have : ((d + 1 : ℕ) : ℝ) < (F j).length := by push_cast; nlinarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ := a2.1 d f3 (by omega)
  obtain ⟨x', hx'⟩ := a2.1 (d + 1) (by omega) l1
  obtain ⟨⟨_, c⟩, c1, rfl, c3⟩ := a1 _ hx (by dsimp only; nlinarith) (by dsimp only; nlinarith)
  obtain ⟨⟨_, c'⟩, c1', rfl, c3'⟩ := a1 _ hx' (by push_cast; nlinarith) (by push_cast; nlinarith)
  refine ⟨d, c, c', ⟨_, hx, c1⟩, ⟨_, hx', c1'⟩, ?_⟩
  dsimp only at c3 c3'
  push_cast at c3 c3'
  unfold P2181.sg
  split_ifs at c3 c3' ⊢ <;> omega

/-- What is o(scale) is not large. -/
theorem not_big (hP : Tendsto P atTop atTop) {w y : ℕ → ℤ} (hw : Big P w) (h : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 0)) : ∀ᶠ j in atTop, ¬ w j ≤ |y j| := by
  obtain ⟨δ, h0, h1⟩ := hw
  have h2 := h.abs
  rw [abs_zero] at h2
  filter_upwards [h1, h2.eventually_lt_const h0, hP.eventually_gt_atTop 0] with j a b c d
  rw [abs_div, abs_of_pos c, div_lt_iff₀ c] at b
  have : (w j : ℝ) ≤ |(y j : ℝ)| := by exact_mod_cast d
  linarith

theorem lone_of (hP : Tendsto P atTop atTop) (hF : Full P F) (H : Sep P F G) {σ : Bool} {o φ : ℝ} (hc : Com P F G σ o φ) : P2181.Lone P F G σ := by
  obtain ⟨w, hw, H⟩ := H
  intro d c d' c' h1 h2 h3
  have hw1 : ∀ᶠ j in atTop, 1 < w j := by
    obtain ⟨δ, h0, h⟩ := hw
    filter_upwards [h, (hP.const_mul_atTop h0).eventually_gt_atTop 1] with j a b
    exact_mod_cast b.trans_le a
  -- the relation with the sign of the long run
  have key : ∀ᶠ j in atTop, P2181.val σ (d j) (c j) = P2181.val σ (d' j) (c' j) ∨ (w j ≤ |P2181.val σ (d j) (c j) - P2181.val σ (d' j) (c' j)| ∧ w j ≤ |(d j : ℤ) - d' j|) := by
    filter_upwards [H, com_sign hP hF hc, hw1, h1, h2] with j ⟨ρ, a1⟩ ⟨e, f, f', b1, b2, b3⟩ a3 a4 a5
    obtain ⟨o, o1, o2⟩ := a1 _ _ _ _ b1 b2
    have o3 : o = 0 := o2.resolve_right fun h => by
      have := h.2
      rw [show ((e + 1 : ℕ) : ℤ) - e = 1 by push_cast; ring, abs_one] at this
      omega
    have hρ : ρ = P2181.sg σ := by rw [← b3, o1, o3]; push_cast; ring
    obtain ⟨o', k1, k2⟩ := a1 _ _ _ _ a5 a4
    have k3 : P2181.val σ (d j) (c j) - P2181.val σ (d' j) (c' j) = o' := by unfold P2181.val; rw [← hρ]; linear_combination k1
    rcases k2 with rfl | k2
    · exact .inl (by linarith)
    · exact .inr (by rw [k3]; exact k2)
  rcases h3 with h3 | ⟨-, h3⟩
  · filter_upwards [key, not_big hP hw h3] with j a b
    exact a.resolve_right fun h => b h.1
  · filter_upwards [key, not_big (y := fun j => (d j : ℤ) - d' j) hP hw (h3.congr fun j => by push_cast; rfl)] with j a b
    exact a.resolve_right fun h => b h.2
end lists

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S G : ℕ → List (ℕ × ℕ)}

/-- G is read from one side at the cut t. -/
def ReadAt (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t : MosaicTime) (G : ℕ → List (ℕ × ℕ)) : Prop :=
  ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ z.Valid ∧ ∃ s, ∀ v c, (v, c) ∈ G j →
    (c = 0 ∧ v = z.frame.active) ∨ (∃ k, k + c = (z.frame.sideList s).length ∧ (z.frame.sideList s)[k]? = some v) ∨ (c = (z.frame.sideList s).length + 1 ∧ v = z.frame.target)

theorem sep_seen {t : MosaicTime} (H : Seen1 p ω h m S n t) (R : ReadAt p ω h m n t G) : Sep p.scale S G := by
  rcases H with H | ⟨w, hw, H⟩
  · obtain ⟨w, hw⟩ := Big.one (P := p.scale)
    refine ⟨w, hw, ?_⟩
    filter_upwards [H, R] with j h1 ⟨z, hz, vz, s, h2⟩
    refine ⟨1, fun d c d' c' ⟨v, a, b⟩ => (h1 z hz v (List.mem_map.2 ⟨_, a, rfl⟩) ((mem_boundary vz).2 ?_)).elim⟩
    rcases h2 v c b with ⟨-, h⟩ | ⟨k, -, h⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr (.inr ⟨s, k, h⟩)
    · exact .inr (.inl h)
  · refine ⟨w, hw, ?_⟩
    filter_upwards [H, R] with j h1 ⟨z, hz, vz, s, h2⟩
    obtain ⟨τ, t, h1⟩ := h1 z hz s
    have at' : ∀ {d c}, Hit (S j) (G j) d c → Lst z.frame s (S j) ((z.frame.sideList s).length - c) d := fun {d c} ⟨v, a, b⟩ => by
      rcases h2 v c b with ⟨rfl, rfl⟩ | ⟨k, h3, h⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨by simp, d, rfl, a⟩
      · exact .inl (.inr ⟨k, v, d, by omega, rfl, h, a⟩)
      · exact .inl (.inl ⟨by push_cast; ring, d, rfl, a⟩)
    refine ⟨-τ, fun d c d' c' a b => ?_⟩
    obtain ⟨o, -, h3, h4⟩ := h1 _ _ _ _ (at' a) (at' b)
    refine ⟨τ * o, by rcases t with rfl | rfl <;> first | linear_combination h3 | linear_combination -h3, ?_⟩
    rcases h4 with rfl | h4
    · exact .inl (by ring)
    · exact .inr (by rcases t with rfl | rfl <;> simpa using h4)

variable (E : Gen p ω h m)
include E

/-- **The labels of a slice, seen from every working piece.** -/
theorem slice_seen {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2)
    (one : Once fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime} (W : Eater p ω h m i' r' t') :
    Seen1 p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := by
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    interval_cases k
    · exact root_seen E one W (.inl rfl) (blue_rl E hi) (blue_rim E.env hi).2
    · exact root_seen E one W (.inr rfl) (red_rl E hi) (red_rim E.env hi).2
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  have hj := (ring_jump hring).1
  interval_cases k
  · exact outer_seen E hi hj W (outer_side1 E hi hring) (outer_mem E.env hi hring) one
  · exact inner_seen E hi hj W (fun n' hn' hb => inner_rl E hi hring hn' hb) (inner_mem E.env hi hring) one

/-- A passage reads one side at its begin. -/
theorem sweep_reads {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {l : ℕ} (hl : l < 2) :
    ReadAt p ω h m n t fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, l) := by
  have e : ∀ (x : PalmSample) (P : ℝ) z w, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w →
      chartInterface x P h m (i, false, l) = ((z.freshSides w.disk.boundary)[l]?).getD [] := fun x P z w hz hw => by
    rw [P1647.interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[l]?).getD [] = _
    rw [hz, hw]
  filter_upwards [sweep_states E.env hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
  have e := e _ _ z w h3 h4
  obtain ⟨s, hs⟩ : ∃ s : F14.Side, ((z.freshSides w.disk.boundary)[l]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ w.disk.boundary := by
    interval_cases l
    · exact ⟨.left, rfl⟩
    · exact ⟨.right, rfl⟩
  refine ⟨z, h3, valid_state h1 h2 h3, s, fun v b hb => ?_⟩
  rw [e, hs] at hb
  exact (mem_sideLabels.1 (List.mem_filter.1 hb).1).imp id .inl

/-- A remaining cell reads one side, if it does not read its rim. -/
theorem terminal_reads {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (hl' : Live p ω h m n t) {l : ℕ} (hl : l < 2)
    (hf : t = .start → ∀ᶠ j in atTop, ¬ ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true) :
    ReadAt p ω h m n t fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, l) := by
  have no : ∀ᶠ j in atTop, ¬ (stp p ω h m n t j = 0 ∧ ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true) := by
    by_cases ht : t = .start
    · exact (hf ht).mono fun j a b => a b.2
    · filter_upwards [E.env.set.legal.at hi] with j hv a
      exact (show 0 < stp p ω h m n t j from hv.2.2.2.2 ht).ne' a.1
  have e : ∀ (x : PalmSample) (P : ℝ) z, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → chartInterface x P h m (i, false, l) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[l]?).getD [] := fun x P z hz => by
    rw [P1647.interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
      | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => [])[l]?).getD [] = _
    rw [hz]
  filter_upwards [hl', no] with j ⟨c, z, h1, h2, h3⟩ h4
  have e := e _ _ z h3
  rw [ite_eq_right h4] at e
  refine ⟨z, h3, valid_state h1 h2 h3, ?_⟩
  interval_cases l
  · refine ⟨.left, fun v b hb => ?_⟩
    have : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx = sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
      rw [List.zipIdx_append]
      simp [sideLabels, SlotFrame.sideList]
    rw [e] at hb
    change (v, b) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx at hb
    rw [this, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | hb
    · exact (mem_sideLabels.1 hb).imp id .inl
    · cases hb; exact .inr (.inr ⟨rfl, rfl⟩)
  · refine ⟨.right, fun v b hb => ?_⟩
    rw [e] at hb
    exact (mem_sideLabels.1 hb).imp id .inl

/-- **One good sample.** -/
theorem lone_moves {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hC : P1681.Cuts r) (hb : I01.SliceBalance p ω) {k : ℕ} (hk : k < 2) {i' : ℕ}
    (hi' : (∃ n t u, (mosaicRequests h)[i']? = some (.sweep n t u)) ∨ ∃ n t, (mosaicRequests h)[i']? = some (.terminal n t) ∧ (t = .start → ∀ᶠ j in atTop,
      ¬ ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true)) {l : ℕ} (hl : l < 2) {σ : Bool} {o φ : ℝ}
    (hc : Com p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l)) σ o φ) :
    P2181.Lone p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l)) σ := by
  have hr : r.isChunk = true := by rcases hC with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩ <;> rfl
  have one : Once fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k) := (P2181.slice_one E.env hi hC hk).mono fun j a v d d' b c => a v d d' b c
  refine lone_of E.scale (P2181.slice_full E.env hb hi hC hk).1 ?_ hc
  rcases hi' with ⟨n, t, u, hi'⟩ | ⟨n, t, hi', hf⟩
  · have W : Eater p ω h m i' (.sweep n t u) t :=
      { get := hi', cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inl rfl⟩
        cut := .sweep_first (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl
        live := (sweep_states E.env hi').mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
    exact sep_seen (slice_seen E hi hr hk one W) (sweep_reads E hi' hl)
  · have hc : ¬ IsCentral (.terminal n t) := by rintro ⟨_, _, h⟩; cases h
    have hv := E.env.set.legal.at hi'
    have hl' : Live p ω h m n t := live_of E.env hi' hc (hv.mono fun j hj => hj.2.2.1)
    have W : Eater p ω h m i' (.terminal n t) t :=
      { get := hi', cen := hc, fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inr (.inr ⟨t, rfl⟩)⟩
        cut := .stop (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl, live := hl' }
    exact sep_seen (slice_seen E hi hr hk one W) (terminal_reads E hi' hl' hl hf)

end CriticalFK.P2265

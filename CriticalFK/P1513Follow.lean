import CriticalFK.P1160Quiet
import CriticalFK.P1374
import CriticalFK.P1483
import CriticalFK.P1311Coords

/-! P1513: callers, selected jumps and times of a request which exist infinitely often exist from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1513
open I01 S08 P1153 P1374 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- One letter, read forward. -/
theorem descend_forward {x : PalmSample} {d : FanCaller (ST1.representative x.2.1.1.1)} {s : ℕ} {f : Bool} {κ : ℚ} {r i : ℕ}
    (hs : Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, r)) (hκ : 0 < κ) {a : S12.Address} (ha : finiteCaller x a = some d)
    (hi : (jumpIndices x a (palmBlue x) κ f)[r]? = some i) : ∃ c, descendMosaicCaller x d [s] = some c := by
  have ht : requestTrace x a = callerTrace x.2.1 d := by simp [requestTrace, ha]
  have hm := List.mem_of_getElem? hi
  have hlt : i < (requestTrace x a).length := by
    unfold jumpIndices at hm
    exact List.mem_range.mp (List.mem_filter.mp hm).1
  have he : (callerTrace x.2.1 d)[i]? = some ((callerTrace x.2.1 d)[i]'(ht ▸ hlt)) := List.getElem?_eq_getElem _
  unfold jumpIndices at hi
  rw [ht] at hi
  refine ⟨detachedCaller x.2.1 d ((callerTrace x.2.1 d)[i]'(ht ▸ hlt)), ?_⟩
  simp only [descendMosaicCaller, Bind.bind]
  rw [hs]
  simp only [Option.bind_some]
  rw [ite_eq_right (not_le.2 hκ)]
  refine Option.bind_eq_some_iff.2 ⟨i, hi, Option.bind_eq_some_iff.2 ⟨_, he, rfl⟩⟩

theorem persist_child (g : Base p ω) {n : S12.Address} {s : ℕ} {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    (h : ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) (P873.child n s) = some c) :
    ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) (P873.child n s) = some c := by
  have h' : ∃ᶠ j in atTop, ∃ d c, finiteCaller (p.finite j ω) a = some d ∧ descendMosaicCaller (p.finite j ω) d [s] = some c := by
    refine (h.and_eventually hf).mono ?_
    rintro j ⟨⟨c, hc⟩, hj⟩
    rw [P873.mosaicCaller_child, hj] at hc
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨d, c, h1, h2⟩
  obtain ⟨j₀, d₀, c₀, -, h1⟩ := h'.exists
  obtain ⟨f, κ, r, hdec, hκ, -⟩ := descend_letter h1
  obtain ⟨κ₂, hκ₂, hsame⟩ := blue_same g hv hκ
  obtain ⟨I, τ, -, -, -, hsel⟩ := jump_selected g hv hκ₂ (f := f) (r := r) ((h'.and_eventually hsame).mono (by
    rintro j ⟨⟨d, c, q1, q2⟩, hj⟩
    obtain ⟨f', κ', r', q4, -, q5⟩ := descend_letter q2
    cases hdec.symm.trans q4
    obtain ⟨i, e, q6, -⟩ := q5 a q1
    rw [← hj f, q6]; rfl))
  filter_upwards [hsel, hsame, hf, call_ev g hv] with j r1 r2 r3 ⟨d, hd⟩
  rw [← r2 f] at r1
  obtain ⟨c, hc⟩ := descend_forward hdec hκ hd r1
  exact ⟨c, by rw [P873.mosaicCaller_child, r3, hd]; exact hc⟩

/-- **A caller which exists infinitely often exists from some size on.** -/
theorem persist (g : Base p ω) (n : S12.Address) (h : ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c) :
    ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := by
  have root : ∀ a, P873.Follows p ω a a → (∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) a = some c) →
      ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) a = some c := by
    intro a h1 h
    obtain ⟨v, hv⟩ := present g (a := a) ((h.and_eventually h1).mono fun j ⟨⟨c, hc⟩, he⟩ => ⟨c, he ▸ hc⟩)
    filter_upwards [h1, call_ev g hv] with j h2 h3
    rwa [h2]
  have up : ∀ l s, (∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) (P873.child l s) = some c) →
      ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) l = some c := fun l s h => h.mono fun j ⟨c, hc⟩ => by
    rw [P873.mosaicCaller_child] at hc
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨d, hd⟩
  induction n using List.reverseRecOn with
  | nil => exact root [] (P873.follows_root p ω).1 h
  | append_singleton l s ih =>
    rcases eq_or_ne l [] with rfl | hl
    · rcases s with - | s
      · exact root [0] (P873.follows_root p ω).2 h
      · have e : ([] : S12.Address) ++ [s + 1] = P873.child [] s := by simp [P873.child]
        rw [e] at h ⊢
        obtain ⟨a, v, hv, hf⟩ := follow g [] (ih (up _ _ h))
        exact persist_child g hv hf h
    · have e : l ++ [s] = P873.child l s := by simp [P873.child, hl]
      rw [e] at h ⊢
      obtain ⟨a, v, hv, hf⟩ := follow g l (ih (up _ _ h))
      exact persist_child g hv hf h

theorem designated_persist (g : Base p ω) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) {i : ℕ}
    (h : ∃ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome) :
    ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome := by
  obtain ⟨j₀, h0⟩ := h.exists
  obtain ⟨κ, f, hκ, hD⟩ := designated_asks hq h0
  obtain ⟨I, τ, -, -, -, h4⟩ := jump_selected g hv hκ (f := f) (r := m.2[i]?.getD 0)
    ((h.and_eventually hf).mono fun j ⟨h1, h2⟩ => by rw [hD, jumps_same h2] at h1; exact h1)
  filter_upwards [h4, hf] with j h5 hj
  rw [hD, jumps_same hj, h5]; rfl

/-- A time which is legal infinitely often is legal from some size on. -/
theorem time_persist (g : Base p ω) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) {t : MosaicTime}
    (h : ∃ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t) :
    ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t := by
  obtain ⟨j₀, h1, h2, -⟩ := h.exists
  by_cases ht : ∃ i, t = .beforeJump i ∨ t = .afterJump i
  · obtain ⟨i, hi⟩ := ht
    filter_upwards [designated_persist g hv hf hq (m := m) (i := i) (h.mono fun j hj => hj.2.2 i hi)] with j hj
    refine ⟨h1, h2, fun i' hi' => ?_⟩
    have : i = i' := by rcases hi with rfl | rfl <;> simpa using hi'.symm
    rwa [← this]
  · exact .of_forall fun j => ⟨h1, h2, fun i hi => absurd ⟨i, hi⟩ ht⟩

theorem state_isSome {x : PalmSample} {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l : ℕ}
    (hl : l ≤ (mosaicTrace x n).length) : (mosaicState x n l).isSome := by
  have ht : mosaicTrace x n = callerTrace x.2.1 c := by simp [mosaicTrace, hc]
  rw [ht] at hl
  unfold mosaicState
  simp only [hc, Bind.bind, Option.bind_some]
  split_ifs with h0
  · rfl
  · rw [Option.isSome_map, List.getElem?_eq_getElem (by omega)]; rfl

/-- A state at a time which is not the lifetime. -/
theorem state_persist (g : Base p ω) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {f : ℕ → ℕ} {s : ℝ≥0} (hs : End p ω a v f s) (hne : (s : ℝ) ≠ (life v).toReal)
    (h : ∃ᶠ j in atTop, (mosaicState (p.finite j ω) n (f j)).isSome) :
    ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n (f j)).isSome := by
  have hL := (node_parts g.scale hv (g.node a) (g.life a v hv)).2.1
  have hT := (T_atTop g.scale).eventually_gt_atTop 0
  rcases lt_or_gt_of_ne hne with h1 | h1
  · filter_upwards [(hs.tendsto g hv).eventually_lt hL h1, hT, hf, call_ev g hv] with j h2 h3 h4 ⟨c, hc⟩
    refine state_isSome (h4.trans hc) ?_
    rw [trace_same h4]
    exact_mod_cast ((div_lt_div_iff_of_pos_right h3).1 h2).le
  · obtain ⟨j, h2, h3, h4, h5⟩ := (h.and_eventually ((hL.eventually_lt (hs.tendsto g hv) h1).and (hT.and hf))).exists
    have h6 := state_length h2
    rw [trace_same h5] at h6
    have h7 := (div_lt_div_iff_of_pos_right h4).1 h3
    exact absurd h6 (not_le.2 (by exact_mod_cast h7))

/-- Two times of one caller which are in order infinitely often are in order from some size on. -/
theorem order_persist (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {f f' : ℕ → ℕ} {s t : ℝ≥0}
    (hs : End p ω a v f s) (ht : End p ω a v f' t) (h : ∃ᶠ j in atTop, f j < f' j) : ∀ᶠ j in atTop, f j < f' j := by
  rcases lt_trichotomy s t with h1 | rfl | h1
  · exact lt_ev g tendsto_id (hs.tendsto g hv) (ht.tendsto g hv) (NNReal.coe_lt_coe.2 h1)
  · rcases hs with ⟨h0, h2⟩ | ⟨h0, I, c, -, h2, h3⟩
    · obtain ⟨-, h4⟩ := ht.resolve_right fun h => h.1 h0
      obtain ⟨j, hj⟩ := h.exists
      rw [h2, h4] at hj
      exact absurd hj (lt_irrefl _)
    · obtain ⟨-, I', c', -, h4, h5⟩ := ht.resolve_left fun h => h0 h.1
      have h6 := h2.same g hv h4
      obtain ⟨j, hj, h7, h8, h9⟩ := (h.and_eventually (h3.and (h5.and h6))).exists
      filter_upwards [h3, h5, h6] with j q1 q2 q3
      omega
  · obtain ⟨j, hj, h2⟩ := (h.and_eventually
      (lt_ev g tendsto_id (ht.tendsto g hv) (hs.tendsto g hv) (NNReal.coe_lt_coe.2 h1))).exists
    exact absurd hj (lt_asymm h2)

/-- A time which is positive infinitely often is positive from some size on. -/
theorem pos_persist (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {f : ℕ → ℕ} {s : ℝ≥0}
    (hs : End p ω a v f s) (h : ∃ᶠ j in atTop, 0 < f j) : ∀ᶠ j in atTop, 0 < f j :=
  order_persist g hv (Or.inl ⟨G_zero _, fun j => by simp⟩ : End p ω a v (fun _ => 0) 0) hs h

end CriticalFK.P1513

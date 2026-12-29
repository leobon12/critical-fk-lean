import CriticalFK.P2266Root

/-! P2266, part 8. The inner side of a slice of a ring against the rim of a fresh caller A (`inner_facts`). Its labels lie on the rim of the inside; if A is the caller of the inside, the slice runs against the rim; if A is another caller, the rims have no common label. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2266
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P2254
open P1681 (ringNum ringLen ringNum_chunk ring_limits)
open P873 (IsCentral child nameDarts)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n A : S12.Address} {h i j0 : ℕ} {ε : ℚ} {a b : MosaicTime} {F G : ℕ → List (ℕ × ℕ)}

/-- The slice as a list, on the rim of the inside. -/
theorem inner_arc (E : Env p ω h m) (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n A i z e) (hA : Named (mosaicRequests h) A) :
    ∃ s : F14.Side, ∀ᶠ j in atTop, ((rimB (p.finite j ω) A).Nodup ∧ (rimB (p.finite j ω) A).length = ringNum (p.finite j ω) (p.scale j) h m true i .stop ∧
      ringNum (p.finite j ω) (p.scale j) h m true i a ≤ ringNum (p.finite j ω) (p.scale j) h m true i b ∧ ringNum (p.finite j ω) (p.scale j) h m true i b ≤ ringNum (p.finite j ω) (p.scale j) h m true i .stop) ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc (rimB (p.finite j ω) A) (fun k => (ringNum (p.finite j ω) (p.scale j) h m true i .stop - k) % ringNum (p.finite j ω) (p.scale j) h m true i .stop)
        (if s = .left then ringNum (p.finite j ω) (p.scale j) h m true i a else ringNum (p.finite j ω) (p.scale j) h m true i .stop - ringNum (p.finite j ω) (p.scale j) h m true i b)
        (if s = .left then ringNum (p.finite j ω) (p.scale j) h m true i b else ringNum (p.finite j ω) (p.scale j) h m true i .stop - ringNum (p.finite j ω) (p.scale j) h m true i a)).zipIdx := by
  have hr : isRing (.chunk n ε a b) = true := rfl
  obtain ⟨s, hs⟩ := ring_side E hi hr
  refine ⟨s, ?_⟩
  filter_upwards [hb, hs, E.set.legal.at hi, trace_pos E hA] with j ⟨z, e, h1⟩ h2 hv ⟨c, h3, h4⟩
  obtain ⟨runs, h5⟩ := h2 z e h1.1
  obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
  cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
  cases h5.symm.trans k3
  obtain ⟨-, c0, hc0, hc⟩ := h1
  cases h3.symm.trans hc
  have hd : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
  have hsum := ((step_lengths k1.1 k1.2).2 s runs h5).1
  have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
  have eN : ringNum (p.finite j ω) (p.scale j) h m true i .stop = runs.sum := by
    rw [ringNum_chunk hi k1 h5, show mosaicTime m .stop = 1 from rfl, mul_one, Nat.floor_natCast, hall]
  rw [eN, ringNum_chunk hi k1 h5, ringNum_chunk hi k1 h5]
  refine ⟨⟨?_, ?_, inner_mono _ k4.le, (inner_mono _ k5).trans hall.le⟩, ?_⟩
  · rw [rimB_eq hc]; exact P656.boundary_nodup _ (disk_inj hc h4)
  · rw [rimB_eq hc, P656.boundary_length, hd, hsum]
  · rw [rimB_eq hc, hd]; exact k6

variable (W : Goal p ω h m A j0 G)
include W

/-- No dart of a caller above A carries a label. -/
theorem Goal.none_down {s : ℕ} (hF : P2181.Full p.scale F) (hu : Under (child n s) A) (H : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) (child n s) = some c → ∀ v ∈ Lb (F j), ∀ d ∈ range c.disk.dart, sideNumber d ≠ v) :
    Facts p.scale F G (Turn p.scale F G) := by
  refine W.off hF ?_
  have hoc : Occurs (mosaicRequests h) (child n s) := W.occurs.up hu
  filter_upwards [H, W.fresh, trace_pos W.gen.env (named_of_occurs hoc), trace_pos W.gen.env W.named] with j h1 h2 ⟨c, c1, _⟩ ⟨d, d1, _⟩ v hv hm
  rw [rimB_eq d1] at hm
  rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨w, ⟨s', rfl⟩, h3⟩
  · obtain ⟨t, h4, h5⟩ := slot_of hm
    exact h1 d d1 v hv t h4 h5
  · exact (Held.of_none c1 (h1 c c1)).fresh h3 d1 (h2 d d1) v hv hm

section same
variable (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n A i z e)
include hi hb

/-- The slice on the rim of the inside. -/
theorem inner_same : Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) G) := by
  have E := W.gen
  have hr : isRing (.chunk n ε a b) = true := rfl
  have hc : P1681.Cuts (.chunk n ε a b) := .inr ⟨n, ε, a, b, rfl⟩
  have hF := (P2181.slice_full E.env W.marks.slice hi hc (k := 1) (by omega)).1
  obtain ⟨y, hy, -, hy2⟩ := ring_limits W.marks.ready W.marks.slice W.marks.legal hi hc
  obtain ⟨j₀, h0⟩ := (E.env.set.legal.at hi).exists
  obtain ⟨-, -, -, -, tb, tab⟩ := P2135.chunk_cuts h0
  have ta : 0 ≤ mosaicTime m a := (cuts_nonneg (.inl rfl) h0).1
  have la := hy2 true a ta (tab.le.trans tb)
  have lb := hy2 true b (ta.trans tab.le) tb
  have lN := hy2 true .stop (zero_le_one.trans_eq rfl) (le_of_eq rfl)
  rw [show mosaicTime m .stop = 1 from rfl, mul_one] at lN
  obtain ⟨s, key⟩ := inner_arc E.env hi hb W.named
  have sub : ∀ t : MosaicTime, (∀ᶠ j in atTop, ringNum (p.finite j ω) (p.scale j) h m true i t ≤ ringNum (p.finite j ω) (p.scale j) h m true i .stop) →
      Tendsto (fun j => (ringNum (p.finite j ω) (p.scale j) h m true i t : ℝ) / p.scale j) atTop (𝓝 (y * mosaicTime m t)) →
      Tendsto (fun j => ((ringNum (p.finite j ω) (p.scale j) h m true i .stop - ringNum (p.finite j ω) (p.scale j) h m true i t : ℕ) : ℝ) / p.scale j) atTop (𝓝 (y - y * mosaicTime m t)) := fun t h1 h2 =>
    (lN.sub h2).congr' (h1.mono fun j hj => by dsimp only; rw [Nat.cast_sub hj, sub_div])
  have ab := mul_lt_mul_of_pos_left tab hy
  cases s with
  | left =>
    simp only [ite_true] at key
    refine back_facts (B := fun j => rimB (p.finite j ω) A) W.scale hF lN la lb ab (fun h1 => ?_) ?_
    · filter_upwards [ring_state E.env hi hr] with j ⟨c, z, e, s, runs, _, _, h3, _, _, _, h7, _⟩
      rw [ringNum_chunk hi h3 h7, (mul_eq_zero.1 h1).resolve_left hy.ne', mul_zero, Nat.floor_zero]
      simp [innerBefore]
    · filter_upwards [key, W.list] with j ⟨⟨k1, k2, k3, k4⟩, k5⟩ k6
      exact ⟨k1, k2, k3, k4, k5, k6⟩
  | right =>
    simp only [reduceCtorEq, ite_false] at key
    refine back_facts (B := fun j => rimB (p.finite j ω) A) W.scale hF lN (sub b (key.mono fun j hj => hj.1.2.2.2) lb) (sub a (key.mono fun j hj => hj.1.2.2.1.trans hj.1.2.2.2) la) (by linarith) (fun h1 => ?_) ?_
    · have h2 : mosaicTime m b = 1 := mul_left_cancel₀ hy.ne' (by linarith)
      refine .of_forall fun j => ?_
      have : ringNum (p.finite j ω) (p.scale j) h m true i b = ringNum (p.finite j ω) (p.scale j) h m true i .stop := by
        unfold ringNum; rw [h2]; rfl
      rw [this, Nat.sub_self]
    · filter_upwards [key, W.list] with j ⟨⟨k1, k2, k3, k4⟩, k5⟩ k6
      exact ⟨k1, k2, by omega, Nat.sub_le _ _, k5, k6⟩
end same

/-- **The inner side.** -/
theorem inner_facts (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) :
    Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) G) := by
  have E := W.gen.env
  have hr : isRing (.chunk n ε a b) = true := rfl
  have hj : (MosaicRequest.chunk n ε a b).isJump = true := rfl
  have hF := (P2181.slice_full E W.marks.slice hi (.inr ⟨n, ε, a, b, rfl⟩) (k := 1) (by omega)).1
  have T := typ_of E.set
  have hn : Named (mosaicRequests h) n := jump_named E hi hj
  have w0 : IsLab (mosaicRequests h) n (.first i) := ⟨_, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E hi hj
  have off : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧
      ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)), v ∉ z.disk.boundary ∧
        ∃ d ∈ range z.disk.dart, d ∈ At (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) ∧ sideNumber d = v := by
    filter_upwards [inner_mem E hi hr] with j ⟨c, z, e, h1, h2, h3⟩
    refine ⟨c, z, h1, h2.1, fun v hv => ⟨(h3 v hv).1, ?_⟩⟩
    obtain ⟨d, h4, h5⟩ := (h3 v hv).2
    have h6 := child_at h1 h2.2 h4
    obtain ⟨z', e', h7, -, h8, -⟩ := id h6
    cases h2.1.symm.trans h7
    exact ⟨d, h8, h6, h5⟩
  by_cases e2 : ∃ s, Under (child n s) A
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (child n s) := W.occurs.up hu
    have far : (∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j ≠ birthStep (p.finite j ω) n s) →
        Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) G) := by
      intro k
      refine W.none_down hF hu ?_
      filter_upwards [off, k] with j ⟨c, z, h1, h2, h3⟩ h6 c' h7 v hv d hd e
      obtain ⟨e', c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨-, d', -, h9, h10⟩ := h3 _ hv
      obtain rfl := P656.sideNumber_injective (h10.trans e.symm)
      exact Set.disjoint_left.mp (at_disj h1 h6) h9 (k2 hd)
    rcases order T hn (u := .first i) (w := .birth s) w0 hoc with k | k | k
    · exact far (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; dsimp only [MosaicRequest.address] at b; omega)
    · have hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (child n s) i z e := by
        filter_upwards [k, V, trace_pos E (named_of_occurs hoc)] with j a b ⟨d, hd, _⟩
        change _ = birthStep _ _ _ at a
        have h1 : stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := by dsimp only [MosaicRequest.address] at b; omega
        obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
        obtain ⟨z, hz, -⟩ := step_data h2 h3
        exact ⟨z, e, ⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩
      by_cases hA : child n s = A
      · exact inner_same W hi (hA ▸ hb)
      · refine W.apart hF (named_of_occurs hoc) hA ?_ ?_
        · filter_upwards [hb, ring_state E hi hr] with j ⟨z, e, h1, c, h2, h3⟩ ⟨_, z', e', s', runs, _, _, h4, _, _, _, h5, _⟩ c' h6
          cases h1.2.symm.trans h4.2
          cases h3.symm.trans h6
          simp only [detachedCaller, h5]
          rfl
        · obtain ⟨s', key⟩ := inner_arc E hi hb (named_of_occurs hoc)
          filter_upwards [key] with j ⟨⟨k1, k2, k3, k4⟩, k5⟩ v hv
          rw [k5] at hv
          exact arc_mem_back k2 (by split_ifs <;> omega) hv
    · exact far (by filter_upwards [k, V] with j a b; change birthStep _ _ _ < _ at a; dsimp only [MosaicRequest.address] at b; omega)
  · refine W.off hF ?_
    filter_upwards [off, sit_ev T, E.adm, trace_pos E W.named] with j ⟨c, z, h1, h2, h3⟩ S hA ⟨d', d1, _⟩ v hv hm
    rw [rimB_eq d1] at hm
    obtain ⟨h4, d, h5, h6, rfl⟩ := h3 v hv
    rcases new_seen S (births_of S (adm_of hA).unique) hn W.named h2 h5 h4 (P874.requestState_zero d1) hm with ⟨_, h7⟩ | k
    · exact Nat.not_lt_zero _ h7
    · exact e2 k

end CriticalFK.P2266

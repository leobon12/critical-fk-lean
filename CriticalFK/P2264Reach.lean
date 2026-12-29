import CriticalFK.P2264Own

/-! P2264, part 8: what a passage or a remaining cell reads of the labels of a slice at its first cut (`Goal`): nothing at all; at the start of a caller the left list is `Tap`; else `Point`.
The case distinctions are those of `P1648Reach`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2254
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

def Goal (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  Apart p ω h m S n t ∨ (t = .start ∧ Tap p.scale (SlotAt p ω h m S n .start .left)) ∨ (t ≠ .start ∧ Point p ω h m S n t)

/-- The first cut of a passage or remaining cell. -/
def First (t : MosaicTime) : Prop := t = .start ∨ (∃ lo hi k, t = .mark lo hi k) ∨ ∃ i, t = .afterJump i

variable (Z : Sure p ω h m)
include Z

/-- A cut which is not the start comes later. -/
theorem first_pos {t : MosaicTime} (ht : IsCut h n t) (h1 : First t) (h0 : t ≠ .start) : ∀ᶠ j in atTop, 0 < stp p ω h m n t j := by
  rcases h1 with rfl | ⟨lo, hi, k, rfl⟩ | ⟨i, rfl⟩
  · exact (h0 rfl).elim
  · obtain ⟨j, hv⟩ := (cut_valid (Z.gen.env.adm.mono fun j hj => hj.2.1) ht).exists
    have pos : 0 < mosaicTime m (.mark lo hi k) := hv.1.1.trans_lt hv.1.2.2.1
    filter_upwards [((P1153.T_atTop Z.gen.scale).atTop_mul_const pos).eventually_ge_atTop 1] with j hj
    exact Nat.floor_pos.2 hj
  · obtain ⟨r, hi, ha, hj⟩ := req_of Z (.inr ht)
    exact (jump_ev Z.gen.env hi ha hj).mono fun j ⟨_, _, _, _, _, _, _, h, _⟩ => by omega

omit Z [MeasurableSpace Ω] in
theorem plain_or {t : MosaicTime} (h1 : First t) (h0 : t ≠ .start) : Plain t ∨ ∃ i, t = .afterJump i := by
  rcases h1 with rfl | ⟨lo, hi, k, rfl⟩ | h1
  · exact (h0 rfl).elim
  · exact .inl trivial
  · exact .inr h1

variable {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

theorem of_rim (one : Once S) (W : Eater p ω h m i' r' t') (hT : First t') {b : S12.Address} (R : RimC p ω h m S b) (hu : Under b r'.address) : Goal p ω h m S r'.address t' := by
  have R' := R.down Z one hu W.get W.cen W.fre .refl
  by_cases h0 : t' = .start
  · exact .inr (.inl ⟨h0, R'.left Z one⟩)
  · exact .inr (.inr ⟨h0, (R'.base Z one).point Z W.cut W.live (first_pos Z W.cut hT h0) (plain_or hT h0)⟩)

/-- **Labels on the rim of a root.** -/
theorem root_goal (one : Once S) (W : Eater p ω h m i' r' t') (hT : First t') (hn : n = [] ∨ n = [0]) (R : RimC p ω h m S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) : Goal p ω h m S r'.address t' := by
  by_cases hu : Under n r'.address
  · exact of_rim Z one W hT R hu
  · have E := Z.gen.env
    refine .inl ?_
    have hN : Named (mosaicRequests h) n := hn.elim .inl fun h => .inr (.inl h)
    filter_upwards [hs, sit_ev (typ_of E.set), E.adm, trace_pos E hN, trace_pos E W.named] with j h1 S hA ⟨c, h2, h3⟩ ⟨c', h4, _⟩ y hy v hv hm
    have h5 := h1 v hv
    rw [rimB_eq h2] at h5
    obtain ⟨d, hd, e⟩ := mem_name h2 (P874.requestState_zero h2) h5
    obtain ⟨d', hd', e'⟩ := mem_name h4 hy hm
    obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
    rcases nest S (births_of S (adm_of hA).unique) hN W.named with k | ⟨s, k⟩ | ⟨s, k⟩ | k
    · exact hu (k ▸ .refl)
    · exact hu (.head ⟨s, rfl⟩ k)
    · have := k.length.1
      rw [P873.child_length] at this
      rcases hn with rfl | rfl
      · simp at this
      · have hl := k.length
        simp only [List.length_cons, List.length_nil] at this
        have h0 : r'.address = [] := List.length_eq_zero_iff.1 (by omega)
        rw [h0] at hd'
        exact Set.disjoint_left.mp (roots_disjoint S) hd' hd
    · exact Set.disjoint_left.mp k hd hd'

section jump
variable {i0 : ℕ} {r0 : MosaicRequest} (hi : (mosaicRequests h)[i0]? = some r0) (hj : r0.isJump = true)
include hi hj

/-- **The outer side of a slice.** -/
theorem outer_goal (W : Eater p ω h m i' r' t') (hT : First t') (B : Base p ω h m S r0.address (.afterJump i0)) (Q : Point p ω h m S r0.address (.afterJump i0))
    (mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) r0.address = some c ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some z ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.afterJump i0) j) = some w ∧
      stp p ω h m r0.address (.afterJump i0) j = stp p ω h m r0.address (.beforeJump i0) j + 1 ∧
      ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary) (one : Once S) : Goal p ω h m S r'.address t' := by
  have E := Z.gen.env
  have hP := Z.gen.scale
  have T := typ_of E.set
  have hn := jump_named E hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.last i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E hi hj
  by_cases e1 : r'.address = r0.address
  · have ev : ∀ᶠ j in atTop, vl p ω h m r0.address (.first i') j = stp p ω h m r0.address t' j := by
      filter_upwards [W.first] with j hj
      rw [vl, P1514.val, firstAt_eq W.get, ← hj, e1]
    have hl' := W.live
    have hc' := W.cut
    rw [e1] at hl' hc'
    have ne : (∀ᶠ j in atTop, stp p ω h m r0.address (.afterJump i0) j ≤ stp p ω h m r0.address t' j) → t' ≠ .start := by
      rintro k rfl
      obtain ⟨j, a, b⟩ := (k.and V).exists
      have : stp p ω h m r0.address .start j = 0 := rfl
      omega
    rcases order T hn (u := .last i0) (w := .first i') w0 ⟨r', e1 ▸ W.work⟩ with k | k | k
    · have h1 : ∀ᶠ j in atTop, stp p ω h m r0.address (.afterJump i0) j < stp p ω h m r0.address t' j := by filter_upwards [k, ev, V] with j a b c; omega
      have h0 := ne (h1.mono fun j hj => hj.le)
      rw [e1]
      exact .inr (.inr ⟨h0, B.point Z hc' hl' h1 (plain_or hT h0)⟩)
    · have h1 : ∀ᶠ j in atTop, stp p ω h m r0.address (.afterJump i0) j = stp p ω h m r0.address t' j := by filter_upwards [k, ev, V] with j a b c; omega
      have h0 := ne (h1.mono fun j hj => hj.le)
      rw [e1]
      have same : ∀ s, ∀ᶠ j in atTop, ∀ c d, SlotAt p ω h m S r0.address (.afterJump i0) s j c d ↔ SlotAt p ω h m S r0.address t' s j c d := fun s => by
        filter_upwards [h1] with j hj c d
        unfold SlotAt AtS; rw [hj]
      obtain ⟨s, Q1, Q2⟩ := Q
      exact .inr (.inr ⟨h0, s, Q1.congr hP ⟨1, one_pos, (same s).mono fun j hj c d _ _ => hj c d⟩, fun s' hs' => (Q2 s' hs').congr hP ⟨1, one_pos, (same s').mono fun j hj c d _ _ => hj c d⟩⟩)
    · refine .inl ?_
      filter_upwards [mem, k, W.first, sit_ev T, V] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 S ⟨_, v2, v3⟩ y hy v hv hm
      refine (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [v2, vl, P1514.val, firstAt_eq W.get] at h6
      omega
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    refine of_rim Z one W hT (b := P873.child r0.address s) ?_ hu
    rcases order T hn (u := .last i0) (w := .birth s) w0 hoc with k | k | k
    · exact B.kid Z W.get W.cen W.fre hu (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega)
    · exact B.kid Z W.get W.cen W.fre hu (by filter_upwards [k, V] with j a b; change _ = birthStep _ _ _ at a; omega)
    · refine .none ?_
      filter_upwards [mem, k, trace_pos E (named_of_occurs hoc), V] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩ h9
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨d', hd', h10⟩ := slot_of (h5 _ hm).1
      obtain rfl := P656.sideNumber_injective h10
      change birthStep _ _ _ < _ at h6
      exact Set.disjoint_left.mp (at_st h1 (by omega)) (k2 hd) ⟨w, h3, hd'⟩
  · refine .inl ?_
    filter_upwards [mem, sit_ev T, E.adm, trace_pos E W.named] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn W.named with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

/-- **The inner side of a slice.** -/
theorem inner_goal (W : Eater p ω h m i' r' t') (hT : First t')
    (R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r0.address n' i0 z e) → RimC p ω h m S n')
    (mem : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r0.address = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 z e ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ Set.range e.child.dart, sideNumber d = v) (one : Once S) : Goal p ω h m S r'.address t' := by
  have E := Z.gen.env
  have T := typ_of E.set
  have hn := jump_named E hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.first i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E hi hj
  have off : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) r0.address = some c ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some z ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ Set.range z.disk.dart, d ∈ At (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) ∧ sideNumber d = v := by
    filter_upwards [mem] with j ⟨c, z, e, h1, h2, h3⟩
    refine ⟨c, z, h1, h2.1, fun v hv => ⟨(h3 v hv).1, ?_⟩⟩
    obtain ⟨d, h4, h5⟩ := (h3 v hv).2
    have h6 := child_at h1 h2.2 h4
    obtain ⟨z', e', h7, -, h8, -⟩ := id h6
    cases h2.1.symm.trans h7
    exact ⟨d, h8, h6, h5⟩
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    refine of_rim Z one W hT (b := P873.child r0.address s) ?_ hu
    have far : (∀ᶠ j in atTop, stp p ω h m r0.address (.beforeJump i0) j ≠ birthStep (p.finite j ω) r0.address s) → RimC p ω h m S (P873.child r0.address s) := by
      intro k
      refine .none ?_
      filter_upwards [off, k, trace_pos E (named_of_occurs hoc)] with j ⟨c, z, h1, h2, h3⟩ h6 ⟨c', h7, h8⟩
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨-, d', -, h9, h10⟩ := h3 _ hm
      obtain rfl := P656.sideNumber_injective h10
      exact Set.disjoint_left.mp (at_disj h1 h6) h9 (k2 hd)
    rcases order T hn (u := .first i0) (w := .birth s) w0 hoc with k | k | k
    · exact far (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega)
    · refine R _ (named_of_occurs hoc) ?_
      filter_upwards [k, V, trace_pos E (named_of_occurs hoc)] with j a b ⟨d, hd, _⟩
      change _ = birthStep _ _ _ at a
      have h1 : stp p ω h m r0.address (.beforeJump i0) j = birthStep (p.finite j ω) r0.address s := by omega
      obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
      obtain ⟨z, hz, -⟩ := step_data h2 h3
      exact ⟨z, e, ⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩
    · exact far (by filter_upwards [k, V] with j a b; change birthStep _ _ _ < _ at a; omega)
  · refine .inl ?_
    filter_upwards [off, sit_ev T, E.adm] with j ⟨c, z, h1, h2, h3⟩ S hA y hy v hv hm
    obtain ⟨h4, d, h5, h6, rfl⟩ := h3 v hv
    rcases new_seen S (births_of S (adm_of hA).unique) hn W.named h2 h5 h4 hy hm with ⟨k, h7⟩ | k
    · obtain ⟨d', h8, h9⟩ := slot_of hm
      obtain rfl := P656.sideNumber_injective h9
      rw [k] at hy h7
      exact Set.disjoint_left.mp (at_st h1 h7) h6 ⟨y, hy, h8⟩
    · exact e2 k
end jump

/-- **Every slice, every passage or remaining cell.** -/
theorem slice_goal {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2)
    (one : Once fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (W : Eater p ω h m i' r' t') (hT : First t') :
    Goal p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := by
  have E := Z.gen.env
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    interval_cases k
    · exact root_goal Z one W hT (.inl rfl) (blue_c Z hi) (blue_rim E hi).2
    · exact root_goal Z one W hT (.inr rfl) (red_c Z hi) (red_rim E hi).2
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  have hj := (ring_jump hring).1
  interval_cases k
  · exact outer_goal Z hi hj W hT (own_base Z hi hring) (own_point Z hi hring) (outer_mem E hi hring) one
  · exact inner_goal Z hi hj W hT (fun n' hn' hb => inner_c Z hi hring hn' hb) (inner_mem E hi hring) one

end CriticalFK.P2264

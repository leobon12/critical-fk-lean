import CriticalFK.P2265Side
import CriticalFK.P1648Reach

/-! P2265, part 5: what a passage or remaining cell reads of the labels of a slice, for every caller (`Seen1`: no common label, or `Look`). The case distinctions are those of `P1647Chain` and `P1648Reach`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2265
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648 P2254
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

def Seen1 (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop :=
  Apart p ω h m S n t ∨ Look p ω h m S n t

variable (E : Gen p ω h m)
include E

/-- The rim of a named child. -/
theorem kid_rim {s j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a)
    (hu : Under (P873.child n s) r0.address)
    (A : ∀ i, Live p ω h m n (.beforeJump i) → (∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s) → Cuts p ω h m S n (.beforeJump i)) :
    RL p ω h m S (P873.child n s) := by
  have T := typ_of E.env.set
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T E.env.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ P1514.OfKind true s) := by
    filter_upwards [hb, trace_pos E.env (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨z, e, ⟨⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩, h5⟩
  have hl : Live p ω h m n (.beforeJump i) := by
    filter_upwards [born] with j ⟨z, e, ⟨⟨h1, h2⟩, c, h3, _⟩, _⟩
    exact ⟨c, z, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  refine rim_child E hi ha hjmp (A i hl hb) (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E.env (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : P1514.OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- A line of children from a rim. -/
theorem RL.down {b : S12.Address} (hu : Under b n') (A : RL p ω h m S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : RL p ω h m S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    exact kid_rim E hj h0 hf hr fun i hl _ => (ih (.head ⟨s, rfl⟩ hr)).cuts E hl

variable {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}

theorem of_rim (one : Once S) (W : Eater p ω h m i' r' t') {b : S12.Address} (R : RL p ω h m S b) (hu : Under b r'.address) : Seen1 p ω h m S r'.address t' :=
  .inr ((R.down E hu W.get W.cen W.fre .refl).look E one W.cut)

/-- **Labels on the rim of a root.** -/
theorem root_seen (one : Once S) (W : Eater p ω h m i' r' t') (hn : n = [] ∨ n = [0]) (R : RL p ω h m S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) : Seen1 p ω h m S r'.address t' := by
  have hN : Named (mosaicRequests h) n := hn.elim .inl fun h => .inr (.inl h)
  by_cases hu : Under n r'.address
  · exact of_rim E one W R hu
  refine .inl ?_
  filter_upwards [hs, sit_ev (typ_of E.env.set), E.env.adm, trace_pos E.env hN, trace_pos E.env W.named] with j h1 S hA ⟨c, h2, h3⟩ ⟨c', h4, _⟩ y hy v hv hm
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
theorem outer_seen (W : Eater p ω h m i' r' t') (A : Side1 p ω h m S r0.address (.afterJump i0))
    (mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) r0.address = some c ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some z ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.afterJump i0) j) = some w ∧
      stp p ω h m r0.address (.afterJump i0) j = stp p ω h m r0.address (.beforeJump i0) j + 1 ∧
      ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary) (one : Once S) : Seen1 p ω h m S r'.address t' := by
  have T := typ_of E.env.set
  have hn := jump_named E.env hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.last i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E.env hi hj
  by_cases e1 : r'.address = r0.address
  · rcases order T hn (u := .last i0) (w := .first i') w0 ⟨r', e1 ▸ W.work⟩ with k | k | k
    rotate_right
    · refine .inl ?_
      filter_upwards [mem, k, W.first, sit_ev T, V] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 S ⟨_, v2, v3⟩ y hy v hv hm
      refine (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [v2, vl, P1514.val, firstAt_eq W.get] at h6
      omega
    all_goals
      refine .inr ?_
      have ev : ∀ᶠ j in atTop, vl p ω h m r0.address (.first i') j = stp p ω h m r'.address t' j := W.first.mono fun j hj => by
        rw [vl, P1514.val, firstAt_eq W.get, hj]
      have hl' := W.live
      rw [e1] at ev hl' ⊢
      refine (A.move hl' ?_).look
      first
        | exact .inl (by filter_upwards [k, ev, V] with j a b c; omega)
        | exact .inr (by filter_upwards [k, ev, V] with j a b c; omega)
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    refine of_rim E one W (b := P873.child r0.address s) ?_ hu
    rcases order T hn (u := .last i0) (w := .birth s) w0 hoc with k | k | k
    · exact kid_rim E W.get W.cen W.fre hu fun i hl hb => (A.move hl (.inl (by filter_upwards [k, V, hb] with j a b c; change _ < birthStep _ _ _ at a; omega))).cuts E
    · exact kid_rim E W.get W.cen W.fre hu fun i hl hb => (A.move hl (.inr (by filter_upwards [k, V, hb] with j a b c; change _ = birthStep _ _ _ at a; omega))).cuts E
    · refine .none E ?_
      filter_upwards [mem, k, trace_pos E.env (named_of_occurs hoc), V] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩ h9
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨d', hd', h10⟩ := slot_of (h5 _ hm).1
      obtain rfl := P656.sideNumber_injective h10
      change birthStep _ _ _ < _ at h6
      exact Set.disjoint_left.mp (at_st h1 (by omega)) (k2 hd) ⟨w, h3, hd'⟩
  · refine .inl ?_
    filter_upwards [mem, sit_ev T, E.env.adm, trace_pos E.env W.named] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn W.named with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

/-- **The inner side of a slice.** -/
theorem inner_seen (W : Eater p ω h m i' r' t')
    (R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r0.address n' i0 z e) → RL p ω h m S n')
    (mem : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r0.address = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 z e ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v) (one : Once S) : Seen1 p ω h m S r'.address t' := by
  have T := typ_of E.env.set
  have hn := jump_named E.env hi hj
  have w0 : IsLab (mosaicRequests h) r0.address (.first i0) := ⟨r0, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E.env hi hj
  have off : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) r0.address = some c ∧
      mosaicState (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) = some z ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ range z.disk.dart, d ∈ At (p.finite j ω) r0.address (stp p ω h m r0.address (.beforeJump i0) j) ∧ sideNumber d = v := by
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
    refine of_rim E one W (b := P873.child r0.address s) ?_ hu
    have far : (∀ᶠ j in atTop, stp p ω h m r0.address (.beforeJump i0) j ≠ birthStep (p.finite j ω) r0.address s) → RL p ω h m S (P873.child r0.address s) := by
      intro k
      refine .none E ?_
      filter_upwards [off, k, trace_pos E.env (named_of_occurs hoc)] with j ⟨c, z, h1, h2, h3⟩ h6 ⟨c', h7, h8⟩
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨-, d', -, h9, h10⟩ := h3 _ hm
      obtain rfl := P656.sideNumber_injective h10
      exact Set.disjoint_left.mp (at_disj h1 h6) h9 (k2 hd)
    rcases order T hn (u := .first i0) (w := .birth s) w0 hoc with k | k | k
    · exact far (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega)
    · refine R _ (named_of_occurs hoc) ?_
      filter_upwards [k, V, trace_pos E.env (named_of_occurs hoc)] with j a b ⟨d, hd, _⟩
      change _ = birthStep _ _ _ at a
      have h1 : stp p ω h m r0.address (.beforeJump i0) j = birthStep (p.finite j ω) r0.address s := by omega
      obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
      obtain ⟨z, hz, -⟩ := step_data h2 h3
      exact ⟨z, e, ⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩
    · exact far (by filter_upwards [k, V] with j a b; change birthStep _ _ _ < _ at a; omega)
  · refine .inl ?_
    filter_upwards [off, sit_ev T, E.env.adm] with j ⟨c, z, h1, h2, h3⟩ S hA y hy v hv hm
    obtain ⟨h4, d, h5, h6, rfl⟩ := h3 v hv
    rcases new_seen S (births_of S (adm_of hA).unique) hn W.named h2 h5 h4 hy hm with ⟨k, h7⟩ | k
    · obtain ⟨d', h8, h9⟩ := slot_of hm
      obtain rfl := P656.sideNumber_injective h9
      rw [k] at hy h7
      exact Set.disjoint_left.mp (at_st h1 h7) h6 ⟨y, hy, h8⟩
    · exact e2 k
end jump

end CriticalFK.P2265

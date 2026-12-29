import CriticalFK.P2268Child
import CriticalFK.P2264Reach
import CriticalFK.P2254Chain
import CriticalFK.P2181Eat

/-! P2268, part 5: the root of the rim of the caller of a passage or terminal, for the labels of a slice (`slice_root`) and of a passage (`pass_root`): near it the labels are one run or none, or the root has the number 0 only (red side, inner side of a ring).
The case distinctions are those of `P1648Reach` and `P2264Reach`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2268
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2264
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem root_none (H : ∀ᶠ j in atTop, ∀ k d, ¬ Rel (rimB (p.finite j ω) n) (S j) k d) : Root p ω S n := .inr (H.mono fun _ h _ h1 => (h _ _ h1).elim)

/-- No label on the first boundary. -/
theorem root_apart (hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length) (H : Apart p ω h m S n .start) : Root p ω S n := by
  refine root_none ?_
  filter_upwards [H, hc] with j a ⟨c, h1, h2⟩ k d ⟨q, v, e, _, _, h4, h5⟩
  obtain ⟨z', R, k6⟩ := rim_of h1 h2
  rw [rimB_eq h1, ← k6] at h4
  exact a _ R.state v (List.mem_map.2 ⟨_, h5, rfl⟩) (List.mem_of_getElem? h4)

/-- A side which runs against the rim. -/
theorem back_root {T : List (ℕ × ℕ)} {B : List ℕ} (hB : B.Nodup) {N u w : ℕ} (hN : B.length = N) (hw : w ≤ N) (hS : T = (arc B (fun r => (N - r) % N) u w).zipIdx) {d : ℤ} (H : Rel B T 0 d) : d = 0 := by
  have := (back_rel hB hN hw hS 0 d).1 H
  omega

variable {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime} (Z : Sure p ω h m) (W : Eater p ω h m i' r' t')
include Z W

/-- **A root.** -/
theorem root_root (one : Once S) (hn : n = [] ∨ n = [0]) (R : RimC p ω h m S n) (H : Root p ω S n)
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n) : Root p ω S r'.address := by
  by_cases hu : Under n r'.address
  · exact root_down Z one R H W.get W.cen W.fre hu
  have E := Z.gen.env
  have hN : Named (mosaicRequests h) n := hn.elim .inl fun h => .inr (.inl h)
  refine root_apart (h := h) (m := m) (trace_pos E W.named) ?_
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

/-- **Labels which a piece from a to b of a caller makes on its own boundary.** The children born at b or later are given (`kid`). -/
theorem root_own {i0 : ℕ} {r0 : MosaicRequest} (hr : IsLab (mosaicRequests h) r0.address (.last i0)) (hn : Named (mosaicRequests h) r0.address) {a b : ℕ → ℕ}
    (hb : ∀ᶠ j in atTop, vl p ω h m r0.address (.last i0) j = b j) (one : Once S)
    (mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) r0.address = some c ∧ mosaicState (p.finite j ω) r0.address (a j) = some z ∧
      mosaicState (p.finite j ω) r0.address (b j) = some w ∧ a j ≤ b j ∧ ∀ v ∈ Lb (S j), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary)
    (kid : ∀ s, Under (P873.child r0.address s) r'.address → ((∀ᶠ j in atTop, b j < birthStep (p.finite j ω) r0.address s) ∨ ∀ᶠ j in atTop, b j = birthStep (p.finite j ω) r0.address s) →
      RimC p ω h m S (P873.child r0.address s) ∧ Tap p.scale fun j k d => Rel (rimB (p.finite j ω) (P873.child r0.address s)) (S j) k d) : Root p ω S r'.address := by
  have E := Z.gen.env
  have T := typ_of E.set
  by_cases e2 : ∃ s, Under (P873.child r0.address s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child r0.address s) := (occurs_of W.get W.cen).up hu
    have fin := fun K : RimC p ω h m S (P873.child r0.address s) ∧ Tap p.scale fun j k d => Rel (rimB (p.finite j ω) (P873.child r0.address s)) (S j) k d =>
      root_down Z one K.1 (.inl K.2) W.get W.cen W.fre hu
    refine fin ?_
    rcases order T hn (u := .last i0) (w := .birth s) hr hoc with k | k | k
    · exact kid s hu (.inl (by filter_upwards [k, hb] with j a b; change _ < birthStep _ _ _ at a; omega))
    · exact kid s hu (.inr (by filter_upwards [k, hb] with j a b; change _ = birthStep _ _ _ at a; omega))
    · refine none_both ?_
      filter_upwards [mem, k, trace_pos E (named_of_occurs hoc), hb] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩ h9
      refine ⟨c', h7, h8, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨d', hd', h10⟩ := slot_of (h5 _ hm).1
      obtain rfl := P656.sideNumber_injective h10
      change birthStep _ _ _ < _ at h6
      exact Set.disjoint_left.mp (at_st h1 (by omega)) (k2 hd) ⟨w, h3, hd'⟩
  · refine root_apart (h := h) (m := m) (trace_pos E W.named) ?_
    filter_upwards [mem, sit_ev T, E.adm, trace_pos E W.named] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn W.named with k | k | k | k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 h4 hy (.inl ⟨k.symm, Nat.zero_le _⟩) (h5 v hv).1 hm)
    · exact e2 k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 h4 hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

/-- **The inside of a ring.** -/
theorem root_inner {i0 : ℕ} {r0 : MosaicRequest} (hi : (mosaicRequests h)[i0]? = some r0) (hj : r0.isJump = true)
    (R : ∀ n', Named (mosaicRequests h) n' → (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r0.address n' i0 z e) → RimC p ω h m S n' ∧ Root p ω S n')
    (mem : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r0.address = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m r0.address i0 z e ∧
      ∀ v ∈ Lb (S j), v ∉ z.disk.boundary ∧ ∃ d ∈ Set.range e.child.dart, sideNumber d = v) (one : Once S) : Root p ω S r'.address := by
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
    have fin := fun K : RimC p ω h m S (P873.child r0.address s) ∧ Root p ω S (P873.child r0.address s) => root_down Z one K.1 K.2 W.get W.cen W.fre hu
    refine fin ?_
    have far : (∀ᶠ j in atTop, stp p ω h m r0.address (.beforeJump i0) j ≠ birthStep (p.finite j ω) r0.address s) → RimC p ω h m S (P873.child r0.address s) ∧ Root p ω S (P873.child r0.address s) := by
      intro k
      refine (fun K => ⟨K.1, .inl K.2⟩) (none_both ?_)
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
  · refine root_apart (h := h) (m := m) (trace_pos E W.named) ?_
    filter_upwards [off, sit_ev T, E.adm] with j ⟨c, z, h1, h2, h3⟩ S hA y hy v hv hm
    obtain ⟨h4, d, h5, h6, rfl⟩ := h3 v hv
    rcases new_seen S (births_of S (adm_of hA).unique) hn W.named h2 h5 h4 hy hm with ⟨k, h7⟩ | k
    · obtain ⟨d', h8, h9⟩ := slot_of hm
      obtain rfl := P656.sideNumber_injective h9
      rw [k] at hy h7
      exact Set.disjoint_left.mp (at_st h1 h7) h6 ⟨y, hy, h8⟩
    · exact e2 k

/-- **The labels of a passage at the root of a rim.** -/
theorem pass_root {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (hu : Plain u) (s0 : F14.Side)
    (one : Once fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) : Root p ω (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address := by
  have E := Z.gen.env
  have hnc : ¬ IsCentral (.sweep n t u) := by rintro ⟨_, _, h⟩; cases h
  refine root_own Z W (r0 := .sweep n t u) (i0 := i0) (a := stp p ω h m n t) (b := stp p ω h m n u) ⟨_, hi, rfl, .inl rfl⟩ (named_of_occurs (occurs_of hi hnc))
    (.of_forall fun j => by rw [vl, P1514.val]; exact lastAt_eq hi) one ?_ fun s hs ho => kid_of Z hi s0 hu W.get W.cen W.fre hs ho
  filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
  refine ⟨c, z, w, h1, h3, h4, h5.le, fun v hv => ?_⟩
  rw [newLabels_eq h3 h4] at hv
  obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
  obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
  refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
  rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
  · exact .inl h9
  · exact .inr (.inr ⟨s0, k, h9⟩)

/-- **The labels of a slice at the root of a rim.** -/
theorem slice_root {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2)
    (one : Once fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) : Root p ω (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address := by
  have E := Z.gen.env
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    interval_cases k
    · refine root_root Z W one (.inl rfl) (blue_c Z hi) ?_ (blue_rim E hi).2
      refine .inr ?_
      filter_upwards [central_ev E hi, E.set.legal.at hi] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv d hd
      obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
      have g : ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ (rimB (p.finite j ω) []).length := by
        rw [rimB_eq h1, P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact k2
      have := (fwd_rel (rimB_eq h1 ▸ P656.boundary_nodup _ (disk_inj h1 h3)) g (by rw [rimB_eq h1, h2]; exact k3) 0 d).1 hd
      omega
    · refine root_root Z W one (.inr rfl) (red_c Z hi) ?_ (red_rim E hi).2
      refine .inr ?_
      filter_upwards [central_ev E hi, E.set.legal.at hi, palm_blue E.set.ready] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv hb d hd
      obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
      rw [rimB_eq h4] at hd
      exact back_root (P656.boundary_nodup _ (disk_inj h4 h6)) (by rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]) ((inner_mono _ k2).trans hb.2.2.le) (by rw [h5]; exact k3) hd
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  have hj := (ring_jump hring).1
  have V := jump_vl E hi hj
  interval_cases k
  · refine root_own Z W (r0 := r) (i0 := i) (a := stp p ω h m r.address (.beforeJump i)) (b := stp p ω h m r.address (.afterJump i)) ⟨r, hi, rfl, .inr (.inl hj)⟩ (jump_named E hi hj)
      ?_ one ?_ fun s hs ho => base_kid Z (own_base Z hi hring) W.get W.cen W.fre hs (ho.elim (fun h => h.mono fun _ h => h.le) fun h => h.mono fun _ h => h.le)
    · filter_upwards [V] with j a; omega
    · filter_upwards [outer_mem E hi hring] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
      exact ⟨c, z, w, h1, h2, h3, by omega, h5⟩
  · refine root_inner Z W hi hj (fun n' hn' hb => ⟨inner_c Z hi hring hn' hb, ?_⟩) (inner_mem E hi hring) one
    obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hring
    refine .inr ?_
    filter_upwards [hb, E.set.legal.at hi, trace_pos E hn'] with j ⟨z, e, h1⟩ hv ⟨c, h3, h4⟩ d hd
    obtain ⟨z', e', s', runs, k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hring hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    obtain ⟨-, c0, hc0, hc⟩ := h1
    cases h3.symm.trans hc
    have hd' : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((step_lengths k1.1 k1.2).2 s' runs k3).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s' runs k1.1 k1.2 k3).2.1
    rw [rimB_eq hc, hd'] at hd
    refine back_root (hd' ▸ P656.boundary_nodup _ (disk_inj hc h4)) (by rw [P656.boundary_length, hsum]) ?_ k6 hd
    have := (inner_mono (facePanel (p.finite j ω).2.1 z e) k5).trans hall.le
    split_ifs <;> omega

end CriticalFK.P2268
#print axioms CriticalFK.P2268.slice_root
#print axioms CriticalFK.P2268.pass_root

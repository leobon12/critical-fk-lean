import CriticalFK.P1648Read
import CriticalFK.P1647Chain

/-! P1648: the labels created by a slice of the central ring are arcs on the rims of the two roots; those on the inner side of a slice of a
designated ring are arcs on the rim of the inside. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1648
open I01 S08 S03 P799 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)

theorem arc_mem {B : List ℕ} {f : ℕ → ℕ} {u w v : ℕ} (h : ∀ r, r < w → f r < B.length) (hv : v ∈ Lb (arc B f u w).zipIdx) : v ∈ B := by
  rw [Lb, List.zipIdx_map_fst] at hv
  obtain ⟨r, h1, rfl⟩ := List.mem_map.1 hv
  have h2 := h r (by have := List.mem_range'_1.1 h1; omega)
  rw [List.getElem?_eq_getElem h2]
  exact List.getElem_mem h2

theorem arc_mem_back {B : List ℕ} {N u w v : ℕ} (hN : B.length = N) (hw : w ≤ N) (hv : v ∈ Lb (arc B (fun r => (N - r) % N) u w).zipIdx) : v ∈ B :=
  arc_mem (fun r hr => by rw [hN]; exact Nat.mod_lt _ (by omega)) hv

/-- Two arcs of a rim which is read backwards. -/
theorem back_arcs {K : (ℕ → ℤ) → Prop} (C : Cls K) {S : ℕ → List (ℕ × ℕ)} {B : ℕ → List ℕ} {N u w : ℕ → ℕ} (hN : K fun j => (N j : ℤ))
    (hu : K fun j => (u j : ℤ)) (hw : K fun j => (w j : ℤ))
    (e : ∀ᶠ j in atTop, (B j).Nodup ∧ (B j).length = N j ∧ w j ≤ N j ∧ S j = (arc (B j) (fun r => (N j - r) % N j) (u j) (w j)).zipIdx) :
    Arcs3 K (-1) fun j k d => Rel (B j) (S j) k d := by
  refine ((Arcs3.one (C.addc (C.sub hN hw) 1) (C.min hN (C.addc (C.sub hN hu) 1)) (C.sub hN hu) (.of_forall fun _ _ _ => Iff.rfl)).or
    (Arcs3.one (C.max (C.const 0) hu) (C.min (C.const 1) hw) (C.const 0) (.of_forall fun _ _ _ => Iff.rfl))).congr ?_
  filter_upwards [e] with j ⟨h1, h2, h3, h4⟩ k d
  exact (back_rel h1 h2 h3 h4 k d).symm

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- The rim of a caller. -/
def rimB (x : PalmSample) (n : S12.Address) : List ℕ := ((mosaicCaller x n).map fun c => c.disk.boundary).getD []

theorem rimB_eq {x : PalmSample} {c} (hc : mosaicCaller x n = some c) : rimB x n = c.disk.boundary := by simp [rimB, hc]

theorem disk_inj {x : PalmSample} {c} (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) : Function.Injective c.disk.dart :=
  (valid_state hc h0 (P874.requestState_zero hc)).1

theorem rim_ok (E : Env p ω h m) (hn : Named (mosaicRequests h) n) {S : ℕ → List (ℕ × ℕ)} (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n)
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (a : Arcs3 (KK p ω h m n) τ fun j k d => Rel (rimB (p.finite j ω) n) (S j) k d) : RimOK p ω h m S n := by
  have hp := trace_pos E hn
  refine ⟨?_, τ, hτ, a.congr ?_⟩
  · filter_upwards [hp, hs] with j ⟨c, h1, h2⟩ h3
    exact ⟨c, h1, h2, oldBoundary_of_subset (disk_inj h1 h2) fun t ht => rimB_eq h1 ▸ h3 t ht⟩
  · filter_upwards [hp] with j ⟨c, h1, h2⟩ k d
    rw [rimB_eq h1]
    exact ⟨fun h => ⟨c, h1, h⟩, fun ⟨c', h3, h4⟩ => by cases h1.symm.trans h3; exact h4⟩

/-- The two roots. -/
theorem root_disks {x : PalmSample} {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    ∃ c c', mosaicCaller x [] = some c ∧ c.disk = pair.1 ∧ mosaicCaller x [0] = some c' ∧ c'.disk = pair.2 :=
  ⟨freshCaller x.2.1 pair.1 true, freshCaller x.2.1 pair.2 true, by unfold mosaicCaller; rw [hp]; rfl, rfl, by unfold mosaicCaller; rw [hp]; rfl, rfl⟩

theorem inner_mono {k : ℕ+} {M : ST1.Decorated k} (r : RingPanel M) {o o' : ℕ} (ho : o ≤ o') : innerBefore r o ≤ innerBefore r o' := by
  unfold innerBefore
  refine (List.monotone_filter_right _ fun i hi => ?_).length_le
  simp only [decide_eq_true_eq] at hi ⊢
  exact ⟨hi.1, hi.2.trans_le ho⟩

section central
variable (E : Env p ω h m) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b))
include E hi

theorem central_ev : ∀ᶠ j in atTop, ∃ pair c c', embeddedCut (markedLoop (p.finite j ω)) = some pair ∧
    mosaicCaller (p.finite j ω) [] = some c ∧ c.disk = pair.1 ∧ 0 < (mosaicTrace (p.finite j ω) []).length ∧
    mosaicCaller (p.finite j ω) [0] = some c' ∧ c'.disk = pair.2 ∧ 0 < (mosaicTrace (p.finite j ω) [0]).length := by
  filter_upwards [trace_pos E (n := []) (.inl rfl), trace_pos E (n := [0]) (.inr (.inl rfl))] with j ⟨c, h1, h2⟩ ⟨c', h3, h4⟩
  obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp (show mosaicCaller (p.finite j ω) [] = some c from h1)
  obtain ⟨d, d', k1, k2, k3, k4⟩ := root_disks hp
  exact ⟨pair, d, d', hp, k1, k2, h2, k3, k4, h4⟩

/-- **The blue side of a slice.** -/
theorem blue_rim : RimOK p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) [] ∧
    ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)), v ∈ rimB (p.finite j ω) [] := by
  have hm := List.mem_of_getElem? hi
  have C := cls E.set []
  have G : ∀ᶠ j in atTop, (rimB (p.finite j ω) []).Nodup ∧ ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ (rimB (p.finite j ω) []).length ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0) = (arc (rimB (p.finite j ω) []) id ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊
        ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊).zipIdx := by
    filter_upwards [central_ev E hi, E.set.legal.at hi] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv
    obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
    rw [rimB_eq h1]
    refine ⟨P656.boundary_nodup _ (disk_inj h1 h3), ?_, by rw [h2]; exact k3⟩
    rw [P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact k2
  have hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)), v ∈ rimB (p.finite j ω) [] := by
    filter_upwards [G] with j ⟨h1, h2, h3⟩ v hv
    rw [h3] at hv
    exact arc_mem (fun r hr => hr.trans_le h2) hv
  refine ⟨rim_ok E (.inl rfl) hs (.inl rfl) (.one (seen_blue E.set hm (.inl rfl)) (seen_blue E.set hm (.inr rfl)) (C.neg (seen_blue E.set hm (.inl rfl))) ?_), hs⟩
  filter_upwards [G] with j ⟨h1, h2, h3⟩ k d
  exact fwd_rel h1 h2 h3 k d

/-- **The red side of a slice.** -/
theorem red_rim : RimOK p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) [0] ∧
    ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)), v ∈ rimB (p.finite j ω) [0] := by
  have hm := List.mem_of_getElem? hi
  have C := cls E.set [0]
  have hN : KK p ω h m [0] fun j => (palmRed (p.finite j ω) : ℤ) :=
    (seen_rim E.set (here_root E.set.ready).2).congr ((palm_blue E.set.ready).mono fun j hj => hj.2.1)
  have cut : ∀ t, t = a ∨ t = b → KK p ω h m [0] fun j =>
      (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht =>
    C.congr (C.sub hN (seen_red E.set hm ht)) (.of_forall fun j => by ring)
  have G : ∀ᶠ j in atTop, (rimB (p.finite j ω) [0]).Nodup ∧ (rimB (p.finite j ω) [0]).length = palmRed (p.finite j ω) ∧
      innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ palmRed (p.finite j ω) ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc (rimB (p.finite j ω) [0]) (fun r => (palmRed (p.finite j ω) - r) % palmRed (p.finite j ω))
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊)
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊)).zipIdx := by
    filter_upwards [central_ev E hi, E.set.legal.at hi, palm_blue E.set.ready] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv hb
    obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
    rw [rimB_eq h4]
    refine ⟨P656.boundary_nodup _ (disk_inj h4 h6), ?_, (inner_mono _ k2).trans hb.2.2.le, by rw [h5]; exact k3⟩
    rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]
  have hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)), v ∈ rimB (p.finite j ω) [0] := by
    filter_upwards [G] with j ⟨h1, h2, h3, h4⟩ v hv
    rw [h4] at hv
    exact arc_mem_back h2 h3 hv
  exact ⟨rim_ok E (.inr (.inl rfl)) hs (.inr rfl) (back_arcs C hN (cut a (.inl rfl)) (cut b (.inr rfl)) G), hs⟩
end central

/-- The two cuts of a ring request, as times. -/
def ringTimes : MosaicRequest → MosaicTime × MosaicTime
  | .chunk _ _ a b => (a, b)
  | _ => (.start, .stop)

theorem ring_times {i : ℕ} {r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    RingCut h i r.address (ringTimes r).1 ∧ RingCut h i r.address (ringTimes r).2 ∧ cuts m r = (mosaicTime m (ringTimes r).1, mosaicTime m (ringTimes r).2) := by
  cases r <;> simp only [isRing, Bool.false_eq_true] at hr
  · exact ⟨.inl ⟨_, hi, .inl rfl⟩, .inl ⟨_, hi, .inr rfl⟩, rfl⟩
  · exact ⟨.inr ⟨_, _, _, hi, .inl rfl⟩, .inr ⟨_, _, _, hi, .inr rfl⟩, rfl⟩

section ring
variable (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
include E hi hr

/-- The state, the step and the state after it. -/
theorem ring_state : ∀ᶠ j in atTop, ∃ c z e s runs, mosaicCaller (p.finite j ω) r.address = some c ∧ 0 < (mosaicTrace (p.finite j ω) r.address).length ∧
    jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ IsPeelEvent (p.finite j ω).2.1 z e ∧
    mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some e.after ∧
    stp p ω h m r.address (.afterJump i) j = stp p ω h m r.address (.beforeJump i) j + 1 ∧ e.step = .face s runs ∧ 3 ≤ runs.length := by
  obtain ⟨hj, hc⟩ := ring_jump hr
  have T := typ_of E.set
  have hn : Named (mosaicRequests h) r.address := named_of_occurs (occurs_of hi hc)
  obtain ⟨a, v, hv, hf⟩ := node_of T hn
  obtain ⟨f, s, F⟩ := lab_ends T hv hf (u := .first i) ⟨r, hi, rfl, .inr (.inl hj)⟩
  obtain ⟨h0, hI⟩ := F.jump (.inl ⟨i, r, rfl, hi, hj⟩)
  filter_upwards [ring_large T.base hv hf h0 hI 3, F.eq, E.set.legal.at hi, trace_pos E hn] with j k1 k2 hv ⟨c, k3, k4⟩
  obtain ⟨z, e, s, runs, k5, k6, k7, -⟩ := face_read hi hr hv
  obtain ⟨z', hz', hpe, -, -, k8⟩ := step_data k3 k5.2
  cases k5.1.symm.trans hz'
  have k9 := after_eq k6
  refine ⟨c, z, e, s, runs, k3, k4, k5, hpe, by rw [stp, k9]; exact k8, k9, k7, k1 e s runs ?_ k7⟩
  have hd := (jump_first hj hi hv).1
  have hb : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m r.address (.beforeJump i) = f j := by
    rw [← k2]; simp [requestStep, hd, P1514.val, firstAt_eq hi]
  rw [← hb]; exact k5.2

/-- **The side of a designated ring settles.** -/
theorem ring_side : ∃ s : F14.Side, ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e → ∃ runs, e.step = .face s runs := by
  have hj := (ring_jump hr).1
  have key : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e → ∃ s runs, e.step = .face s runs ∧
      (s = .left ↔ sideLen (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i) j) .left <
        sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .left) := by
    filter_upwards [ring_state E hi hr] with j ⟨c, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ z' e' h9
    cases h3.1.symm.trans h9.1; cases h3.2.symm.trans h9.2
    refine ⟨s, runs, h7, ?_⟩
    obtain ⟨-, k1, k2, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    rw [sideLen_eq h3.1, sideLen_eq h5]
    cases s with
    | left => simp only [true_iff]; omega
    | right => simp only [reduceCtorEq, false_iff, not_lt]; rw [k2 _ (by simp)]
  rcases (cls E.set r.address).le (seen_len (p := p) (ω := ω) (m := m) (.after hi rfl hj) .left) (seen_len (.before hi rfl hj) .left) with h1 | h1
  · refine ⟨.right, ?_⟩
    filter_upwards [key, h1] with j h2 h3 z e h4
    obtain ⟨s, k, h5, h6⟩ := h2 z e h4
    cases s with
    | right => exact ⟨k, h5⟩
    | left => exact absurd (h6.1 rfl) (by omega)
  · refine ⟨.left, ?_⟩
    filter_upwards [key, h1] with j h2 h3 z e h4
    obtain ⟨s, k, h5, h6⟩ := h2 z e h4
    obtain rfl := h6.2 (by omega)
    exact ⟨k, h5⟩

/-- **The inner side of a slice** on the rim of the inside. -/
theorem inner_rim (hn' : Named (mosaicRequests h) n') (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e) :
    RimOK p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) n' := by
  have C := cls E.set n'
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧ q.1 = runs.sum ∧
      q.2.1 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ∧
      q.2.2 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧
      q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ (rimB (p.finite j ω) n').Nodup ∧ (rimB (p.finite j ω) n').length = q.1 ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc (rimB (p.finite j ω) n') (fun k => (q.1 - k) % q.1)
        (if s = .left then q.2.1 else q.1 - q.2.2) (if s = .left then q.2.2 else q.1 - q.2.1)).zipIdx := by
    filter_upwards [hb, hs, E.set.legal.at hi, trace_pos E hn'] with j ⟨z, e, h1⟩ h2 hv ⟨c, h3, h4⟩
    obtain ⟨runs, h5⟩ := h2 z e h1.1
    obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    obtain ⟨-, hc⟩ := h1
    obtain ⟨c0, hc0, hc⟩ := hc
    cases h3.symm.trans hc
    have hd : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
    rw [hcut] at k4 k5 k6
    refine ⟨(runs.sum, _, _), z, e, runs, ⟨k1, c0, hc0, hc⟩, h5, rfl, rfl, rfl, inner_mono _ k4.le, (inner_mono _ k5).trans hall.le, ?_, ?_, ?_⟩
    · rw [rimB_eq hc]; exact P656.boundary_nodup _ (disk_inj hc h4)
    · rw [rimB_eq hc, P656.boundary_length, hd, hsum]
    · rw [rimB_eq hc, hd]; exact k6
  obtain ⟨q, G⟩ := G.choice
  have kN : KK p ω h m n' fun j => ((q j).1 : ℤ) := by
    have hh : Here p ω n' := (trace_pos E hn').mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
    refine C.congr (seen_rim E.set hh) ?_
    filter_upwards [G, trace_pos E hn'] with j ⟨z, e, runs, _, _, _, _, _, _, _, _, h1, _⟩ ⟨c, h2, _⟩
    rw [rimLen_eq h2, ← P656.boundary_length, ← rimB_eq h2, h1]
  have k1 : KK p ω h m n' fun j => ((q j).2.1 : ℤ) := by
    refine C.congr (C.sub kN (seen_ring E.set c1 (y := fun j => ((q j).1 : ℤ) - (q j).2.1) ?_)) (.of_forall fun j => by ring)
    filter_upwards [G] with j ⟨z, e, runs, h1, h2, h3, h4, _⟩
    exact ⟨z, e, s, runs, h1, h2, by rw [h3, h4]⟩
  have k2 : KK p ω h m n' fun j => ((q j).2.2 : ℤ) := by
    refine C.congr (C.sub kN (seen_ring E.set c2 (y := fun j => ((q j).1 : ℤ) - (q j).2.2) ?_)) (.of_forall fun j => by ring)
    filter_upwards [G] with j ⟨z, e, runs, h1, h2, h3, _, h4, _⟩
    exact ⟨z, e, s, runs, h1, h2, by rw [h3, h4]⟩
  refine rim_ok E hn' ?_ (.inr rfl) (back_arcs C (N := fun j => (q j).1) (u := fun j => if s = .left then (q j).2.1 else (q j).1 - (q j).2.2)
    (w := fun j => if s = .left then (q j).2.2 else (q j).1 - (q j).2.1) kN ?_ ?_ ?_)
  · filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, h3, h4, h5⟩ v hv
    rw [h5] at hv
    exact arc_mem_back h4 (by split_ifs <;> omega) hv
  · by_cases h0 : s = .left
    · simpa only [h0, if_true] using k1
    · simp only [h0, if_false]
      refine C.congr (C.sub kN k2) ?_
      filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, _⟩
      omega
  · by_cases h0 : s = .left
    · simpa only [h0, if_true] using k2
    · simp only [h0, if_false]
      refine C.congr (C.sub kN k1) ?_
      filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, _⟩
      omega
  · filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, h3, h4, h5⟩
    exact ⟨h3, h4, by split_ifs <;> omega, h5⟩

/-- The inner labels are new, and in the inside. -/
theorem inner_mem : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) r.address = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧
    ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)), v ∉ z.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v := by
  filter_upwards [ring_state E hi hr, E.set.legal.at hi] with j ⟨c, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv
  refine ⟨c, z, e, h1, h3, fun v hv' => ?_⟩
  obtain ⟨z', e', s', runs', k1, -, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
  cases h3.1.symm.trans k1.1; cases h3.2.symm.trans k1.2; cases h7.symm.trans k3
  have hsum := ((step_lengths k1.1 k1.2).2 s runs h7).1
  have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h7).2.1
  have hle := (inner_mono (facePanel (p.finite j ω).2.1 z e) k5).trans hall.le
  rw [k6] at hv'
  have hb : v ∈ e.child.boundary := arc_mem_back (by rw [P656.boundary_length, hsum]) (by split_ifs <;> omega) hv'
  exact ⟨P961.face_child_new h4 (oldBoundary_of_subset h4.1.1 fun t ht => ht) h7 v hb, slot_of hb⟩
end ring

end CriticalFK.P1648

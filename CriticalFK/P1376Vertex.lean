import CriticalFK.P656EventPlaced
import CriticalFK.P659Caps
import CriticalFK.P872Geometry

/-! P1376: the first vertex of a dart is a function of the vertex, in every disk of the
chronological tree. No start bit is asked, unlike in `P659.ringSides_of_cut`. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1376
open I01 S03 S08 S48 P490 P486 P84 P656

/-- The initial vertex of a dart, turned around it, stays the same. -/
def Vert {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : Prop :=
  Turn D.filling fun a => sideOrigin M (D.dart a)

theorem turn_of {R I β : Type} [Finite I] (G : RingData R I) (f : G.Y → β)
    (hf : ∀ y, f (G.gFlip y) = f (G.gNext y)) {p : ℕ} {D : Disk p} (emb : DiskDart D → R)
    (ha : ∀ d, G.a (emb d) = emb (dA D d)) (hp : ∀ d, G.p (emb d) = emb (dP D d))
    (hb : ∀ i d, G.base i = emb d → G.w i = true) :
    Turn ⟨p, D⟩ (fun a => f (.inl (emb a))) := by
  have key : ∀ d, f (.inl (emb (diskFlip D d))) = f (.inl (emb (diskNext D d))) := by
    intro d
    have hh := hf (.inl (emb d))
    change f (.inl (G.a (emb d))) = _ at hh
    rw [ha, dA_apply] at hh
    rw [hh]
    by_cases hd : ∃ i, G.base i = emb d
    · obtain ⟨i, hi⟩ := hd
      have hw := hb i d hi
      rw [← hi, G.gNext_base, hw]
      have hv := P659.ring_blue_vertex G f hf (G.s i) ⟨i, hw⟩
      rw [show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i, (G.b_true i hw).2, hi, hp,
        dP_apply] at hv
      exact hv
    · rw [G.gNext_out _ (fun i hi => hd ⟨i, hi⟩), hp, dP_apply]
  intro a
  exact (key (diskFlip D a)).symm.trans (by rw [P490.flip_flip])

theorem ring_turn {k l : ℕ} {β : Type} (hkl : 0 < k + l) (w : RingWord k l) (D : Disk k)
    (E : Disk l) (f : RingDart D E → β)
    (hf : ∀ y, f (ringFlip D E y) = f (ringNext w D E y)) :
    Turn ⟨k, D⟩ (fun a => f (.inl (.inl a))) ∧ Turn ⟨l, E⟩ (fun a => f (.inl (.inr a))) := by
  obtain ⟨G, ha, hp, hw, -, hb, h1, h2⟩ := glue_exists hkl w D E
  have hG : ∀ y : G.Y, f (G.gFlip y) = f (G.gNext y) := fun y =>
    (congrArg f (h1 y)).trans ((hf y).trans (congrArg f (h2 y)).symm)
  constructor
  · refine turn_of G f hG Sum.inl (fun d => by rw [ha]; rfl) (fun d => by rw [hp]; rfl) ?_
    intro i d h
    rw [hw]
    by_contra hn
    obtain ⟨d', -, h5⟩ := base_false hb (Bool.not_eq_true _ ▸ hn)
    rw [h] at h5; cases h5
  · refine turn_of (rev G) (fun y => f (turn.symm y)) (fun y => ?_) Sum.inr
      (fun d => by change G.a _ = _; rw [ha]; rfl) (fun d => by change G.p _ = _; rw [hp]; rfl) ?_
    · obtain ⟨y, rfl⟩ := (turn (R := DiskDart D ⊕ DiskDart E) (I := Fin (k+l))).surjective y
      rw [← turn_flip, ← turn_next, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hG y
    · intro i d h
      change (!G.w i) = true
      rw [hw]
      by_contra hn
      obtain ⟨d', -, h5⟩ := base_true hb (i := i) (by simpa using hn)
      change G.base i = _ at h
      rw [h] at h5; cases h5

theorem vert_cut {n : ℕ+} {m : MarkedLoop n} {pair} (h : embeddedCut m = some pair) :
    Vert pair.1 ∧ Vert pair.2 := by
  unfold embeddedCut at h
  dsimp only at h
  cases he : selectedCut m (bluePerimeter (ST1.representative m.map) m.loop)
      (redPerimeter (ST1.representative m.map) m.loop) with
  | none => rw [he] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [he] at h
    simp only [bind, Option.bind] at h
    split at h
    case isFalse => contradiction
    case isTrue hx =>
    cases Option.some.inj h
    obtain ⟨hf, hn, -, i, -⟩ := hx.choose_spec
    refine ring_turn (Nat.zero_lt_of_lt i.isLt) q.1 q.2.1 q.2.2
      (fun y => sideOrigin (ST1.representative m.map) (hx.choose.symm y)) fun y => ?_
    obtain ⟨a, rfl⟩ := hx.choose.surjective y
    rw [← hf, ← hn, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hh := (P490.origin_turn _ (tutteFlip (ST1.representative m.map) a)).symm
    rwa [P70.tutteFlip_involutive _ a] at hh

variable {k : ℕ} {x : FiniteSample k}

theorem vert_event {z : PeelState (ST1.representative x.1.1)} (h : Vert z.disk)
    {a : PeelEvent (ST1.representative x.1.1)} (ha : IsPeelEvent x z a) :
    Vert a.child ∧ Vert a.after.disk := by
  obtain ⟨E, r, hr⟩ := valid_rooted ha.1
  have hroot : Turn E _ := Turn.reroot h hr.1.choose_spec
  rcases a with ⟨step, inst, C, Z⟩
  obtain ⟨hz, hZ, hs, hl, hm⟩ := ha
  dsimp only at hz hZ hs hl hm ⊢
  have hq := valid_perimeter hZ
  cases step with
  | bridge s j =>
    cases inst with
    | face => cases hm
    | bridge s' j' p =>
      obtain ⟨rfl, rfl, hj, hm, _⟩ := hm
      cases s with
      | left =>
        obtain ⟨e, he, hC, hR, -⟩ := hm
        have hJ := hr.join hz.1 he
        have h1 := bridge_turn_left hJ hroot
        have h2 := bridge_turn_right hJ hroot
        exact ⟨by simpa [Vert, hC] using h1, by simpa [Vert, hR] using h2⟩
      | right =>
        obtain ⟨e, he, hR, hC, -⟩ := hm
        have hJ := hr.join hz.1 he
        have h1 := bridge_turn_left hJ hroot
        have h2 := bridge_turn_right hJ hroot
        exact ⟨by simpa [Vert, hC] using h2, by simpa [Vert, hR] using h1⟩
  | face s runs =>
    cases inst with
    | bridge => cases hm
    | face s' degree replacement coincide =>
      obtain ⟨rfl, rfl, hm, _⟩ := hm
      obtain ⟨hk, hsum, hper, e, he, hC, hR, -⟩ := hm
      have hJ := hr.join hz.1 he
      have H := run_RW C.filling.2 Z.disk.filling.2 s hk hsum.symm (by
        rw [valid_perimeter hz] at hper
        dsimp [SlotFrame.lengths, SideLengths.perimeter] at hper
        omega)
      have h1 := face_turn_inner H hJ hroot
      have h2 := face_turn_outer H hJ hroot
      exact ⟨by simpa [Vert, hC] using h1, by simpa [Vert, hR] using h2⟩

theorem vert_trace (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)}
    (h : Vert z.disk) {a} (ha : a ∈ peelTrace x fuel z) : Vert a.child ∧ Vert a.after.disk := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some a' =>
      have hh := vert_event h (nextPeel_some hn)
      simp only [peelTrace, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hh
      · exact ih hh.2 ha

theorem vert_caller {c : FanCaller (ST1.representative x.1.1)}
    (h : Vert c.disk) {a} (ha : a ∈ callerTrace x c) : Vert a.child ∧ Vert a.after.disk := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact vert_trace _ h ha

theorem vert_descend {x : PalmSample} (a : List ℕ) :
    ∀ {c d : FanCaller (ST1.representative x.2.1.1.1)}, Vert c.disk →
      descendMosaicCaller x c a = some d → Vert d.disk := by
  induction a with
  | nil => intro c d hc h; cases Option.some.inj h; exact hc
  | cons i a ih =>
    intro c d hc h
    unfold descendMosaicCaller at h
    obtain ⟨⟨f, q, r⟩, -, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h
    obtain ⟨j, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e, he, h⟩ := Option.bind_eq_some_iff.mp h
    refine ih ?_ h
    rw [P505.detachedCaller_disk]
    exact (vert_caller hc (List.mem_of_getElem? he)).1

theorem vert_mosaic {x : PalmSample} {n c} (h : mosaicCaller x n = some c) : Vert c.disk := by
  unfold mosaicCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := vert_cut hp
  rcases n with _ | ⟨_ | i, a⟩
  · cases Option.some.inj h; exact h1
  · exact vert_descend a (c := freshCaller x.2.1 pair.2 true) h2 h
  · exact vert_descend (i :: a) (c := freshCaller x.2.1 pair.1 true) h1 h

theorem vert_state {x : PalmSample} {n : S12.Address} {l : ℕ} {z}
    (hz : mosaicState x n l = some z) : Vert z.disk := by
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp hz
  split_ifs at h with h0
  · cases Option.some.inj h; exact vert_mosaic hc
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (vert_caller (vert_mosaic hc) (List.mem_of_getElem? he)).2

end CriticalFK.P1376
#print axioms CriticalFK.P1376.vert_state

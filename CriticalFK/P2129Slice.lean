import CriticalFK.P2129Ring
import CriticalFK.P2129Slots
import CriticalFK.P1514Letter
import CriticalFK.P1647

/-! P2129: slices of rings. The flags of a slice are φ j b with the base number of j in the interval of the slice (`side_iff`); every base of a slice which is not used up
at once has its label on an output port of the slice (`Sliced.made`, `central_made`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P1856 P2051 P872 P873 P2045 P2138
open P865 (Adm request_eq isRing)

section panel
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {φ : Fin r.length → Bool → ST1.Flag n}

theorem Ringed.twin (R : Ringed r φ) {j b t} (h : t = φ j b ∨ t = seam M (φ j b)) : ∃ c, t = φ j c := by
  rcases h with rfl | rfl
  · exact ⟨b, rfl⟩
  · exact ⟨!b, (R.half j b).symm⟩

theorem Ringed.side_iff (R : Ringed r φ) {lo hi : ℕ} {t} : Side (r.sides lo hi) t ↔ ∃ j b, t = φ j b ∧ lo ≤ r.baseIndex j ∧ r.baseIndex j < hi := by
  constructor
  · rintro ⟨u, h1, h2⟩
    obtain ⟨u', g1, h3⟩ := List.mem_map.1 h1
    obtain rfl := Sum.inl.inj h3
    obtain ⟨j, h3, h4⟩ := List.mem_filterMap.1 g1
    have h5 := (List.mem_filter.1 h3).2
    simp only [decide_eq_true_eq] at h5
    obtain ⟨b, hb⟩ := R.flag j
    obtain rfl := Option.some.inj (h4.symm.trans hb)
    obtain ⟨c, hc⟩ := R.twin h2
    exact ⟨j, c, hc, h5⟩
  · rintro ⟨j, b, rfl, h⟩
    obtain ⟨c, hc⟩ := R.flag j
    refine ⟨φ j c, List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, by simpa using h⟩, hc⟩, rfl⟩, ?_⟩
    rcases Bool.eq_or_eq_not b c with rfl | rfl
    · exact .inl rfl
    · exact .inr (R.half j c)

theorem interface_iff {lo hi : ℕ} {o : Bool} {v : ℕ} : (∃ p, (v,p) ∈ r.interface lo hi o) ↔
    ∃ j, (lo ≤ r.baseIndex j ∧ r.baseIndex j < hi ∧ r.outerBase j = o) ∧ r.label j = some v := by
  rw [← P1343.mem_slots]
  unfold P1343.slots
  simp

end panel

/-- The list of sides of a slice of the central ring, up to the order. -/
theorem raw_perm {x : PalmSample} {p : MosaicPiece x} {t u} (h : p.request = .central t u) : (P1856.rawSides p).Perm (p.panel.sides p.outerStart p.outerStop) := by
  first
  | (refine List.Perm.of_eq ?_; simp only [P1856.rawSides, MosaicPiece.sides, h]; done)
  | exact P1856.raw_central h

theorem side_perm {n : ℕ+} {M : ST1.Decorated n} {L L' : List (TutteSide M)} (h : L.Perm L') {t} : Side L t ↔ Side L' t :=
  exists_congr fun _ => and_congr_left fun _ => h.mem_iff

section scene
variable {S : Scene}

/-- What a slice of a ring reads. -/
structure Sliced (S : Scene) (i : ℕ) (r : MosaicRequest) (z : PeelState (mp S.real.sample)) (e : Ev S.real.sample) (s : F14.Side) (runs : List ℕ)
    (φ : Fin (facePanel S.real.sample.2.1 z e).length → Bool → Fl S) : Prop where
  trace : (mosaicTrace S.real.sample r.address)[(pc S i r).first]? = some e
  state : mosaicState S.real.sample r.address (pc S i r).first = some z
  face : e.step = .face s runs
  valid : IsPeelEvent S.real.sample.2.1 z e
  panel : (pc S i r).panel = facePanel S.real.sample.2.1 z e
  outer : (facePanel S.real.sample.2.1 z e).outer = runs.length
  after : (pc S i r).after = some e.after
  ringed : Ringed (facePanel S.real.sample.2.1 z e) φ
  side : ∀ t, Side (P1856.rawSides (pc S i r)) t ↔ ∃ j b, t = φ j b ∧ (pc S i r).outerStart ≤ (facePanel S.real.sample.2.1 z e).baseIndex j ∧
    (facePanel S.real.sample.2.1 z e).baseIndex j < (pc S i r).outerStop

theorem Num.sliced (hF : S.Fit) {k i r} (H : Num S k i r) (hr : isRing r = true) : ∃ z e s runs φ, Sliced S i r z e s runs φ := by
  have hV := (adm hF).valid i r H.2
  obtain ⟨c, e, z, s, runs, hc, he, hz, hev, -, hs, -, hst, -⟩ := P865.ring_read hr hV
  obtain ⟨z', e', h1, h2, h3, h4⟩ := P865.jump_before H.2 (P865.ring_jump hr).1 hV
  cases hz.symm.trans h1
  cases he.symm.trans h2
  obtain ⟨z', hz', hv, hx, -, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨φ, hφ⟩ := face_ringed hx hv hs
  have hp : (pc S i r).panel = facePanel S.real.sample.2.1 z e := by
    unfold MosaicPiece.panel
    rw [request_eq]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> simp only [h3, h4, List.head?_cons]
  have ho : (facePanel S.real.sample.2.1 z e).outer = runs.length := by
    have := event_cover hx hv
    rw [hs] at this; exact this.1
  obtain ⟨o1, o2⟩ := P1514.ring_outer hr hV he hs
  have ha : (pc S i r).after = some e.after := by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
    refine hw.trans (congrArg some ?_)
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr
    all_goals
      simp only [readMosaicPiece] at hw h4
      split at hw
      · simp at hw
      · next q hq =>
        simp only [hq] at h4
        simp only [Option.some.injEq] at hw
        rw [← hw]
        simp only [List.cons.injEq, and_true] at h4
        rw [h4]
  refine ⟨z, e, s, runs, φ, he, hz, hs, hv, hp, ho, ha, hφ, fun t => ?_⟩
  cases r with
  | face a ε =>
    have o1 : (pc S i (.face a ε)).outerStart = 0 := by rw [o1]; simp [P1514.cuts]
    have o2 : (pc S i (.face a ε)).outerStop = runs.length := by rw [o2]; simp [P1514.cuts]
    simp only [P1856.rawSides, MosaicPiece.sides, request_eq]
    rw [hp, hφ.side_iff, o1, o2, ho]
  | chunk a ε t' u =>
    simp only [P1856.rawSides, MosaicPiece.sides, request_eq]
    rw [hp, hφ.side_iff]
  | _ => simp [isRing] at hr

/-- A base of a slice stands on an output port, or it is the root of the ring. -/
theorem Sliced.made {k i r z e s runs φ} (H : Num S k i r) (hr : isRing r = true) (L : Sliced S i r z e s runs φ) {t} (ht : Side (P1856.rawSides (pc S i r)) t)
    (hb : bs S.map t ∉ Cs S i r) : ∃ y p, (label S t,p) ∈ port S k true y := by
  obtain ⟨j, b, rfl, h1⟩ := (L.side t).1 ht
  have hl := L.ringed.label j b
  have hx := st_exact L.state
  have hout : (pc S i r).outputs = [((pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop true).filter (fun a => a.1 ∈ e.after.disk.boundary),
      (pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop false] := by
    unfold MosaicPiece.outputs
    rw [request_eq]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> simp only [L.after]
  rw [L.panel] at hout
  cases ho : (facePanel S.real.sample.2.1 z e).outerBase j
  · obtain ⟨p, hp⟩ := interface_iff.2 ⟨j, ⟨h1.1, h1.2, ho⟩, hl⟩
    exact ⟨1, p, by rw [H.ports, ite_eq_left rfl, hout]; exact hp⟩
  · obtain ⟨p, hp⟩ := interface_iff.2 ⟨j, ⟨h1.1, h1.2, ho⟩, hl⟩
    refine ⟨0, p, ?_⟩
    rw [H.ports, ite_eq_left rfl, hout]
    refine List.mem_filter.2 ⟨hp, ?_⟩
    obtain ⟨h2, -, h3⟩ := P1343.label_sits L.valid L.face hl
    obtain ⟨d, hd, hv⟩ := h2.dart
    obtain rfl := P656.sideNumber_injective hv
    have h4 : bs S.map (φ j b) ∈ range e.after.disk.dart := by
      by_contra h4
      exact hb ((ring_cons hr).2 ⟨e, L.trace, ⟨z, e, L.state, L.trace, hd, h4⟩, fun h5 => h3 ho (h2.child _ h5 rfl)⟩)
    exact decide_eq_true (h2.after _ h4 rfl)
end scene
end CriticalFK.P2129

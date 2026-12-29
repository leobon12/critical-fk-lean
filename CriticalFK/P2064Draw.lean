import CriticalFK.P2009Run
import CriticalFK.P491Track

/-! P2064: a drawn exploration and the run of its disk. Polygons and detached disks are the pieces of the run (`track_fit`); what a step takes off lies in flags and
sides of darts which leave the polygon (`off_near`); every ring triangle has a corner on the detached disk (`ring_corner`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2064
open I01 S03 S08 P490 P506 P579 P2009

variable {n : ℕ+} {M : ST1.Decorated n}

/-- The detached part, the active slot and the corner of a detached point are not in the next polygon. -/
theorem attach_off {T : Filling} {g : F14.Step} {C E : S48.Piece T} (hp : 2 ≤ T.1) (h : S48.Attach T g C E) :
    (∀ a, C.dart a ∉ range E.dart) ∧ P489.slot T.2 (by omega : 0 < T.1) 0 ∉ range E.dart ∧ markC T (by omega) g ∉ range E.dart := by
  have hp0 : 0 < T.1 := by omega
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, E₀, r, e, -, -, hj, hC, hE⟩ := h
    refine ⟨fun a ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
    · rw [hE, hC] at hb; simpa using e.injective hb
    · rw [hE, root_slot hj hp0] at hb; simpa using e.injective hb
    · change _ = diskFlip _ (P489.slot _ hp0 0) at hb
      rw [hE, root_slot hj hp0, ← hj.1] at hb; simpa [bridgeFlip] using e.injective hb
  · obtain ⟨-, E₀, r, e, -, -, hj, hC, hE⟩ := h
    refine ⟨fun a ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
    · rw [hE, hC] at hb; simpa using e.injective hb
    · rw [hE, root_slot hj hp0] at hb; simpa using e.injective hb
    · change _ = P489.slot _ hp0 0 at hb
      rw [hE, root_slot hj hp0] at hb; simpa using e.injective hb
  · obtain ⟨hk, hsum, E₀, r, e, -, hper, hj, hC, hE⟩ := h
    refine ⟨fun a ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
    · rw [hE, hC] at hb; simpa using e.injective hb
    · rw [hE, root_slot hj hp0] at hb; simpa using e.injective hb
    · change _ = diskNext _ (diskNext _ (diskFlip _ (P489.slot _ hp0 0))) at hb
      have H := P490.run_RW C.filling.2 E₀.2 s hk hsum (by omega)
      obtain ⟨i, h1, -, h3⟩ := H.next_flipRoot
      rw [hE, root_slot hj hp0, ← hj.1, ← hj.2.1] at hb
      change _ = diskNext _ (e (faceNext _ _ _ (.inl (.inr true)))) at hb
      rw [h3, ← hj.2.1, P490.next_ring, h1] at hb
      simpa using e.injective hb

/-- One step of the drawing is the step of the run. -/
theorem fit_step {F : Filling} {u : DiskDart F.2 → TutteSide M} {T C E : EmbeddedDisk M} {P : S48.Piece F} (h : Fit u T P) (hT : DiskGeometry T) {g : F14.Step}
    {b b' : SideLengths} (hb : b.perimeter = P.filling.1) (hc : lengthStep b g = some b') (hs : EmbeddedStep T g C E) {C' E' : S48.Piece P.filling}
    (hA : S48.Attach P.filling g C' E') : Fit u C (P.under C') ∧ Fit u E (P.under E') ∧ (∀ a, C'.dart a ∉ range E'.dart) ∧
      (∀ a, boundaryDart P.filling.2 0 = some a → a ∉ range E'.dart) ∧ (C.filling.1 = 0 → ∃ a, C.point = sideOrigin M (u (P.dart a)) ∧ a ∉ range E'.dart) := by
  obtain ⟨f, d, a, bl⟩ := T
  cases h
  have h2p : 2 ≤ P.filling.1 := by rw [← hb]; unfold SideLengths.perimeter; omega
  have hp : 0 < P.filling.1 := by omega
  obtain ⟨κ, l, D⟩ := step_data hT h2p hs
  obtain ⟨rfl, rfl⟩ := step_unique (T := P.filling) hb hc hA D.attach
  obtain ⟨h1, h2, h3⟩ := attach_off h2p D.attach
  exact ⟨Fit.of D.child, Fit.of D.next, h1, fun a ha => by rwa [P489.slot_of hp ha] at h2, fun hz => ⟨_, D.pointC hz hp, h3⟩⟩

/-- **The drawing is the run.** -/
theorem track_fit {G : DrawnTrace M} {l : List (F14.Step × Filling)} (hG : Good G l) {F : Filling} {u : DiskDart F.2 → TutteSide M}
    (h0 : Fit u (G.state 0) (S48.wholePiece F)) {b : SideLengths} {L : List (S48.Piece F)} {c : ℕ → SideLengths} {E : ℕ → S48.Piece F}
    (hT : P491.R.Track F (S48.wholePiece F) b (l.map Prod.fst) L c E) :
    (∀ k ≤ l.length, Fit u (G.state k) (E k)) ∧ ∀ k < l.length, ∃ C' E' : S48.Piece (E k).filling,
      Fit u (G.child k) ((E k).under C') ∧ E (k + 1) = (E k).under E' ∧ (∀ a, C'.dart a ∉ range E'.dart) ∧
      (∀ a, boundaryDart (E k).filling.2 0 = some a → a ∉ range E'.dart) ∧
      ((G.child k).filling.1 = 0 → ∃ a, (G.child k).point = sideOrigin M (u ((E k).dart a)) ∧ a ∉ range E'.dart) ∧
      ∀ y, l[k]? = some y → C'.filling.1 = y.1.child := by
  have key : ∀ k (hk : k < l.length), Fit u (G.state k) (E k) → ∃ C' E' : S48.Piece (E k).filling,
      Fit u (G.state (k + 1)) (E (k + 1)) ∧ Fit u (G.child k) ((E k).under C') ∧ E (k + 1) = (E k).under E' ∧ (∀ a, C'.dart a ∉ range E'.dart) ∧
      (∀ a, boundaryDart (E k).filling.2 0 = some a → a ∉ range E'.dart) ∧
      ((G.child k).filling.1 = 0 → ∃ a, (G.child k).point = sideOrigin M (u ((E k).dart a)) ∧ a ∉ range E'.dart) ∧
      ∀ y, l[k]? = some y → C'.filling.1 = y.1.child := fun k hk hF => by
    have hk' : k < (l.map Prod.fst).length := by simpa using hk
    obtain ⟨C', E', -, h2, h3, h4, h5⟩ := hT.step k hk'
    have h6 := hG.step k _ (List.getElem?_eq_getElem hk)
    rw [List.getElem_map] at h3 h4 h5
    obtain ⟨g1, g2, g3, g4, g5⟩ := fit_step hF (hG.geo k hk.le) (hT.per k hk'.le).symm h3 h6 h5
    exact ⟨C', E', h2 ▸ g2, g1, h2, g3, g4, g5, fun y hy => by rw [List.getElem?_eq_getElem hk] at hy; rw [h4, Option.some.inj hy]⟩
  have h1 : ∀ k ≤ l.length, Fit u (G.state k) (E k) := by
    intro k
    induction k with
    | zero => intro _; rw [hT.start]; exact h0
    | succ k ih => intro hk; obtain ⟨_, _, h, -⟩ := key k hk (ih (by omega)); exact h
  exact ⟨h1, fun k hk => by obtain ⟨C', E', -, h⟩ := key k hk (h1 k hk.le); exact ⟨C', E', h⟩⟩

/-- A point of a disk lies in the side or in the flag of a dart, or the disk is a point. -/
theorem cell_dart {T : EmbeddedDisk M} (hT : DiskGeometry T) {p} (hp : p ∈ T.cell) :
    (∃ a, p ∈ tutteSideTrace M (T.dart a) ∨ ∃ t, T.dart a = .inl t ∧ p ∈ range (ST1.flagInclusion M.1.val t)) ∨ T.filling.1 = 0 ∧ p = T.point := by
  rcases hp with (hp | hp) | hp
  · obtain ⟨t, ht, hp⟩ := mem_iUnion₂.1 hp
    obtain ⟨a, ha⟩ := ((P1487.good hT).flags_iff t).1 ht
    exact .inl ⟨a, .inr ⟨t, ha, hp⟩⟩
  · obtain ⟨a, hp⟩ := mem_iUnion.1 hp
    exact .inl ⟨a, .inl hp⟩
  · exact .inr hp

/-- A set of positions on a cycle which is closed under the predecessor. -/
theorem fin_back {m : ℕ} {S : Fin m → Prop} (h : ∀ i, S i → S (cyclicPrev i)) {j : Fin m} (hj : S j) (i : Fin m) : S i := by
  have hm : 0 < m := by have := j.isLt; omega
  have down : ∀ (d a : ℕ) (ha : a + d < m), S ⟨a + d, ha⟩ → S ⟨a, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha h1; exact h1
    | succ d ih =>
      intro a ha h1
      refine ih a (by omega) ?_
      convert h _ h1 using 1
      apply Fin.ext
      change a + d = (a + (d + 1) + m - 1) % m
      rw [show a + (d + 1) + m - 1 = a + d + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have h0 : S ⟨0, hm⟩ := down j.val 0 (by omega) (by convert hj using 2; omega)
  have h1 : S ⟨m - 1, by omega⟩ := by
    convert h _ h0 using 1
    apply Fin.ext
    change m - 1 = (0 + m - 1) % m
    rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  exact down (m - 1 - i.val) i.val (by omega) (by convert h1 using 2; omega)

/-- **Every ring triangle has a corner on the detached disk.** -/
theorem ring_corner {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (hC : DiskGeometry C) (hE : DiskGeometry E) (hp2 : 2 ≤ T.filling.1)
    (hs : EmbeddedStep T g C E) {t : ST1.Flag n} (ht : t ∈ T.flags \ (C.flags ∪ E.flags)) : ∃ q ∈ C.cell, q ∈ range (ST1.flagInclusion M.1.val t) := by
  obtain ⟨κ, l, D⟩ := step_data hT hp2 hs
  obtain ⟨ht, hn⟩ := ht
  obtain ⟨a, ha⟩ := ((P1487.good hT).flags_iff t).1 ht
  have hnC : ∀ b, κ b ≠ a := fun b hb => hn (.inl (((P1487.good hC).flags_iff t).2 ⟨b, by rw [D.child, hb, ha]⟩))
  have hnE : ∀ b, l b ≠ a := fun b hb => hn (.inr (((P1487.good hE).flags_iff t).2 ⟨b, by rw [D.next, hb, ha]⟩))
  have hcr : diskCrossed T.filling.2 a := (hT.crossed a).2 ⟨t, ha⟩
  have hp : 0 < T.filling.1 := by omega
  have origin : ∀ b, sideOrigin M (C.dart b) ∈ C.cell := fun b => .inl (.inr (mem_iUnion.2 ⟨b, P506.sideOrigin_mem_trace M _⟩))
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨-, E₀, r, e, -, -, hj, h1, h2⟩ := D.attach
    obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with (x | x) | x
    · exact absurd (h1 x) (hnC x)
    · exact absurd ((h2 _).trans (by rw [r.apply_symm_apply]) : l (r.symm x) = _) (hnE _)
    · exact ((hj.2.2.1 _).2 hcr).elim
  · obtain ⟨-, E₀, r, e, -, -, hj, h1, h2⟩ := D.attach
    obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with (x | x) | x
    · exact absurd ((h2 _).trans (by rw [r.apply_symm_apply]) : l (r.symm x) = _) (hnE _)
    · exact absurd (h1 x) (hnC x)
    · exact ((hj.2.2.1 _).2 hcr).elim
  · have hpt := D.pointC
    obtain ⟨hk, hsum, E₀, r, e, -, hper, hj, h1, h2⟩ := D.attach
    dsimp only at hsum h1 h2 hper
    have H := P490.run_RW C.filling.2 E₀.2 s hk hsum (by omega)
    have key : ∀ i, (runWord s runs)[cyclicPrev i] = true ∧ sideOrigin M (T.dart (e (.inr (i, false)))) = sideOrigin M (T.dart (e (.inr (cyclicPrev i, false)))) ∨
        sideOrigin M (T.dart (e (.inr (i, false)))) ∈ C.cell := fun i => by
      have h3 := hT.turn (e (.inr (i, false)))
      rw [← hj.1, ← hj.2.1] at h3
      change sideOrigin M (T.dart (e (faceNext _ _ _ (.inr (cyclicPrev i, true))))) = _ at h3
      rw [P490.next_ring] at h3
      cases hw : (runWord s runs)[cyclicPrev i] with
      | true => rw [hw, ite_eq_left rfl] at h3; exact .inl ⟨rfl, h3.symm⟩
      | false =>
        right
        rw [← h3, hw, ite_eq_right (by simp), P490.ring_base_false hw]
        have hpos : 0 < C.filling.1 := by
          have := P490.ct_lt (b := false) (i := cyclicPrev i) hw
          rw [H.inner] at this; omega
        obtain ⟨b, hb⟩ := P490.bd_exists C.filling.2 hpos ((C.filling.1 - P490.ct (runWord s runs) false (cyclicPrev i).val) % C.filling.1)
        rw [hb]
        change sideOrigin M (T.dart (e (.inl (.inl (.inl b))))) ∈ _
        rw [← h1, ← D.child]; exact origin b
    have all : ∀ i, sideOrigin M (T.dart (e (.inr (i, false)))) ∈ C.cell := by
      by_contra hc
      push Not at hc
      obtain ⟨j, hj'⟩ := hc
      have h3 : ∀ i, sideOrigin M (T.dart (e (.inr (i, false)))) ∉ C.cell := fin_back (fun i hi => by
        rcases key i with ⟨-, h4⟩ | h4
        · rwa [h4] at hi
        · exact absurd h4 hi) hj'
      have hw : ∀ i : Fin (runWord s runs).length, (runWord s runs)[i] = true := fun i => by
        have h4 := ((key (cyclicNext i)).resolve_right (h3 _)).1
        exact (congrArg (fun i : Fin (runWord s runs).length => (runWord s runs)[i]) (P1616.prev_next i)).symm.trans h4
      have hz : C.filling.1 = 0 := by
        by_contra hz
        obtain ⟨i, h4, -⟩ := P490.ct_surj (w := runWord s runs) (b := false) (c := 0) (by rw [H.inner]; omega)
        rw [hw i] at h4; simp at h4
      obtain ⟨i, h4, -, h5⟩ := H.next_flipRoot
      have h6 := hpt hz hp
      change C.point = sideOrigin M (T.dart (diskNext _ (diskNext _ (diskFlip _ (P489.slot _ hp 0))))) at h6
      rw [root_slot hj hp, ← hj.1, ← hj.2.1] at h6
      change _ = sideOrigin M (T.dart (diskNext _ (e (faceNext _ _ _ (.inl (.inr true)))))) at h6
      rw [h5, ← hj.2.1, P490.next_ring, h4, ite_eq_left rfl] at h6
      exact h3 i (by change sideOrigin M (T.dart (e (.inr (i, !true)))) ∈ _; rw [← h6]; exact .inr ⟨hz, rfl⟩)
    obtain ⟨x, rfl⟩ := e.surjective a
    rcases x with ((x | x) | x) | ⟨i, b⟩
    · exact absurd (h1 x) (hnC x)
    · exact absurd ((h2 _).trans (by rw [r.apply_symm_apply]) : l (r.symm x) = _) (hnE _)
    · exact ((hj.2.2.1 _).2 hcr).elim
    · cases b
      · refine ⟨_, all i, ?_⟩
        rw [ha]; exact ⟨_, rfl⟩
      · refine ⟨_, all (cyclicNext i), ?_⟩
        have h3 : T.dart (e (.inr (cyclicNext i, false))) = tutteFlip M (.inl t) := by rw [← ha, ← hT.flip, ← hj.1]; rfl
        rw [h3, P490.flip_origin]; exact ⟨_, rfl⟩

end CriticalFK.P2064

import CriticalFK.P2127Scene
import CriticalFK.P2051Chain
import CriticalFK.P2051Plan

/-! P2127: terminal disks are rigid. Every clause of `P2051.LocalRigid` at a terminal is a statement on the darts of the filling, so it is the same in two scenes with the same data.
The start flags of both scenes must have bit false: else the colours of one scene can be exchanged. No exceptions, N = 0. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2127
open I01 S03 P656 P659 P1856 P2051

section one
variable {S : Scene} {k : ℕ} {D : EmbeddedDisk S.map}

theorem Term.flag (H : Term S k D) (n : ℕ) (c : Bool) (t : Fl S) :
    S.flag (k,n,c) = some t ↔ ∃ a, spotDart D.filling n c = some a ∧ D.dart a = .inl t := by
  obtain ⟨p, a, u, h1, h2, h3, -⟩ := H.piece
  have h4 : P1856.rawSides p = D.sides := by simp [P1856.rawSides, h2, h3]
  rw [← spot_flag H.loc]
  simp only [Scene.flag, h1, Option.bind_some, h4]

theorem Term.slot (H : Term S k D) (y n v : ℕ) : Slot S k y n v ↔ y = 0 ∧ ∃ r, rimDart D.filling n = some r ∧ sideNumber (D.dart r) = v := by
  obtain ⟨p, a, u, h1, h2, h3, h4⟩ := H.piece
  simp only [Slot, h4]
  rw [← rim_label]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨p, D, h1, h3, h⟩⟩
  rintro ⟨p', D', h5, h6, h7⟩
  obtain rfl := Option.some.inj (h1.symm.trans h5)
  obtain rfl := Option.some.inj (h3.symm.trans h6)
  exact h7

theorem Term.no_rim (H : Term S k D) (n : ℕ) (c : Bool) (y q : ℕ) : ¬ Rim S (k,n,c) y q := by
  obtain ⟨p, a, u, h1, h2, h3, -⟩ := H.piece
  rintro ⟨t, -, h⟩
  simp [rim, h1, h2, MosaicPiece.outputs] at h

/-- The base on the other side. -/
theorem Term.opp (H : Term S k D) {a} {t : Fl S} (ha : D.dart a = .inl t) :
    D.dart (diskFlip D.filling.2 (base D.filling a)) = .inr (triangleOf S.map (opp S t)) := by
  rw [H.loc.flip, (around H.loc ha).2, P70.tutteFlip_triangleOf]; rfl

theorem Term.behind (H : Term S k D) (n : ℕ) (c : Bool) (y m : ℕ) : Behind S (k,n,c) k y m ↔
    y = 0 ∧ ∃ a, spotDart D.filling n c = some a ∧ rimDart D.filling m = some (diskFlip D.filling.2 (base D.filling a)) := by
  constructor
  · rintro ⟨-, t, h1, h2⟩
    obtain ⟨a, h3, h4⟩ := (H.flag n c t).1 h1
    obtain ⟨h5, r, h6, h7⟩ := (H.slot _ _ _).1 h2
    have h8 := P656.sideNumber_injective h7
    rw [← H.opp h4] at h8
    exact ⟨h5, a, h3, h6.trans (congrArg some (H.inj h8))⟩
  · rintro ⟨h5, a, h3, h6⟩
    obtain ⟨t, h4⟩ := spot_crossed H.loc h3
    exact ⟨rfl, t, (H.flag n c t).2 ⟨a, h3, h4⟩, (H.slot _ _ _).2 ⟨h5, _, h6, by rw [H.opp h4]; rfl⟩⟩

theorem Term.glued (H : Term S k D) (y n y' n' : ℕ) : Glued S k y n y' n' ↔
    y = 0 ∧ y' = 0 ∧ ∃ r, rimDart D.filling n = some r ∧ rimDart D.filling n' = some (diskFlip D.filling.2 r) := by
  have flip {r} {t : Fl S} (hr : D.dart r = .inr (triangleOf S.map t)) : D.dart (diskFlip D.filling.2 r) = .inr (triangleOf S.map (P2051.opp S t)) := by
    rw [H.loc.flip, hr, P70.tutteFlip_triangleOf]; rfl
  constructor
  · rintro ⟨t, h1, h2⟩
    obtain ⟨h1, r, h3, h4⟩ := (H.slot _ _ _).1 h1
    obtain ⟨h2, r', h5, h6⟩ := (H.slot _ _ _).1 h2
    have h7 := flip (P656.sideNumber_injective h4)
    have h8 := P656.sideNumber_injective h6
    rw [← h7] at h8
    exact ⟨h1, h2, r, h3, h5.trans (congrArg some (H.inj h8))⟩
  · rintro ⟨h1, h2, r, h3, h5⟩
    have h6 : P490.Slot D.filling.2 r := by
      unfold rimDart at h3
      split_ifs at h3
      exact ⟨n, h3⟩
    cases hd : D.dart r with
    | inl t => exact absurd ((H.loc.cross r).2 ⟨t, hd⟩) h6.uncrossed
    | inr q =>
      obtain ⟨t, rfl⟩ := Quotient.exists_rep q
      exact ⟨t, (H.slot _ _ _).2 ⟨h1, r, h3, by rw [hd]; rfl⟩, (H.slot _ _ _).2 ⟨h2, _, h5, by rw [flip hd]; rfl⟩⟩

/-- Neighbours are read from the darts, the half and the side of the base. -/
theorem Term.across (H : Term S k D) {a a'} {t t' : Fl S} (ha : D.dart a = .inl t) (ha' : D.dart a' = .inl t') (i : Fin 3) :
    ST1.across S.map.1.val i t = t' ↔ if i = 1 then a' = diskFlip D.filling.2 a else
      if i = side S t then base D.filling a' = diskFlip D.filling.2 (base D.filling a) ∧ t'.2 = !t.2 else a' = twin D.filling a := by
  split_ifs with h1 h2
  · subst h1
    have h3 : D.dart (diskFlip D.filling.2 a) = .inl (ST1.across S.map.1.val 1 t) := by rw [H.loc.flip, ha]; rfl
    refine ⟨fun h => H.inj (by rw [ha', h3, h]), fun h => ?_⟩
    rw [h, h3] at ha'
    exact Sum.inl_injective ha'
  · subst h2
    change P2051.opp S t = t' ↔ _
    constructor
    · rintro rfl
      exact ⟨H.inj (by rw [H.opp ha, (around H.loc ha').2]), opp_bit S t⟩
    · rintro ⟨h3, h4⟩
      have h5 := (around H.loc ha').2
      rw [h3, H.opp ha] at h5
      refine label_bit S ?_ ((opp_bit S t).trans h4.symm)
      unfold label
      rw [Sum.inr_injective h5]
  · have h3 : ST1.across S.map.1.val i t = seam S.map t := by
      unfold seam
      congr 1
      unfold side at h2
      split_ifs at h2 ⊢ <;> revert h1 h2 <;> fin_cases i <;> simp
    rw [h3]
    have h4 := (around H.loc ha).1
    refine ⟨fun h => H.inj (by rw [ha', h4, h]), fun h => ?_⟩
    rw [h, h4] at ha'
    exact Sum.inl_injective ha'
end one

/-- **Two terminals with the same filling and the same colour are the same piece.** -/
theorem rigid {S S' : Scene} {k : ℕ} {F : S08.Filling} {b : Bool} {d : DiskDart F.2 → TutteSide S.map} {d' : DiskDart F.2 → TutteSide S'.map} {u u'}
    (H : Term S k ⟨F, d, u, b⟩) (H' : Term S' k ⟨F, d', u', b⟩) : LocalRigid S S' 0 k := by
  -- a place holds flags in both scenes or in none
  have both (n : ℕ) (c : Bool) : (S.flag (k,n,c) = none ∧ S'.flag (k,n,c) = none ∧ spotDart F n c = none) ∨
      ∃ a t t', spotDart F n c = some a ∧ d a = .inl t ∧ d' a = .inl t' ∧ S.flag (k,n,c) = some t ∧ S'.flag (k,n,c) = some t' := by
    cases h : spotDart F n c with
    | none =>
      refine .inl ⟨Option.eq_none_iff_forall_ne_some.2 fun t ht => ?_, Option.eq_none_iff_forall_ne_some.2 fun t ht => ?_, rfl⟩
      · obtain ⟨a, h1, -⟩ := (H.flag n c t).1 ht
        exact absurd (h.symm.trans h1) (by simp)
      · obtain ⟨a, h1, -⟩ := (H'.flag n c t).1 ht
        exact absurd (h.symm.trans h1) (by simp)
    | some a =>
      obtain ⟨t, h1⟩ := spot_crossed H.loc h
      obtain ⟨t', h2⟩ := spot_crossed H'.loc h
      exact .inr ⟨a, t, t', rfl, h1, h2, (H.flag n c t).2 ⟨a, h, h1⟩, (H'.flag n c t').2 ⟨a, h, h2⟩⟩
  have sides {a : DiskDart F.2} {t t'} (h1 : d a = .inl t) (h2 : d' a = .inl t') : t.2 = t'.2 ∧ side S t = side S' t' := by
    obtain ⟨h3, h4⟩ := half H.loc H'.loc h1 h2
    refine ⟨h3, ?_⟩
    unfold side
    by_cases h5 : t.1.1 ∈ S.map.2
    · rw [ite_eq_left h5, ite_eq_left (h4.1 h5)]
    · rw [ite_eq_right h5, ite_eq_right fun h => h5 (h4.2 h)]
  refine ⟨fun n c => ?_, fun n c n' c' => ?_, fun n c y p => ?_, fun y n => ?_, fun n c y m => ?_, fun y n y' n' => ?_, ∅, by simp, ?_⟩
  · rcases both n c with ⟨h1, h2, -⟩ | ⟨a, t, t', -, h1, h2, h3, h4⟩
    · rw [h1, h2]; rfl
    · rw [h3, h4, Option.map_some, Option.map_some, (sides h1 h2).1, (sides h1 h2).2]
  · rcases both n c with ⟨h1, h2, -⟩ | ⟨a, t, t', -, h1, h2, h3, h4⟩ <;> rcases both n' c' with ⟨g1, g2, -⟩ | ⟨a₁, t₁, t₁', -, g1, g2, g3, g4⟩
    · simp [h1, h2, g1, g2]
    · simp [h1, h2, g3, g4]
    · simp [h3, h4, g1, g2]
    · rw [h3, h4, g3, g4, Option.some.injEq, Option.some.injEq]
      constructor
      · rintro rfl
        obtain rfl := H.inj (h1.trans g1.symm)
        exact Sum.inl_injective (h2.symm.trans g2)
      · rintro rfl
        obtain rfl := H'.inj (h2.trans g2.symm)
        exact Sum.inl_injective (h1.symm.trans g1)
  · exact iff_of_false (H.no_rim n c y p) (H'.no_rim n c y p)
  · simp only [H.slot, H'.slot]
    constructor <;> rintro ⟨v, h, r, hr, -⟩ <;> exact ⟨_, h, r, hr, rfl⟩
  · rw [H.behind, H'.behind]
  · rw [H.glued, H'.glued]
  · rintro ⟨k₁, n, c⟩ - hk ⟨k₂, n', c'⟩ hk' i -
    dsimp only at hk hk'
    subst hk hk'
    unfold To
    rcases both n c with ⟨h1, h2, -⟩ | ⟨a, t, t', -, h1, h2, h3, h4⟩
    · simp [h1, h2]
    rcases both n' c' with ⟨g1, g2, -⟩ | ⟨a₁, t₁, t₁', -, g1, g2, g3, g4⟩
    · simp [g1, g2]
    have e1 := H.across h1 g1 i
    have e2 := H'.across h2 g2 i
    rw [(sides h1 h2).2, (sides h1 h2).1, (sides g1 g2).1] at e1
    simp only [h3, h4, g3, g4, Option.some.injEq, exists_eq_left']
    exact eq_comm.trans ((e1.trans e2.symm).trans eq_comm)

/-- **Terminal disks are rigid**, for scenes whose start flags have bit false. -/
theorem local_rigid {S S' : Scene} (hF : S.Fit) (hF' : S'.Fit) (hb : S.real.sample.2.2.2 = false) (hb' : S'.real.sample.2.2.2 = false)
    (h : S.data = S'.data) (hP : Plain S) (hP' : Plain S') {k : ℕ} {a t} (hk : request S k = some (.terminal a t)) : LocalRigid S S' 0 k := by
  obtain ⟨a', t', hk', hc⟩ := same_blue h hk
  obtain ⟨D, H, h1⟩ := term_disk hF hb hP hk
  obtain ⟨D', H', h2⟩ := term_disk hF' hb' hP' hk'
  have h3 := same_filling hF hF' hP h H H'
  have h4 : D'.blue = D.blue := h2.trans (hc.trans h1.symm)
  obtain ⟨F, d, u, b⟩ := D
  obtain ⟨F', d', u', b'⟩ := D'
  dsimp only at h3 h4
  subst h3 h4
  exact rigid H H'

/-- The text of `P2051.Gap1` with the missing hypothesis on the start flags. -/
def Gap1 : Prop := Base → ∃ N : ℕ → ℕ, ∀ S S' : Scene, S.Fit → S'.Fit → S.real.sample.2.2.2 = false → S'.real.sample.2.2.2 = false →
  S.data = S'.data → Plain S → Plain S' → ∀ k a t, request S k = some (.terminal a t) → LocalRigid S S' (N S.data.1) k

theorem Gap1_holds : Gap1 := fun _ => ⟨fun _ => 0, fun _ _ hF hF' hb hb' h hP hP' _ _ _ hk => local_rigid hF hF' hb hb' h hP hP' hk⟩

/-- `P2051.Gap1` itself, as soon as `Scene.Fit` contains the bit. -/
theorem Gap1_if (hbit : ∀ S : Scene, S.Fit → S.real.sample.2.2.2 = false) : P2051.Gap1 :=
  fun _ => ⟨fun _ => 0, fun _ _ hF hF' h hP hP' _ _ _ hk => local_rigid hF hF' (hbit _ hF) (hbit _ hF') h hP hP' hk⟩

end CriticalFK.P2127
#print axioms CriticalFK.P2127.Gap1_holds
#print axioms CriticalFK.P2127.Gap1_if

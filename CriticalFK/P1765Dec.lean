import CriticalFK.P1765Bis

/-! P1765: the decomposition of a rooted disk at its root (a bridge or a ring), and the correspondence of the two pieces in two disks which
agree outside of an exchanged part S lying in one piece (or nowhere). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1765
open S03 Function I01 S08 S48 P490

/-- `A`, `B` are the two pieces at the root: `inl i` a bridge with a first piece of length i, `inr w` a ring with the word w. -/
def Dec (F : Filling) : ℕ ⊕ List Bool → Piece F → Piece F → Prop
  | .inl i, A, B => A.filling.1 = i ∧ A.filling.1 + B.filling.1 + 2 = F.1 ∧
      ∃ e : BridgeDart A.filling.2 B.filling.2 ≃ DiskDart F.2, BJoin A.filling.2 B.filling.2 F e ∧
        (∀ a, A.dart a = e (.inl (.inl a))) ∧ ∀ a, B.dart a = e (.inl (.inr a))
  | .inr w, A, B => RW A.filling.2 B.filling.2 w ∧ B.filling.1 + 2 = F.1 + ct w true w.length ∧
      ∃ e : FaceDart A.filling.2 B.filling.2 w.length ≃ DiskDart F.2, FJoin A.filling.2 B.filling.2 w F e ∧
        (∀ a, A.dart a = e (.inl (.inl (.inl a)))) ∧ ∀ a, B.dart a = e (.inl (.inl (.inr a)))

/-- The exchanged part lies in one of the pieces, or nowhere. -/
def Sep {F : Filling} (S : DiskDart F.2 → Prop) (A B : Piece F) : Prop :=
  (∀ a, ¬ S a) ∨ (∀ a, S a → a ∈ Set.range A.dart) ∨ ∀ a, S a → a ∈ Set.range B.dart

variable {F F' : Filling} {σ : DiskDart F.2 → DiskDart F'.2 → Prop} {S : DiskDart F.2 → Prop} {S' : DiskDart F'.2 → Prop}
  {sh sh' : ℕ ⊕ List Bool} {A B : Piece F} {A' B' : Piece F'}

theorem Dec.sub (h : Dec F sh A B) : Sub F A ∧ Sub F B ∧ Disjoint (Set.range A.dart) (Set.range B.dart) := by
  obtain ⟨A, f⟩ := A
  obtain ⟨B, g⟩ := B
  cases sh with
  | inl i =>
    obtain ⟨-, hT, e, J, h1, h2⟩ := h
    rw [show f = fun a => e (.inl (.inl a)) from funext h1, show g = fun a => e (.inl (.inr a)) from funext h2]
    refine ⟨bridge_sub_left J hT, bridge_sub_right J hT, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simpa using e.injective hb
  | inr w =>
    obtain ⟨H, hT, e, J, h1, h2⟩ := h
    rw [show f = fun a => e (.inl (.inl (.inl a))) from funext h1, show g = fun a => e (.inl (.inl (.inr a))) from funext h2]
    refine ⟨face_sub_inner H J hT, face_sub_outer H J hT, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    simpa using e.injective hb

/-- What the comparison of two decompositions gives. -/
structure Corr (σ : DiskDart F.2 → DiskDart F'.2 → Prop) (A B : Piece F) (A' B' : Piece F') : Prop where
  perA : A'.filling.1 = A.filling.1
  perB : B'.filling.1 = B.filling.1
  slotsA : ∀ i a a', boundaryDart A.filling.2 i = some a → boundaryDart A'.filling.2 i = some a' → σ (A.dart a) (A'.dart a')
  slotsB : ∀ i a a', boundaryDart B.filling.2 i = some a → boundaryDart B'.filling.2 i = some a' → σ (B.dart a) (B'.dart a')
  rest : ∀ a', a' ∈ Set.range A'.dart ∨ a' ∈ Set.range B'.dart ∨ ∃ a, σ a a' ∧ a ∉ Set.range A.dart ∧ a ∉ Set.range B.dart

theorem Dec.root (h : Dec F sh A B) (hp : 0 < F.1) : ∃ a, boundaryDart F.2 0 = some a ∧ a ∉ Set.range A.dart ∧ a ∉ Set.range B.dart := by
  cases sh with
  | inl i =>
    obtain ⟨-, hT, e, J, h1, h2⟩ := h
    refine ⟨_, J.2.2.2 0 hp, ?_, ?_⟩ <;> rintro ⟨a, ha⟩
    · rw [h1] at ha; simpa using e.injective ha
    · rw [h2] at ha; simpa using e.injective ha
  | inr w =>
    obtain ⟨H, hT, e, J, h1, h2⟩ := h
    refine ⟨_, J.2.2.2 0 hp, ?_, ?_⟩ <;> rintro ⟨a, ha⟩
    · rw [h1] at ha; simpa using e.injective ha
    · rw [h2] at ha; simpa using e.injective ha

theorem Sep.out {a : DiskDart F.2} (h : Sep S A B) (h1 : a ∉ Set.range A.dart) (h2 : a ∉ Set.range B.dart) : ¬ S a := fun hs => by
  rcases h with h | h | h
  · exact h a hs
  · exact h1 (h a hs)
  · exact h2 (h a hs)

/-- **The two decompositions have the same shape, and their pieces have the same boundaries.** -/
theorem dec_corr (h : Bis F F' σ S S') (hD : Dec F sh A B) (hD' : Dec F' sh' A' B') (hS : Sep S A B) : sh = sh' ∧ Corr σ A B A' B' := by
  cases sh with
  | inl i =>
    obtain ⟨hi, hT, e, J, h1, h2⟩ := hD
    have out : ∀ b, e (.inr b) ∉ Set.range A.dart ∧ e (.inr b) ∉ Set.range B.dart := fun b => by
      constructor <;> rintro ⟨a, ha⟩
      · rw [h1] at ha; simpa using e.injective ha
      · rw [h2] at ha; simpa using e.injective ha
    have h0 : ¬ S (e (.inr false)) := hS.out (out _).1 (out _).2
    cases sh' with
    | inl i' =>
      obtain ⟨hi', hT', e', J', h1', h2'⟩ := hD'
      obtain ⟨p1, p2, p3, p4, p5⟩ := bridge_bis h J hT J' hT' h0
      refine ⟨by rw [← hi, ← hi', p1], p1.symm, p2.symm, fun i a a' ha ha' => ?_, fun i a a' ha ha' => ?_, fun a' => ?_⟩
      · rw [h1, h1']; exact p4 i a a' ha ha'
      · rw [h2, h2']; exact p5 i a a' ha ha'
      · obtain ⟨y, rfl⟩ := e'.surjective a'
        rcases y with (y | y) | b
        · exact .inl ⟨y, h1' y⟩
        · exact .inr (.inl ⟨y, h2' y⟩)
        · refine .inr (.inr ⟨e (.inr b), ?_, out b⟩)
          cases b
          · exact join_root h J J'
          · exact p3
    | inr w =>
      obtain ⟨H, hT', e', J', -, -⟩ := hD'
      exact (mixed h J hT H J' hT' h0).elim
  | inr w =>
    obtain ⟨H, hT, e, J, h1, h2⟩ := hD
    have o1 : ∀ b, e (.inl (.inr b)) ∉ Set.range A.dart ∧ e (.inl (.inr b)) ∉ Set.range B.dart := fun b => by
      constructor <;> rintro ⟨a, ha⟩
      · rw [h1] at ha; simpa using e.injective ha
      · rw [h2] at ha; simpa using e.injective ha
    have o2 : ∀ b, e (.inr b) ∉ Set.range A.dart ∧ e (.inr b) ∉ Set.range B.dart := fun b => by
      constructor <;> rintro ⟨a, ha⟩
      · rw [h1] at ha; simpa using e.injective ha
      · rw [h2] at ha; simpa using e.injective ha
    have h0 := hS.out (o1 false).1 (o1 false).2
    cases sh' with
    | inl i' =>
      obtain ⟨hi', hT', e', J', -, -⟩ := hD'
      exact (mixed' h J' hT' H J hT h0).elim
    | inr w' =>
      obtain ⟨H', hT', e', J', h1', h2'⟩ := hD'
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := face_bis h H J hT H' J' hT' h0 fun y => hS.out (o2 y).1 (o2 y).2
      refine ⟨by rw [p1], p2.symm, p3.symm, fun i a a' ha ha' => ?_, fun i a a' ha ha' => ?_, fun a' => ?_⟩
      · rw [h1, h1']; exact p6 i a a' ha ha'
      · rw [h2, h2']; exact p7 i a a' ha ha'
      · obtain ⟨y, rfl⟩ := e'.surjective a'
        rcases y with ((y | y) | b) | y
        · exact .inl ⟨y, h1' y⟩
        · exact .inr (.inl ⟨y, h2' y⟩)
        · refine .inr (.inr ⟨e (.inl (.inr b)), ?_, o1 b⟩)
          cases b
          · exact join_root h J J'
          · exact p4
        · obtain ⟨z, hz⟩ := p5 y
          exact .inr (.inr ⟨_, hz, o2 z⟩)

/-- One piece A of F and the piece A' of F' correspond. -/
structure Half (σ : DiskDart F.2 → DiskDart F'.2 → Prop) (S : DiskDart F.2 → Prop) (S' : DiskDart F'.2 → Prop) (A : Piece F) (A' : Piece F') :
    Prop where
  sub : Sub F A
  sub' : Sub F' A'
  per : A'.filling.1 = A.filling.1
  slots : ∀ i a a', boundaryDart A.filling.2 i = some a → boundaryDart A'.filling.2 i = some a' → σ (A.dart a) (A'.dart a')
  mem : ∀ a a', σ a a' → (a ∈ Set.range A.dart ↔ a' ∈ Set.range A'.dart)
  sep : ((∀ a, S a → a ∉ Set.range A.dart) ∧ ∀ a', S' a' → a' ∉ Set.range A'.dart) ∨
    ((∃ a, S a) ∧ (∀ a, S a → a ∈ Set.range A.dart) ∧ ∀ a', S' a' → a' ∈ Set.range A'.dart)

/-- Every dart of A' is related to a dart of A or lies in the exchanged part. -/
theorem cover (h : Bis F F' σ S S') (hA : Sub F A) (hA' : Sub F' A') (hp : A'.filling.1 = A.filling.1)
    (hs : ∀ i a a', boundaryDart A.filling.2 i = some a → boundaryDart A'.filling.2 i = some a' → σ (A.dart a) (A'.dart a'))
    (hS : (∀ a, S a → a ∉ Set.range A.dart) ∨ ∀ a, S a → a ∈ Set.range A.dart) (c' : DiskDart A'.filling.2) :
    (∃ c, σ (A.dart c) (A'.dart c')) ∨ (S' (A'.dart c') ∧ (¬ ∃ a, σ a (A'.dart c')) ∧ ∀ a, S a → a ∈ Set.range A.dart) := by
  have hp' : 0 < A'.filling.1 := pos_of_dart c'
  have slot : ∀ i c', boundaryDart A'.filling.2 i = some c' → ∃ c, boundaryDart A.filling.2 i = some c ∧ σ (A.dart c) (A'.dart c') := by
    intro i c' hc
    obtain ⟨c, hc'⟩ := bd_exists A.filling.2 (by omega) i
    exact ⟨c, hc', hs i c c' hc' hc⟩
  -- it is enough to know that the dart is in S' and S is inside of A
  have weak : ∀ c', S' (A'.dart c') → (∀ a, S a → a ∈ Set.range A.dart) →
      (∃ c, σ (A.dart c) (A'.dart c')) ∨ (S' (A'.dart c') ∧ (¬ ∃ a, σ a (A'.dart c')) ∧ ∀ a, S a → a ∈ Set.range A.dart) := by
    intro c' h1 h2
    by_cases h3 : ∃ a, σ a (A'.dart c')
    · obtain ⟨a, ha⟩ := h3
      obtain ⟨c, rfl⟩ := h2 a ((h.mem _ _ ha).2 h1)
      exact .inl ⟨c, ha⟩
    · exact .inr ⟨h1, h3, h2⟩
  refine connected A'.filling.2 (S := fun c' => (∃ c, σ (A.dart c) (A'.dart c')) ∨
    (S' (A'.dart c') ∧ (¬ ∃ a, σ a (A'.dart c')) ∧ ∀ a, S a → a ∈ Set.range A.dart)) ?_ ?_ ?_ c'
  · intro a ha
    obtain ⟨c, -, h1⟩ := slot 0 a ha
    exact .inl ⟨c, h1⟩
  · intro a ha
    by_cases hb : Slot A'.filling.2 a
    · obtain ⟨i, hi⟩ := hb
      obtain ⟨c, -, h1⟩ := slot _ _ (bd_next _ hi)
      exact .inl ⟨c, h1⟩
    rw [(hA'.next a hb).1]
    rcases ha with ⟨c, hc⟩ | ⟨h1, h2, h3⟩
    · have hc' : ¬ Slot A.filling.2 c := by
        rintro ⟨i, hi⟩
        obtain ⟨b, hb'⟩ := bd_exists A'.filling.2 hp' i
        have := hA'.inj ((h.one _ _ _ _ (hs i c b hi hb') hc).1 rfl)
        exact hb ⟨i, this ▸ hb'⟩
      refine .inl ⟨diskNext _ c, ?_⟩
      rw [(hA.next c hc').1]
      exact h.next _ _ hc
    · have h4 := h.next' _ h1 h2
      have := weak (diskNext _ a) (by rw [(hA'.next a hb).1]; exact h4) h3
      rwa [(hA'.next a hb).1] at this
  · intro a ha
    have go : S' (A'.dart a) → (∀ a, S a → a ∈ Set.range A.dart) → _ := fun h1 h2 =>
      weak (diskFlip _ a) (by rw [hA'.flip]; exact h.flip' _ h1) h2
    rcases ha with ⟨c, hc⟩ | ⟨h1, h2, h3⟩
    · by_cases hc' : S (A.dart c)
      · refine go ((h.mem _ _ hc).1 hc') ?_
        rcases hS with hS | hS
        · exact (hS _ hc' ⟨c, rfl⟩).elim
        · exact hS
      · refine .inl ⟨diskFlip _ c, ?_⟩
        rw [hA.flip, hA'.flip]
        exact h.flip _ _ hc hc'
    · exact go h1 h3

theorem half_of (h : Bis F F' σ S S') (hA : Sub F A) (hA' : Sub F' A') (hp : A'.filling.1 = A.filling.1)
    (hs : ∀ i a a', boundaryDart A.filling.2 i = some a → boundaryDart A'.filling.2 i = some a' → σ (A.dart a) (A'.dart a'))
    (hS : (∀ a, S a → a ∉ Set.range A.dart) ∨ ((∃ a, S a) ∧ ∀ a, S a → a ∈ Set.range A.dart))
    (hR : ∀ a', a' ∈ Set.range A'.dart ∨ (∃ a, σ a a' ∧ a ∉ Set.range A.dart) ∨ (S' a' ∧ ∀ a, S a → a ∉ Set.range A.dart)) :
    Half σ S S' A A' := by
  have hc := cover h hA hA' hp hs (hS.imp_right (·.2))
  have hm : ∀ a a', σ a a' → (a ∈ Set.range A.dart ↔ a' ∈ Set.range A'.dart) := by
    intro a a' ha
    constructor
    · intro h1
      rcases hR a' with h2 | ⟨b, h2, h3⟩ | ⟨h2, h3⟩
      · exact h2
      · exact (h3 ((h.one _ _ _ _ h2 ha).2 rfl ▸ h1)).elim
      · exact (h3 a ((h.mem _ _ ha).2 h2) h1).elim
    · rintro ⟨c', rfl⟩
      rcases hc c' with ⟨c, h1⟩ | ⟨-, h2, -⟩
      · exact ⟨c, (h.one _ _ _ _ h1 ha).2 rfl⟩
      · exact (h2 ⟨a, ha⟩).elim
  refine ⟨hA, hA', hp, hs, hm, ?_⟩
  rcases hS with hS | ⟨hS0, hS⟩
  · refine .inl ⟨hS, ?_⟩
    rintro _ h1 ⟨c', rfl⟩
    rcases hc c' with ⟨c, h2⟩ | ⟨-, h2, h3⟩
    · exact hS _ ((h.mem _ _ h2).2 h1) ⟨c, rfl⟩
    · by_cases h4 : ∃ a, S a
      · obtain ⟨a, ha⟩ := h4; exact hS a ha (h3 a ha)
      · exact h.emp (fun a ha => h4 ⟨a, ha⟩) _ h1
  · refine .inr ⟨hS0, hS, fun a' h1 => ?_⟩
    rcases hR a' with h2 | ⟨b, h2, h3⟩ | ⟨h2, h3⟩
    · exact h2
    · exact (h3 (hS b ((h.mem _ _ h2).2 h1))).elim
    · obtain ⟨a, ha⟩ := hS0
      exact (h3 a ha (hS a ha)).elim

/-- **Both pieces correspond.** -/
theorem dec_half (h : Bis F F' σ S S') (hD : Dec F sh A B) (hD' : Dec F' sh' A' B') (hS : Sep S A B) :
    sh = sh' ∧ Half σ S S' A A' ∧ Half σ S S' B B' := by
  obtain ⟨h0, hC⟩ := dec_corr h hD hD' hS
  obtain ⟨a1, a2, a3⟩ := hD.sub
  obtain ⟨b1, b2, b3⟩ := hD'.sub
  have a3' := Set.disjoint_left.1 a3
  have sA : (∀ a, S a → a ∉ Set.range A.dart) ∨ ((∃ a, S a) ∧ ∀ a, S a → a ∈ Set.range A.dart) := by
    by_cases he : ∃ a, S a
    · rcases hS with h | h | h
      · exact .inl fun a ha => (h a ha).elim
      · exact .inr ⟨he, h⟩
      · exact .inl fun a ha h1 => a3' h1 (h a ha)
    · exact .inl fun a ha => (he ⟨a, ha⟩).elim
  have sB : (∀ a, S a → a ∉ Set.range B.dart) ∨ ((∃ a, S a) ∧ ∀ a, S a → a ∈ Set.range B.dart) := by
    by_cases he : ∃ a, S a
    · rcases hS with h | h | h
      · exact .inl fun a ha => (h a ha).elim
      · exact .inl fun a ha h1 => a3' (h a ha) h1
      · exact .inr ⟨he, h⟩
    · exact .inl fun a ha => (he ⟨a, ha⟩).elim
  have cA := cover h a1 b1 hC.perA hC.slotsA (sA.imp_right (·.2))
  have cB := cover h a2 b2 hC.perB hC.slotsB (sB.imp_right (·.2))
  refine ⟨h0, half_of h a1 b1 hC.perA hC.slotsA sA fun a' => ?_, half_of h a2 b2 hC.perB hC.slotsB sB fun a' => ?_⟩
  · rcases hC.rest a' with h1 | ⟨c, rfl⟩ | ⟨a, h1, h2, -⟩
    · exact .inl h1
    · rcases cB c with ⟨b, hb⟩ | ⟨h1, -, h2⟩
      · exact .inr (.inl ⟨_, hb, fun h => a3' h ⟨b, rfl⟩⟩)
      · exact .inr (.inr ⟨h1, fun a ha h => a3' h (h2 a ha)⟩)
    · exact .inr (.inl ⟨a, h1, h2⟩)
  · rcases hC.rest a' with ⟨c, rfl⟩ | h1 | ⟨a, h1, -, h2⟩
    · rcases cA c with ⟨b, hb⟩ | ⟨h1, -, h2⟩
      · exact .inr (.inl ⟨_, hb, fun h => a3' ⟨b, rfl⟩ h⟩)
      · exact .inr (.inr ⟨h1, fun a ha h => a3' (h2 a ha) h⟩)
    · exact .inl h1
    · exact .inr (.inl ⟨a, h1, h2⟩)

end CriticalFK.P1765

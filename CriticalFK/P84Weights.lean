import CriticalFK.P84Sphere

/-! Loops and triangles of the glued map: one ring loop, plus the loops of the
two disks; the ring triangles, plus the triangles of the two disks. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

/-- Two crossed darts on one face, or on one edge. -/
def LoopRel {X : Type} (a p : Perm X) (cr : X → Prop) (x y : {x // cr x}) : Prop :=
  p.SameCycle x.val y.val ∨ a x.val = y.val

abbrev LoopSet {X : Type} (a p : Perm X) (cr : X → Prop) := Quot (LoopRel a p cr)
def lps {X : Type} (a p : Perm X) (cr : X → Prop) : ℕ := Nat.card (LoopSet a p cr)

theorem same_forward {X : Type} [Finite X] {p : Perm X} (Q : X → Prop) (h : ∀ x, Q x → Q (p x))
    {x y : X} (hs : p.SameCycle x y) (hx : Q x) : Q y := by
  obtain ⟨n, rfl⟩ := hs.exists_nat_pow_eq
  induction n with
  | zero => exact hx
  | succ n ih => rw [pow_succ']; exact h _ (ih ⟨n, by rw [zpow_natCast]⟩)

theorem lps_iso {X Z : Type} [Finite X] [Finite Z] {a p : Perm X} {cr : X → Prop} {a' p' : Perm Z}
    {cr' : Z → Prop} (f : X ≃ Z) (h : Iso a p cr a' p' cr' f) : lps a p cr = lps a' p' cr' := by
  refine Nat.card_congr (Quot.congr (f.subtypeEquiv h.cross) fun x y => ?_)
  refine or_congr (sameCycle_iso f h.face _ _) ?_
  change a x.val = y.val ↔ a' (f x.val) = f y.val
  rw [← h.flip, f.injective.eq_iff]

theorem loopCount_eq {e : ℕ+} (T : Decorated e) :
    loopCount T = lps (edgeFlip e) (faceRotation T.1.val) (dcr T) := by
  unfold loopCount lps
  rw [← Nat.card_eq_fintype_card]
  have hr : ∀ x y : {a : Dart e // a.1 ∈ T.2}, (loopGraph T).Adj x y ↔ x ≠ y ∧
      (LoopRel (edgeFlip e) (faceRotation T.1.val) (dcr T) x y ∨
        LoopRel (edgeFlip e) (faceRotation T.1.val) (dcr T) y x) := by
    intro x y
    refine and_congr Iff.rfl (or_congr ?_ ?_) <;>
    exact or_congr (P73.face_eq_iff_sameCycle T.1 _ _) Iff.rfl
  refine Nat.card_congr ⟨fun L => Quot.lift (Quot.mk _) (fun x y h =>
      P70.reachable_invariant (loopGraph T) (Quot.mk _) (fun u v huv => ?_) h) L,
    Quot.lift (loopGraph T).connectedComponentMk (fun x y h => ?_), ?_, ?_⟩
  · rcases ((hr u v).mp huv).2 with h | h
    · exact Quot.sound h
    · exact (Quot.sound h).symm
  · by_cases hxy : x = y
    · rw [hxy]
    · exact SimpleGraph.ConnectedComponent.sound ((hr x y).mpr ⟨hxy, Or.inl h⟩).reachable
  · rintro ⟨x⟩; rfl
  · rintro ⟨x⟩; rfl

theorem disk_loops {k : ℕ} (D : Disk k) : lps (dA D) (dP D) (diskCrossed D) = diskLoops D := by
  cases D with
  | inl u =>
    have : IsEmpty (LoopSet (dA (.inl u : Disk k)) (dP (.inl u)) (diskCrossed (.inl u))) :=
      ⟨fun x => Quot.rec (motive := fun _ => False) (fun x => Fin.elim0 x.val) (fun _ _ _ => rfl) x⟩
    exact Nat.card_of_isEmpty
  | inr T => exact (loopCount_eq _).symm

theorem disk_volume {k : ℕ} (D : Disk k) : cyc (dP D) = diskVolume D + one (0 < k) := by
  cases D with
  | inl u =>
    have h : IsEmpty (DiskDart (.inl u : Disk k)) := inferInstanceAs (IsEmpty (Fin 0))
    have h1 := cyc_le (dP (.inl u : Disk k))
    rw [Nat.card_of_isEmpty] at h1
    rw [one_neg (by have := u.2; omega)]
    change _ = 0
    omega
  | inr T =>
    rw [one_pos T.2.property.1]
    have h : Fintype.card (Face (representative T.2.val).1.val) =
      cyc (faceRotation (representative T.2.val).1.val) := cyc_eq_vertexCount _
    have h0 : 0 < Fintype.card (Face (representative T.2.val).1.val) :=
      Fintype.card_pos_iff.mpr ⟨faceOf _ (root T.1)⟩
    change cyc (faceRotation (representative T.2.val).1.val) =
      Fintype.card (Face (representative T.2.val).1.val) - 1 + 1
    omega

theorem lps_sum {X Z : Type} [Finite X] [Finite Z] (a p : Perm X) (a' p' : Perm Z)
    (cr : X ⊕ Z → Prop) : lps (X := X ⊕ Z) (sumCongr a a') (sumCongr p p') cr =
      lps a p (fun x => cr (.inl x)) + lps a' p' (fun x => cr (.inr x)) := by
  have hl : ∀ (x : X) (y : X ⊕ Z), (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inl x) y → ∃ x', y = .inl x' ∧ p.SameCycle x x' :=
    fun x y h => same_forward (fun y => ∃ x', y = .inl x' ∧ p.SameCycle x x')
      (by rintro _ ⟨x', rfl, h⟩; exact ⟨_, rfl, h.apply_right⟩) h ⟨x, rfl, .rfl⟩
  have hr : ∀ (x : Z) (y : X ⊕ Z), (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inr x) y → ∃ x', y = .inr x' ∧ p'.SameCycle x x' :=
    fun x y h => same_forward (fun y => ∃ x', y = .inr x' ∧ p'.SameCycle x x')
      (by rintro _ ⟨x', rfl, h⟩; exact ⟨_, rfl, h.apply_right⟩) h ⟨x, rfl, .rfl⟩
  have hl' : ∀ x x', p.SameCycle x x' → (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inl x) (.inl x') :=
    fun x x' h => same_forward (fun x' => (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inl x) (.inl x'))
      (fun x' h => h.apply_right) h .rfl
  have hr' : ∀ x x', p'.SameCycle x x' → (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inr x) (.inr x') :=
    fun x x' h => same_forward (fun x' => (show Perm (X ⊕ Z) from sumCongr p p').SameCycle (.inr x) (.inr x'))
      (fun x' h => h.apply_right) h .rfl
  unfold lps
  rw [← Nat.card_sum]
  let f : {y // cr y} → LoopSet a p (fun x => cr (.inl x)) ⊕ LoopSet a' p' (fun x => cr (.inr x)) :=
    fun y => match y with
    | ⟨.inl x, h⟩ => .inl (Quot.mk _ ⟨x, h⟩)
    | ⟨.inr x, h⟩ => .inr (Quot.mk _ ⟨x, h⟩)
  refine Nat.card_congr ⟨Quot.lift f ?_, Sum.elim
    (Quot.lift (fun x => Quot.mk _ ⟨.inl x.val, x.property⟩) ?_)
    (Quot.lift (fun x => Quot.mk _ ⟨.inr x.val, x.property⟩) ?_), ?_, ?_⟩
  · rintro ⟨x | x, hx⟩ ⟨y, hy⟩ (h | h)
    · obtain ⟨x', rfl, h'⟩ := hl _ _ h
      exact congrArg Sum.inl (Quot.sound (Or.inl h'))
    · change Sum.inl (a x) = y at h
      subst h
      exact congrArg Sum.inl (Quot.sound (Or.inr rfl))
    · obtain ⟨x', rfl, h'⟩ := hr _ _ h
      exact congrArg Sum.inr (Quot.sound (Or.inl h'))
    · change Sum.inr (a' x) = y at h
      subst h
      exact congrArg Sum.inr (Quot.sound (Or.inr rfl))
  · rintro x y (h | h)
    · exact Quot.sound (Or.inl (hl' _ _ h))
    · exact Quot.sound (Or.inr (congrArg Sum.inl h))
  · rintro x y (h | h)
    · exact Quot.sound (Or.inl (hr' _ _ h))
    · exact Quot.sound (Or.inr (congrArg Sum.inr h))
  · rintro ⟨x | x, hx⟩ <;> rfl
  · rintro (x | x) <;> (obtain ⟨x, rfl⟩ := Quot.exists_rep x; rfl)

/-- The ring adds exactly one loop. -/
theorem lps_glue {R I : Type} [Finite R] [Finite I] [Nonempty I] (G : RingData R I)
    (cr : G.Y → Prop) (h1 : ∀ i b, cr (.inr (i, b))) (h2 : ∀ i, ¬ cr (.inl (G.base i))) :
    lps G.flipP G.nextP cr = lps G.a G.p (fun x => cr (.inl x)) + 1 := by
  have hout : ∀ x, cr (.inl x) → ∀ i, G.base i ≠ x := by
    rintro x hx i rfl; exact h2 i hx
  have hl : ∀ x y, cr (.inl x) → G.nextP.SameCycle (.inl x) y →
      ∃ x', y = .inl x' ∧ G.p.SameCycle x x' := by
    intro x y hx h
    obtain ⟨x', h3, -, h4⟩ := same_forward (p := G.nextP)
      (fun y => ∃ x', y = .inl x' ∧ (∀ i, G.base i ≠ x') ∧ G.p.SameCycle x x')
      (by rintro _ ⟨x', rfl, h3, h⟩
          exact ⟨_, G.gNext_out x' h3, G.p_out x' h3, h.apply_right⟩) h ⟨x, rfl, hout x hx, .rfl⟩
    exact ⟨x', h3, h4⟩
  have hl' : ∀ x x', cr (.inl x) → G.p.SameCycle x x' → G.nextP.SameCycle (.inl x) (.inl x') := by
    intro x x' hx h
    refine (same_forward (p := G.p)
      (fun x' => (∀ i, G.base i ≠ x') ∧ G.nextP.SameCycle (.inl x) (.inl x')) ?_ h
        ⟨hout x hx, .rfl⟩).2
    rintro x' ⟨h3, h⟩
    refine ⟨G.p_out x' h3, ?_⟩
    have := h.apply_right
    change G.nextP.SameCycle _ (G.gNext (.inl x')) at this
    rwa [G.gNext_out x' h3] at this
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let q : (y : G.Y) → cr y → LoopSet G.flipP G.nextP cr := fun y h => Quot.mk _ ⟨y, h⟩
  have hsame : ∀ i, q (.inr (i, true)) (h1 _ _) = q (.inr (i, false)) (h1 _ _) := by
    intro i
    have h : q (.inr (i, G.w i)) (h1 _ _) = q (.inr (i, !G.w i)) (h1 _ _) := by
      refine Quot.sound (Or.inl ?_)
      have : G.nextP.SameCycle (.inr (i, G.w i)) (G.gNext (.inr (i, G.w i))) :=
        (Perm.SameCycle.refl G.nextP _).apply_right
      rwa [G.gNext_same] at this
    cases hw : G.w i <;> rw [hw] at h
    · exact h.symm
    · exact h
  have hring : ∀ i b, q (.inr (i, b)) (h1 _ _) = q (.inr (i₀, true)) (h1 _ _) := by
    have ht : ∀ i, q (.inr (i, true)) (h1 _ _) = q (.inr (i₀, true)) (h1 _ _) := by
      refine fun i => G.ind_fwd (Q := fun i => q (.inr (i, true)) (h1 _ _) =
        q (.inr (i₀, true)) (h1 _ _)) (j := i₀) (fun i hi => ?_) rfl i
      rw [hsame, ← hi]
      have h : LoopRel G.flipP G.nextP cr ⟨.inr (i, true), h1 _ _⟩ ⟨.inr (G.s i, false), h1 _ _⟩ :=
        Or.inr rfl
      exact (Quot.sound h).symm
    rintro i (_ | _)
    · rw [← hsame, ht]
    · exact ht i
  have hc : lps G.a G.p (fun x => cr (.inl x)) + 1 =
      Nat.card (Option (LoopSet G.a G.p (fun x => cr (.inl x)))) := Finite.card_option.symm
  rw [hc]
  let f : {y // cr y} → Option (LoopSet G.a G.p (fun x => cr (.inl x))) :=
    fun y => match y with
    | ⟨.inl x, h⟩ => some (Quot.mk _ ⟨x, h⟩)
    | ⟨.inr _, _⟩ => none
  refine Nat.card_congr ⟨Quot.lift f ?_, fun o => o.elim (q (.inr (i₀, true)) (h1 _ _))
    (Quot.lift (fun x => q (.inl x.val) x.property) ?_), ?_, ?_⟩
  · rintro ⟨x | x, hx⟩ ⟨y, hy⟩ (h | h)
    · obtain ⟨x', rfl, h'⟩ := hl _ _ hx h
      exact congrArg some (Quot.sound (Or.inl h'))
    · change Sum.inl (G.a x) = y at h
      subst h
      exact congrArg some (Quot.sound (Or.inr rfl))
    · rcases y with y | y
      · obtain ⟨x', h3, -⟩ := hl _ _ hy h.symm
        cases h3
      · rfl
    · rcases x with ⟨i, _ | _⟩ <;> (cases h; rfl)
  · rintro x y (h | h)
    · exact Quot.sound (Or.inl (hl' _ _ x.property h))
    · exact Quot.sound (Or.inr (congrArg Sum.inl h))
  · rintro ⟨x | ⟨i, b⟩, hx⟩
    · rfl
    · exact (hring i b).symm
  · rintro (_ | x)
    · rfl
    · obtain ⟨x, rfl⟩ := Quot.exists_rep x; rfl

/-- Triangles and loops of the glued sphere. -/
theorem glue_counts {k l : ℕ} (hkl : 0 < k + l) (w : RingWord k l) (D : Disk k) (E : Disk l)
    (al ph : Perm (RingDart D E)) (ha : ∀ y, al y = ringFlip D E y)
    (hp : ∀ y, ph y = ringNext w D E y) :
    cyc ph = diskVolume D + diskVolume E + (k + l) ∧
      lps al ph (ringCrossed D E) = diskLoops D + diskLoops E + 1 := by
  obtain ⟨G, ga, gp, gw, gs, gb, gf, gn⟩ := glue_exists hkl w D E
  have : Nonempty (Fin (k+l)) := ⟨⟨0, hkl⟩⟩
  have e1 : al = G.flipP := Equiv.ext fun y => (ha y).trans (gf y).symm
  have e2 : ph = G.nextP := Equiv.ext fun y => (hp y).trans (gn y).symm
  subst e1 e2
  constructor
  · have h := G.face_count
    have hb : one G.HasBlue = one (0 < k) := by
      congr 1; unfold HasBlue; rw [gw]; exact propext (word_blue w)
    have hr : one G.HasRed = one (0 < l) := by
      congr 1; unfold HasRed; rw [gw]; exact propext (word_red w)
    rw [hb, hr, gp, cyc_sum, disk_volume, disk_volume, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h
    omega
  · have hbx : ∀ i, ¬ ringCrossed D E (.inl (G.base i)) := by
      intro i
      obtain ⟨cD, -, hD⟩ := disk_color D
      obtain ⟨cE, -, hE⟩ := disk_color E
      have h := gb i
      unfold ringBase at h
      split_ifs at h with hw
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨d, h1, h2⟩ := h
        rw [← Sum.inl.inj h2]; exact (hD _ d h1).2
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨d, h1, h2⟩ := h
        rw [← Sum.inl.inj h2]; exact (hE _ d h1).2
    rw [lps_glue G (ringCrossed D E) (fun _ _ => trivial) hbx, ga, gp, lps_sum,
      ← disk_loops D, ← disk_loops E]
    rfl

#print axioms glue_counts
end CriticalFK.P84

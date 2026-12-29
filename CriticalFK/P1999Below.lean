import CriticalFK.P1999Events
import CriticalFK.P1999Once

/-! P1999: two callers with corresponding explorations are the same caller (`Same`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1999
open ST1 S03 S08 I01 P526 P656 P659 P1948

theorem pick {α β : Type*} {W : α → β → Prop} {Df : α → α → Prop} {as : List α} {bs : List β} (hR : List.Forall₂ W as bs)
    (hD : as.Pairwise Df) (hs : ∀ a b, Df a b → Df b a) (hno : ∀ a a' b, W a b → W a' b → ¬ Df a a') {l : ℕ} {a : α} {b : β}
    (ha : as[l]? = some a) (hb : b ∈ bs) (hab : W a b) : bs[l]? = some b := by
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hb
  have h1 := forall₂_get hR m
  rw [hm] at h1
  cases h2 : as[m]? with
  | none => rw [h2] at h1; cases h1
  | some a' =>
    rw [h2] at h1
    cases h1 with
    | some h1 =>
      by_cases hl : l = m
      · rw [hl]; exact hm
      · exfalso
        obtain ⟨hl1, rfl⟩ := List.getElem?_eq_some_iff.1 ha
        obtain ⟨hm1, rfl⟩ := List.getElem?_eq_some_iff.1 h2
        have hp := List.pairwise_iff_getElem.1 hD
        rcases Nat.lt_or_gt_of_ne hl with h | h
        · exact hno _ _ _ hab h1 (hp _ _ _ _ h)
        · exact hno _ _ _ hab h1 (hs _ _ (hp _ _ _ _ h))

variable {k : ℕ} {x y : FiniteSample k} {π : Equiv.Perm (Dart (ST4.size k))}
  (h : Carries π (representative x.1.1) (representative y.1.1))

/-- The disk E is the disk D after relabelling. -/
def Placed (D : EmbeddedDisk (representative x.1.1)) (E : EmbeddedDisk (representative y.1.1)) : Prop :=
  DiskRel (Moved π (representative x.1.1) (representative y.1.1)) D E ∧ (D.filling.1 = 0 → E.point = home h D.point)

variable {h}

theorem Placed.cell {D E} (hp : Placed h D E) : home h '' D.cell = E.cell := cell_move h hp.1 hp.2

theorem Placed.range {D E} (hp : Placed h D E) : P913.rg E = sideOf π _ _ '' P913.rg D := by
  obtain ⟨e, he⟩ := hp.1
  ext b
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := cast_surj e a
    exact ⟨_, ⟨a, rfl⟩, (he a).symm⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, he a⟩

theorem Placed.per {D E} (hp : Placed h D E) : E.filling.1 = D.filling.1 := (congrArg Sigma.fst hp.1.choose).symm

/-- Different disks go to different disks. -/
theorem Placed.differ {D D' E E'} (hp : Placed h D E) (hp' : Placed h D' E') : Differ E E' ↔ Differ D D' := by
  unfold Differ
  rw [hp.range, hp'.range, disjoint_image_iff (sideOf_injective h), hp.per, hp'.per]
  refine and_congr Iff.rfl (forall_congr' fun h0 => forall_congr' fun h1 => ?_)
  rw [hp.2 h0, hp'.2 h1, Ne, (home h).injective.eq_iff]

theorem differ_self (D : EmbeddedDisk (representative x.1.1)) : ¬ Differ D D := fun h => h.ne rfl
theorem differ_symm {D E : EmbeddedDisk (representative x.1.1)} (h : Differ D E) : Differ E D :=
  ⟨h.1.symm, fun h0 h1 he => h.2 h1 h0 he.symm⟩

theorem Placed.not_differ {D D' E} (hp : Placed h D E) (hp' : Placed h D' E) : ¬ Differ D D' :=
  fun hd => differ_self E ((hp.differ hp').2 hd)
theorem Placed.not_differ' {D E E'} (hp : Placed h D E) (hp' : Placed h D E') : ¬ Differ E E' :=
  fun hd => differ_self D ((hp.differ hp').1 hd)

variable (h)
/-- The explorations of c and d correspond, and their children are in the relation W. -/
structure Local (W : FanCaller (representative x.1.1) → FanCaller (representative y.1.1) → Prop)
    (c : FanCaller (representative x.1.1)) (d : FanCaller (representative y.1.1)) : Prop where
  flags : ∀ t, moveFlag π t ∈ d.disk.flags ↔ t ∈ c.disk.flags
  blue : d.disk.blue = c.disk.blue
  cell : home h '' c.disk.cell = d.disk.cell
  kids : List.Forall₂ W (callerChildren x c) (callerChildren y d)
  raw : List.Forall₂ W (rawChildren x c) (rawChildren y d)
  len : (callerTrace x c).length = (callerTrace y d).length
  step : ∀ l e e' z z', (callerTrace x c)[l]? = some e → (callerTrace y d)[l]? = some e' →
    P872.before (P872.start x c) (callerTrace x c) l = some z → P872.before (P872.start y d) (callerTrace y d) l = some z' →
    home h '' exposedOperation x z e = exposedOperation y z' e'
  last : home h '' (lastDisk x c).cell = (lastDisk y d).cell
  fine : Faith c.disk ∧ Located c.disk
  fine' : Faith d.disk ∧ Located d.disk

variable {h} {W : FanCaller (representative x.1.1) → FanCaller (representative y.1.1) → Prop}
  {c : FanCaller (representative x.1.1)} {d : FanCaller (representative y.1.1)}

theorem raw_step {k : ℕ} {x : FiniteSample k} {c : FanCaller (representative x.1.1)} {l : ℕ} {e}
    (he : (callerTrace x c)[l]? = some e) : (rawChildren x c)[l]? = some (detachedCaller x c e) := by
  unfold rawChildren
  rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 he).1), List.getElem?_map, he]
  rfl

theorem Local.pair (L : Local h W c d) (l : ℕ) {P : PeelEvent (representative x.1.1) → Prop}
    {Q : PeelEvent (representative y.1.1) → Prop}
    (hPQ : ∀ e e', (callerTrace x c)[l]? = some e → (callerTrace y d)[l]? = some e' →
      W (detachedCaller x c e) (detachedCaller y d e') → (Q e' ↔ P e)) :
    (∃ e, (callerTrace y d)[l]? = some e ∧ Q e) ↔ ∃ e, (callerTrace x c)[l]? = some e ∧ P e := by
  rcases Nat.lt_or_ge l (callerTrace x c).length with hl | hl
  · have hl' := L.len ▸ hl
    have h1 := List.getElem?_eq_getElem hl
    have h2 := List.getElem?_eq_getElem hl'
    have h3 := forall₂_get L.raw l
    rw [raw_step h1, raw_step h2] at h3
    cases h3 with
    | some h3 =>
      have := hPQ _ _ h1 h2 h3
      simp only [h1, h2, Option.some.injEq, exists_eq_left', this]
  · rw [List.getElem?_eq_none hl, List.getElem?_eq_none (L.len ▸ hl)]
    simp

variable (hW : ∀ c d, W c d → Placed h c.disk d.disk)
include hW

theorem Local.out (L : Local h W c d) (i l : ℕ) : Out y d i l ↔ Out x c i l := by
  refine L.pair l fun e e' he he' hee => ?_
  have hk := forall₂_get (forall₂_members L.kids) i
  constructor
  · intro h1
    rw [h1] at hk
    cases h2 : (callerChildren x c)[i]? with
    | none => rw [h2] at hk; cases hk
    | some a =>
      rw [h2] at hk
      cases hk with
      | some hk =>
        rw [← raw_step he]
        exact (pick (W := fun b a => W a b) (Df := fun u v => Differ u.disk v.disk) L.raw.flip (raw_differ L.fine'.1 L.fine'.2)
          (fun _ _ => differ_symm) (fun _ _ _ ha hb => (hW _ _ ha).not_differ' (hW _ _ hb)) (raw_step he')
          (raw_perm.mem_iff.1 hk.1) hk.2.2).symm
  · intro h1
    rw [h1] at hk
    cases h2 : (callerChildren y d)[i]? with
    | none => rw [h2] at hk; cases hk
    | some a =>
      rw [h2] at hk
      cases hk with
      | some hk =>
        rw [← raw_step he']
        exact (pick (Df := fun u v => Differ u.disk v.disk) L.raw (raw_differ L.fine.1 L.fine.2)
          (fun _ _ => differ_symm) (fun _ _ _ ha hb => (hW _ _ ha).not_differ (hW _ _ hb)) (raw_step he)
          (raw_perm.mem_iff.1 hk.2.1) hk.2.2).symm

theorem Local.past (L : Local h W c d) (i : Option ℕ) (l : ℕ) : Past y d i l ↔ Past x c i l := by
  simp only [Past, L.out hW]
theorem Local.ahead (L : Local h W c d) (i : Option ℕ) (l : ℕ) : Ahead y d i l ↔ Ahead x c i l := by
  simp only [Ahead, L.out hW]

omit hW in
theorem before_some {k : ℕ} {x : FiniteSample k} {c : FanCaller (representative x.1.1)} {l : ℕ} {e}
    (he : (callerTrace x c)[l]? = some e) : ∃ z, P872.before (P872.start x c) (callerTrace x c) l = some z := by
  unfold P872.before
  split_ifs with h0
  · exact ⟨_, rfl⟩
  · have := (List.getElem?_eq_some_iff.mp he).1
    rw [List.getElem?_eq_getElem (by omega)]
    exact ⟨_, rfl⟩

omit hW in
theorem image_mem {A : Set (FlagSphere (representative x.1.1).1.val)} {B : Set (FlagSphere (representative y.1.1).1.val)}
    (hAB : home h '' A = B) (q) : home h q ∈ B ↔ q ∈ A := by
  rw [← hAB, (home h).injective.mem_set_image]

/-- **Windows are moved to windows.** -/
theorem Local.window (L : Local h W c d) (i i' : Option ℕ) : windowCell y d i i' = home h '' windowCell x c i i' := by
  have key : ∀ q, home h q ∈ windowCell y d i i' ↔ q ∈ windowCell x c i i' := by
    intro q
    refine or_congr ?_ (and_congr Iff.rfl (and_congr (by rw [L.past hW, L.len]) (image_mem L.last q)))
    refine exists_congr fun l => L.pair l fun e e' he he' hee => ?_
    rw [L.past hW, L.ahead hW]
    refine and_congr Iff.rfl (and_congr Iff.rfl (or_congr ?_ ?_))
    · have := (hW _ _ hee).cell
      rw [P505.detachedCaller_disk, P505.detachedCaller_disk] at this
      exact image_mem this q
    · obtain ⟨z, hz⟩ := before_some he
      obtain ⟨z', hz'⟩ := before_some he'
      simp only [hz, hz', Option.some.injEq, exists_eq_left']
      exact image_mem (L.step l e e' z z' he he' hz hz') q
  ext q
  obtain ⟨q, rfl⟩ := (home h).surjective q
  rw [key, (home h).injective.mem_set_image]

theorem Local.member (L : Local h W c d) (i i' : Option ℕ) (n : ℕ) :
    (∃ l, Out y d n l ∧ Past y d i l ∧ Ahead y d i' l) ↔ ∃ l, Out x c n l ∧ Past x c i l ∧ Ahead x c i' l := by
  simp only [L.out hW, L.past hW, L.ahead hW]

/-- If the children are the same callers, so is the caller. -/
theorem Local.same (L : Local h W c d) (hS : ∀ c d, W c d → Same x y h c d) : Same x y h c d := by
  refine ⟨L.flags, L.blue, ?_, ?_⟩
  · rintro ⟨a, o⟩
    cases a with
    | nil =>
      cases o with
      | none => exact L.cell.symm
      | some o => exact L.window hW o.1 o.2
    | cons i a =>
      have hk := forall₂_get L.kids i
      unfold pieceCell
      simp only [descendCaller]
      cases h1 : (callerChildren x c)[i]? <;> cases h2 : (callerChildren y d)[i]? <;> rw [h1, h2] at hk
      · simp
      · cases hk
      · cases hk
      · cases hk with
        | some hk => exact (hS _ _ hk).cells (a, o)
  · rintro ⟨a, o⟩ n
    cases o with
    | none => exact Iff.rfl
    | some o =>
      cases a with
      | nil =>
        simp only [Member, descendCaller, Option.some.injEq, exists_eq_left']
        exact L.member hW o.1 o.2 n
      | cons i a =>
        have hk := forall₂_get L.kids i
        simp only [Member, descendCaller]
        cases h1 : (callerChildren x c)[i]? <;> cases h2 : (callerChildren y d)[i]? <;> rw [h1, h2] at hk
        · simp
        · cases hk
        · cases hk
        · cases hk with
          | some hk => exact (hS _ _ hk).members (a, some o) n
/-- **A relation which passes to the children makes the callers the same.** -/
theorem bisim_same (hL : ∀ c d, W c d → Local h W c d) (T : W c d) : Same x y h c d := by
  have key : ∀ (a : S12.Address) c d, W c d → (∀ o, pieceCell y d (a,o) = home h '' pieceCell x c (a,o)) ∧
      ∀ o n, Member y d (a,o) n ↔ Member x c (a,o) n := by
    intro a
    induction a with
    | nil =>
      intro c d T
      have L := hL _ _ T
      refine ⟨fun o => ?_, fun o n => ?_⟩
      · cases o with
        | none => exact L.cell.symm
        | some o => exact L.window hW o.1 o.2
      · cases o with
        | none => exact Iff.rfl
        | some o =>
          simp only [Member, descendCaller, Option.some.injEq, exists_eq_left']
          exact L.member hW o.1 o.2 n
    | cons i a ih =>
      intro c d T
      have hk := forall₂_get (hL _ _ T).kids i
      cases h1 : (callerChildren x c)[i]? <;> cases h2 : (callerChildren y d)[i]? <;> rw [h1, h2] at hk
      · refine ⟨fun o => ?_, fun o n => ?_⟩
        · simp [pieceCell, descendCaller, h1, h2]
        · cases o <;> simp [Member, descendCaller, h1, h2]
      · cases hk
      · cases hk
      · cases hk with
        | some hk =>
          have := ih _ _ hk
          refine ⟨fun o => ?_, fun o n => ?_⟩
          · have h3 := this.1 o
            simp only [pieceCell, descendCaller, h1, h2, Option.bind_some] at h3 ⊢
            exact h3
          · have h3 := this.2 o n
            cases o with
            | none => exact Iff.rfl
            | some o =>
              simp only [Member, descendCaller, h1, h2, Option.bind_some] at h3 ⊢
              exact h3
  have L := hL _ _ T
  exact ⟨L.flags, L.blue, fun w => (key w.1 c d T).1 w.2, fun w n => (key w.1 c d T).2 w.2 n⟩
end CriticalFK.P1999

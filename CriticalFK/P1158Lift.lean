import CriticalFK.P1158Defs
import CriticalFK.P1311Slices
import CriticalFK.P913Disjoint

/-! P1158: two samples which agree outside of one disk. `Outside x x' D D' ρ`: the map of x' is the map
of x with the disk D replaced by D'; ρ relates the Tutte darts of all triangles outside. `Tape`: the
two tapes agree on all keys which are read outside. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1158
open I01 P594

abbrev Sd (x : PalmSample) := S03.TutteSide (ST1.representative x.2.1.1.1)
abbrev ED (x : PalmSample) := EmbeddedDisk (ST1.representative x.2.1.1.1)
abbrev FC (x : PalmSample) := FanCaller (ST1.representative x.2.1.1.1)
abbrev rg {x : PalmSample} (D : ED x) : Set (Sd x) := Set.range D.dart

/-- The embedded disk without its anchor, which is a free choice at positive perimeter. -/
abbrev Core (x : PalmSample) := (Σ F : S08.Filling, S03.DiskDart F.2 → Sd x) × Bool

def core {x : PalmSample} (D : ED x) : Core x := (⟨D.filling,D.dart⟩,D.blue)

def ofCore {x : PalmSample} (q : Core x) : ED x := ⟨q.1.1,q.1.2,x.2.2,q.2⟩

@[simp] theorem core_ofCore {x : PalmSample} (q : Core x) : core (ofCore q) = q := rfl

/-- The caller at address l has the disk D. -/
def HoleDisk (l : S12.Address) (x : PalmSample) (D : ED x) : Prop :=
  ∃ d, finiteCaller x l = some d ∧ core d.disk = core D

/-- The darts of the triangles inside of D (the boundary darts belong to triangles outside). -/
def Inner {x : PalmSample} (D : ED x) : Set (Sd x) :=
  {a | ∃ b, D.dart b = a ∧ ¬ P490.Slot D.filling.2 b}

/-- The disk D of x and the disk D' of x' have the same outside. -/
structure Outside (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop) : Prop where
  bit : x.2.2.2 = false
  bit' : x'.2.2.2 = false
  pos : 0 < D.filling.1
  per : D'.filling.1 = D.filling.1
  blue : D'.blue = D.blue
  inj : Function.Injective D.dart
  inj' : Function.Injective D'.dart
  located : P659.Located D
  located' : P659.Located D'
  left : ∀ a, (∃ a', ρ a a') ↔ a ∉ Inner D
  right : ∀ a', (∃ a, ρ a a') ↔ a' ∉ Inner D'
  one : ∀ a b a' b', ρ a a' → ρ b b' → (a = b ↔ a' = b')
  next : ∀ a a', ρ a a' → ρ (S03.tutteNext _ a) (S03.tutteNext _ a')
  flip : ∀ a a', ρ a a' → a ∉ rg D → ρ (S03.tutteFlip _ a) (S03.tutteFlip _ a')
  link : ∀ a a', ρ a a' → ((∃ t, a = .inl t) ↔ ∃ t, a' = .inl t)
  color : ∀ a a', ρ a a' → P70.sideColor _ a = P70.sideColor _ a'
  slots : ∀ i b b', S03.boundaryDart D.filling.2 i = some b →
    S03.boundaryDart D'.filling.2 i = some b' → ρ (D.dart b) (D'.dart b')
  start : ρ (.inl x.2.2) (.inl x'.2.2)

/-- Numbers of the same outer dart. -/
def Lab {x x' : PalmSample} (ρ : Sd x → Sd x' → Prop) (i i' : ℕ) : Prop :=
  ∃ a a', ρ a a' ∧ sideNumber a = i ∧ sideNumber a' = i'

/-- Birth keys of the same boundary, a nonempty set of outer darts. -/
def KeyLift {x x' : PalmSample} (ρ : Sd x → Sd x' → Prop) (K K' : List ℕ) : Prop :=
  ∃ (c : ℕ) (v v' : List ℕ), c ≤ 1 ∧ v ≠ [] ∧ List.Forall₂ (Lab ρ) v v' ∧
    K = c :: 0 :: v.mergeSort (· ≤ ·) ∧ K' = c :: 0 :: v'.mergeSort (· ≤ ·)

/-- The tapes agree outside: coins of the loops, sources, targets and local tapes of the disks with
a boundary outside, and the private tapes which do not name a disk. -/
structure Tape (x x' : PalmSample) (ρ : Sd x → Sd x' → Prop) : Prop where
  loops : ∀ s s', ρ (.inl s) (.inl s') →
    x.2.1.2 (0,[],physicalLoopKey (ST1.representative x.2.1.1.1) s) =
      x'.2.1.2 (0,[],physicalLoopKey (ST1.representative x'.2.1.1.1) s')
  births : ∀ q : Fin 6, q = 1 ∨ q = 2 → ∀ K K', KeyLift ρ K K' → ∀ j,
    x.2.1.2 (q,K,j) = x'.2.1.2 (q,K',j)
  localTape : ∀ K K', KeyLift ρ K K' → ∀ i k j,
    x.2.1.2 (5,[Encodable.encode K,i,k],j) = x'.2.1.2 (5,[Encodable.encode K',i,k],j)
  fixed : ∀ L : List ℕ, L.length ≠ 3 → ∀ j, x.2.1.2 (5,L,j) = x'.2.1.2 (5,L,j)

def withTape (x : PalmSample) (u : Seeds) : PalmSample := ⟨x.1,(x.2.1.1,u),x.2.2⟩

/-- The disk E of x and the disk E' of x' correspond. Either E is apart from D and E' is the same
filling at the corresponding place, or E contains D and E' is E with D replaced by D'. -/
structure DiskLift {x x' : PalmSample} (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop)
    (E : ED x) (E' : ED x') : Prop where
  per : E'.filling.1 = E.filling.1
  blue : E'.blue = E.blue
  slots : ∀ i b b', S03.boundaryDart E.filling.2 i = some b →
    S03.boundaryDart E'.filling.2 i = some b' → ρ (E.dart b) (E'.dart b')
  mem : ∀ a a', ρ a a' → (a ∈ rg E ↔ a' ∈ rg E')
  cases : (Disjoint (rg E) (rg D) ∧ Disjoint (rg E') (rg D') ∧ P659.DiskRel ρ E E') ∨
    (rg D ⊆ rg E ∧ rg D' ⊆ rg E' ∧
      S03.diskVolume E'.filling.2 + S03.diskVolume D.filling.2 =
        S03.diskVolume E.filling.2 + S03.diskVolume D'.filling.2)

def FrameLift {x x' : PalmSample} (ρ : Sd x → Sd x' → Prop) (b b' : S08.SlotFrame) : Prop :=
  Lab ρ b.target b'.target ∧ Lab ρ b.active b'.active ∧
    List.Forall₂ (Lab ρ) b.left b'.left ∧ List.Forall₂ (Lab ρ) b.right b'.right

structure EventLift {x x' : PalmSample} (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop)
    (e : PeelEvent (ST1.representative x.2.1.1.1)) (e' : PeelEvent (ST1.representative x'.2.1.1.1)) :
    Prop where
  step : e.step = e'.step
  child : DiskLift D D' ρ e.child e'.child
  after : DiskLift D D' ρ e.after.disk e'.after.disk
  frame : FrameLift ρ e.after.frame e'.after.frame

structure CallerLift {x x' : PalmSample} (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop)
    (c : FC x) (c' : FC x') : Prop where
  disk : DiskLift D D' ρ c.disk c'.disk
  source : c'.sourceIndex = c.sourceIndex
  fresh : c'.fresh = c.fresh
  positive : c'.positive = c.positive
  rim : List.Forall₂ (Lab ρ) c.originalRim c'.originalRim
  eligible : List.Forall₂ (Lab ρ) c.eligible c'.eligible
  pool : 0 < c.disk.filling.1 → KeyLift ρ c.poolKey c'.poolKey
  rimless : c.disk.filling.1 = 0 → c.originalRim = [] ∧ c'.originalRim = []
  direction : callerDirection x'.2.1 c' = callerDirection x.2.1 c

/-- The disk D is cut off by a step of a route at or below the caller c. -/
def CutBelow {x : PalmSample} (D : ED x) (c : FC x) : Prop :=
  ∃ a g, descendCaller x.2.1 c a = some g ∧ ∃ e ∈ callerTrace x.2.1 g, core e.child = core D

/-- Corresponding routes: the steps of a route correspond, also its end, if the disk D is apart from
the caller, or is cut off at or below it. -/
def TraceLift : Prop :=
  ∀ (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop),
    Outside x x' D D' ρ → Tape x x' ρ → ∀ (c : FC x) (c' : FC x'),
      P656.CallerValid c → P656.CallerValid c' → P659.Located c.disk → P659.Located c'.disk →
      CallerLift D D' ρ c c' → (Disjoint (rg c.disk) (rg D) ∨ CutBelow D c) →
        List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')

/-- The two fans correspond outside of the address l. -/
structure FanLift (l : S12.Address) (x x' : PalmSample) (D : ED x) (D' : ED x')
    (ρ : Sd x → Sd x' → Prop) : Prop where
  hole : HoleDisk l x' D'
  callers : ∀ a, (l <+: a → a = l) →
    Option.Rel (CallerLift D D' ρ) (finiteCaller x a) (finiteCaller x' a) ∧ (Cut x a ↔ Cut x' a)
  traces : ∀ a, ¬ l <+: a → ∀ c c', finiteCaller x a = some c → finiteCaller x' a = some c' →
    List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')
  mosaic : ∀ b e, mosaicCaller x b = some e → ¬ rg e.disk ⊆ rg D →
    ∃ e', mosaicCaller x' b = some e' ∧ CallerLift D D' ρ e e' ∧
      List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 e) (callerTrace x'.2.1 e')
  mosaic' : ∀ b e', mosaicCaller x' b = some e' → ¬ rg e'.disk ⊆ rg D' →
    ∃ e, mosaicCaller x b = some e ∧ CallerLift D D' ρ e e' ∧
      List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 e) (callerTrace x'.2.1 e')

theorem Outside.symm {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}
    (h : Outside x x' D D' ρ) : Outside x' x D' D (fun a b => ρ b a) where
  bit := h.bit'
  bit' := h.bit
  pos := by rw [h.per]; exact h.pos
  per := h.per.symm
  blue := h.blue.symm
  inj := h.inj'
  inj' := h.inj
  located := h.located'
  located' := h.located
  left := h.right
  right := h.left
  one a b a' b' h1 h2 := (h.one a' b' a b h1 h2).symm
  next a a' h1 := h.next a' a h1
  flip a a' h1 h2 := by
    refine h.flip a' a h1 fun h3 => h2 ?_
    obtain ⟨b, rfl⟩ := h3
    have hs : P490.Slot D.filling.2 b := by
      by_contra hn
      exact (h.left _).1 ⟨a, h1⟩ ⟨b, rfl, hn⟩
    obtain ⟨i, hi⟩ := hs
    obtain ⟨b', hb'⟩ := P490.bd_exists D'.filling.2 (by rw [h.per]; exact h.pos) i
    exact ⟨b', ((h.one _ _ _ _ (h.slots i b b' hi hb') h1).1 rfl)⟩
  link a a' h1 := (h.link a' a h1).symm
  color a a' h1 := (h.color a' a h1).symm
  slots i b b' h1 h2 := h.slots i b' b h2 h1
  start := h.start

/-- On outer darts, "in the disk" corresponds. -/
theorem Outside.mem {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}
    (h : Outside x x' D D' ρ) {a a'} (h1 : ρ a a') : a ∈ rg D ↔ a' ∈ rg D' := by
  have key : ∀ {y y' : PalmSample} {E : ED y} {E' : ED y'} {σ : Sd y → Sd y' → Prop},
      Outside y y' E E' σ → ∀ {b b'}, σ b b' → b ∈ rg E → b' ∈ rg E' := by
    intro y y' E E' σ h b b' h1 h3
    obtain ⟨b, rfl⟩ := h3
    have hs : P490.Slot E.filling.2 b := by
      by_contra hn
      exact (h.left _).1 ⟨_, h1⟩ ⟨b, rfl, hn⟩
    obtain ⟨i, hi⟩ := hs
    obtain ⟨c, hc⟩ := P490.bd_exists E'.filling.2 (by rw [h.per]; exact h.pos) i
    exact ⟨c, ((h.one _ _ _ _ (h.slots i b c hi hc) h1).1 rfl)⟩
  exact ⟨key h h1, key h.symm h1⟩

theorem Outside.trans {x y z : PalmSample} {D : ED x} {E : ED y} {F : ED z}
    {ρ : Sd x → Sd y → Prop} {σ : Sd y → Sd z → Prop}
    (h : Outside x y D E ρ) (h' : Outside y z E F σ) :
    Outside x z D F (fun a c => ∃ b, ρ a b ∧ σ b c) where
  bit := h.bit
  bit' := h'.bit'
  pos := h.pos
  per := h'.per.trans h.per
  blue := h'.blue.trans h.blue
  inj := h.inj
  inj' := h'.inj'
  located := h.located
  located' := h'.located'
  left a := by
    refine ⟨fun ⟨c, b, h1, _⟩ => (h.left a).1 ⟨b, h1⟩, fun h1 => ?_⟩
    obtain ⟨b, hb⟩ := (h.left a).2 h1
    obtain ⟨c, hc⟩ := (h'.left b).2 ((h.right b).1 ⟨a, hb⟩)
    exact ⟨c, b, hb, hc⟩
  right c := by
    refine ⟨fun ⟨a, b, _, h1⟩ => (h'.right c).1 ⟨b, h1⟩, fun h1 => ?_⟩
    obtain ⟨b, hb⟩ := (h'.right c).2 h1
    obtain ⟨a, ha⟩ := (h.right b).2 ((h'.left b).1 ⟨c, hb⟩)
    exact ⟨a, b, ha, hb⟩
  one a b a' b' := fun ⟨u, h1, h2⟩ ⟨v, h3, h4⟩ =>
    (h.one a b u v h1 h3).trans (h'.one u v a' b' h2 h4)
  next a c := fun ⟨b, h1, h2⟩ => ⟨_, h.next a b h1, h'.next b c h2⟩
  flip a c := fun ⟨b, h1, h2⟩ h3 =>
    ⟨_, h.flip a b h1 h3, h'.flip b c h2 fun h4 => h3 ((h.mem h1).2 h4)⟩
  link a c := fun ⟨b, h1, h2⟩ => (h.link a b h1).trans (h'.link b c h2)
  color a c := fun ⟨b, h1, h2⟩ => (h.color a b h1).trans (h'.color b c h2)
  slots i b b' h1 h2 := by
    obtain ⟨e, he⟩ := P490.bd_exists E.filling.2 (by rw [h.per]; exact h.pos) i
    exact ⟨_, h.slots i b e h1 he, h'.slots i e b' he h2⟩
  start := ⟨_, h.start, h'.start⟩

end CriticalFK.P1158

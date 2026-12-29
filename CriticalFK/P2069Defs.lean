import CriticalFK.P1995Defs
import CriticalFK.P2067Rel
import CriticalFK.P965Assembly
import CriticalFK.P1302Defs
import CriticalFK.P1821

/-! P2069: the notions of the plan for `P1995.Gap4`. x is a surface with a good chart at p, y a surface over a linked input which is cut near an exact cut. The two charts have DIFFERENT lists of
requests (other names, cutoffs, ranks), so nothing here speaks about one list for both. A `Stage` is a finite map with a scale, a list and marks; `stages` is the sequence of stages of one surface.
Callers are named by the number i of a request and a length n: the prefix of length n of its address (`Stage.addr`). Cuts are named by the pieces which begin or end there (`Tick`).
* `Near A T`: at points of y near the exact cut, outside of a null set, A between the two sequences of stages gives T.
* TRAP: two lengths of one side at DIFFERENT times are not compared alike in x and y, since lengths outside of W differ. Only slots which are present at one time have the same order. So every place carries
  the time at which it is read (`Loc`), and passes to another time only if it survives (`Reads.stay`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2069
open I01 P1995

/-! ## Stages -/

/-- A finite map, a scale, a list of requests and marks. -/
structure Stage where
  x : PalmSample
  P : ℝ
  h : ℕ
  m : MosaicMarks

/-- A relation between two sequences of stages. -/
abbrev Rel := (ℕ → Stage) → (ℕ → Stage) → Prop

def stages {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (h : ℕ) (p : Ω × MosaicMarks) (j : ℕ) : Stage := ⟨x.primary.finite j p.1,x.primary.scale j,h,p.2⟩

/-- Near an exact cut, outside of a null set of points of y, A gives T. -/
def Near (A T : Rel) : Prop := OnLinks fun x y z a _ _ e G m Γ => ∃ N : Set (_ × MosaicMarks), MeasurableSet N ∧ (y.primary.law.prod mosaicMarkLaw) N = 0 ∧
  AtExact x y z a e G m Γ fun p ω' h' l' w₀ => ∃ V ∈ 𝓝 w₀, ∀ w ∈ V, mixed e ω' l' w₀ w ∉ N →
    A (stages x e.1.key.requests p) (stages y h' (mixed e ω' l' w₀ w)) → T (stages x e.1.key.requests p) (stages y h' (mixed e ω' l' w₀ w))

/-- No premise. -/
def Any : Rel := fun _ _ => True

namespace Stage
variable (S : Stage)

/-- Request number i. -/
def req (i : ℕ) : Option MosaicRequest := (mosaicRequests S.h)[i]?
/-- Piece number i. -/
def piece (i : ℕ) : Option (MosaicPiece S.x) := (finiteMosaicPieces S.x S.P S.h S.m)[i]?
def first (i : ℕ) : ℕ := ((S.piece i).map (·.first)).getD 0
def last (i : ℕ) : ℕ := ((S.piece i).map (·.last)).getD 0
/-- Begin (false) or end (true) of the slice i of a ring, a number of outer bases. -/
def slice (i : ℕ) (b : Bool) : ℕ := ((S.piece i).map fun p => if b then p.outerStop else p.outerStart).getD 0
/-- Number of outer bases of the ring which the slice i cuts. -/
def ring (i : ℕ) : ℕ := ((S.piece i).map fun p => match p.request with
  | .face _ _ => p.outerStop
  | _ => (P1302.place p).2).getD 0
/-- The caller named (i,n). -/
def addr (i n : ℕ) : S12.Address := ((S.req i).map fun r => r.address.take n).getD []
/-- The chart code with this list and no other data: the words of P866 read only the list. -/
def code : FiniteChartCode := ⟨⟨S.h,[]⟩,[],[],[],[]⟩
/-- Some request explores the caller a. -/
def Explored (a : S12.Address) : Prop := ∃ i r, S.req i = some r ∧ r.address = a ∧ P866.explores r = true
/-- The caller a is kept whole and has the target list of an earlier caller. -/
def Loose (a : S12.Address) : Prop := ¬ S.Explored a ∧ P866.freshAt S.x a = some false
end Stage

/-! ## Order of the cuts -/

/-- The cuts of all clocks and rings, and the births of the named callers, have the same order in both stages. -/
structure SameClock (S S' : Stage) : Prop where
  callers : ∀ i r n, S.req i = some r → n ≤ r.address.length → (mosaicCaller S.x (S.addr i n)).isSome = true ∧ (mosaicCaller S'.x (S'.addr i n)).isSome = true
  jumps : ∀ i r, S.req i = some r → r.isJump = true → ((S.piece i).bind (·.events.head?)).isSome = true ∧ ((S'.piece i).bind (·.events.head?)).isSome = true
  zero : ∀ i r, S.req i = some r → P866.moves r = true → ((S.first i = 0 ↔ S'.first i = 0) ∧ (S.last i = 0 ↔ S'.last i = 0))
  order : ∀ i i' r r', S.req i = some r → S.req i' = some r' → P866.moves r = true → P866.moves r' = true → r.address = r'.address →
    (S.first i ≤ S.first i' ↔ S'.first i ≤ S'.first i') ∧ (S.first i ≤ S.last i' ↔ S'.first i ≤ S'.last i') ∧
    (S.last i ≤ S.first i' ↔ S'.last i ≤ S'.first i') ∧ (S.last i ≤ S.last i' ↔ S'.last i ≤ S'.last i')
  ends : ∀ i r b, S.req i = some r → r.isChunk = true → ((S.slice i b = 0 ↔ S'.slice i b = 0) ∧ (S.slice i b = S.ring i ↔ S'.slice i b = S'.ring i))
  slices : ∀ i i' r r', S.req i = some r → S.req i' = some r' → r.isChunk = true → r'.isChunk = true → P866.moves r = P866.moves r' → r.address = r'.address → S.first i = S.first i' →
    ∀ b b', (S.slice i b ≤ S.slice i' b' ↔ S'.slice i b ≤ S'.slice i' b')
  /-- the child (i,n+1) leaves its mother at corresponding places of the clock -/
  births : ∀ i r n, S.req i = some r → n < r.address.length → S.addr i (n+1) ≠ [0] → ∃ s s', P1302.childStep S.x (S.addr i (n+1)) = some s ∧ P1302.childStep S'.x (S'.addr i (n+1)) = some s' ∧
    ∀ i' r', S.req i' = some r' → P866.moves r' = true → r'.address = S.addr i n →
      (s ≤ S.first i' ↔ s' ≤ S'.first i') ∧ (S.first i' ≤ s ↔ S'.first i' ≤ s') ∧ (S.last i' ≤ s ↔ S'.last i' ≤ s')

def Clock : Rel := fun X Y => ∀ᶠ j in atTop, SameClock (X j) (Y j)

/-- Order of the operations and slices, sides of the jumps, mothers and freshness of the callers. -/
def Walk : Rel := fun X Y => ∀ᶠ j in atTop, TwinWalk (X j).code (X j).x (X j).P (X j).m (Y j).code (Y j).x (Y j).P (Y j).m

/-- The charts of y are admissible. -/
def Adm : Rel := fun _ Y => ∀ᶠ j in atTop, finiteMosaicAdmissible (Y j).x (Y j).P (Y j).h (Y j).m

/-! ## Marked places -/

/-- A cut of a clock, named by a piece which begins or ends there. -/
inductive Tick where
  | start
  | first (i : ℕ)
  | last (i : ℕ)

def Stage.tick (S : Stage) : Tick → ℕ
  | .start => 0
  | .first i => S.first i
  | .last i => S.last i

/-- The cut belongs to the clock of the caller a. -/
def Stage.IsTick (S : Stage) (a : S12.Address) : Tick → Prop
  | .start => True
  | .first i | .last i => ∃ r, S.req i = some r ∧ r.address = a ∧ P866.moves r = true

/-- Where a place is read: on the rim of a caller at its birth, or on one of its sides at a cut of its clock. -/
inductive Loc where
  | rim
  | side (s : F14.Side) (t : Tick)

/-- Names of the marked places. -/
inductive Spot where
  | root
  | full
  | source
  | target
  | loose
  | low (s : F14.Side) (t u v : Tick)
  | slice (i : ℕ) (b : Bool)
  | blue (i : ℕ) (b : Bool)
  | red (i : ℕ) (b : Bool)
  | inside (i : ℕ) (b : Bool)
  | fall (s : F14.Side) (q : Spot)
  | stay (t : Tick) (q : Spot)
  | born (i : ℕ) (q : Spot)

/-- The request number i is a jump request of the caller a. -/
def Mine (S : Stage) (i : ℕ) (a : S12.Address) : Prop := ∃ r, S.req i = some r ∧ r.address = a ∧ r.isJump = true

/-- `Reads S q a l y`: at the stage S the place q has the number y at the caller a, read at l. On the rim the number is a position, counted from the root; on a side it is a height, counted from the target
(a height above the length of the side belongs to a place of the rim which lies on the other side). -/
inductive Reads (S : Stage) : Spot → S12.Address → Loc → ℤ → Prop
  | root (a) : (mosaicCaller S.x a).isSome = true → Reads S .root a .rim 0
  | full (a) : (mosaicCaller S.x a).isSome = true → Reads S .full a .rim (P965.rimLen S.x a)
  | source {a} : S.Explored a → Reads S .source a .rim (P965.sourceAt S.x a)
  | target {a} : S.Explored a → Reads S .target a .rim (P965.targetAt S.x a)
  /-- the target of a caller which is kept whole -/
  | loose {a} : S.Loose a → Reads S .loose a .rim (P965.targetAt S.x a)
  /-- number of the slots of the side s which are there from the cut t to the cut u, read at a cut v between them -/
  | low {a s t u v} : S.Explored a → S.IsTick a t → S.IsTick a u → S.IsTick a v → S.tick t ≤ S.tick v → S.tick v ≤ S.tick u →
      Reads S (.low s t u v) a (.side s v) (P965.low S.x a (S.tick t) (S.tick u) s)
  /-- an end of a slice of a designated ring, on the side of the step, just after the jump -/
  | slice {a i b z e s runs r} : S.req i = some r → r.isChunk = true → Mine S i a → P965.jumpAt S.x S.P S.h S.m a i z e → e.step = .face s runs →
      Reads S (.slice i b) a (.side s (.last i)) ((z.frame.sideList s).length + runs.length - S.slice i b)
  | blue {i b t u} : S.req i = some (.central t u) → Reads S (.blue i b) [] .rim (S.slice i b)
  | red {i b t u} : S.req i = some (.central t u) → Reads S (.red i b) [0] .rim (palmRed S.x - P965.innerBefore (centralPanel S.x) (S.slice i b))
  /-- an end of a slice of a designated ring, on the rim of the disk inside (a ring on the right is counted against the ring word: `P2114.right_place`) -/
  | inside {a a' i b z e s runs r} : S.req i = some r → r.isChunk = true → Mine S i a → P965.BornAt S.x S.P S.h S.m a a' i z e → e.step = .face s runs →
      Reads S (.inside i b) a' .rim (if s = .left then (runs.sum : ℤ) - P965.innerBefore (facePanel S.x.2.1 z e) (S.slice i b) else P965.innerBefore (facePanel S.x.2.1 z e) (S.slice i b))
  | fall_left {a q y} : S.Explored a → Reads S q a .rim y → Reads S (.fall .left q) a (.side .left .start) ((P965.targetAt S.x a - 1 - y) % P965.rimLen S.x a)
  | fall_right {a q y} : S.Explored a → Reads S q a .rim y → Reads S (.fall .right q) a (.side .right .start) ((y - P965.targetAt S.x a - 1) % P965.rimLen S.x a)
  /-- a place which survives, or was there before, keeps its height -/
  | stay {a s t u q y} : S.IsTick a u → Reads S q a (.side s t) y → y ≤ P965.low S.x a (min (S.tick t) (S.tick u)) (max (S.tick t) (S.tick u)) s → Reads S (.stay u q) a (.side s u) y
  | born_left {a a' i z e k q y} : Mine S i a → P965.BornAt S.x S.P S.h S.m a a' i z e → e.step = .bridge .left k → Reads S q a (.side .left (.first i)) y → z.frame.left.length - k ≤ y → y ≤ z.frame.left.length →
      Reads S (.born i q) a' .rim (z.frame.left.length - 1 - y)
  | born_right {a a' i z e k q y} : Mine S i a → P965.BornAt S.x S.P S.h S.m a a' i z e → e.step = .bridge .right k → Reads S q a (.side .right (.first i)) y → z.frame.right.length - k ≤ y → y ≤ z.frame.right.length →
      Reads S (.born i q) a' .rim (y - (z.frame.right.length - k))

/-- a' is a or was cut off below a by designated bridges only. Slots of a are never slots of a disk inside of a ring. -/
def Stage.Bridged (S : Stage) : S12.Address → S12.Address → Prop :=
  Relation.ReflTransGen fun a a' => ∃ i z e s k, Mine S i a ∧ P965.BornAt S.x S.P S.h S.m a a' i z e ∧ e.step = .bridge s k

/-- Lengths of arcs: if the difference (or the sum) of the lengths of two arcs, each between two marked places, is bounded in one of the two sequences, it is the same number in both. The target of a caller which is
kept whole is not controlled together with a second arc: there only one arc is asked (q₃ = q₄). -/
def Rigid : Rel := fun X Y => ∀ (B : ℕ) (i n i' n' : ℕ) (q₁ q₂ q₃ q₄ : Spot) (l l' : Loc) (σ : ℤ), (σ = 1 ∨ σ = -1) → (q₃ = q₄ ∨ Spot.loose ∉ [q₁,q₂,q₃,q₄]) →
  ∀ᶠ j in atTop, (X j).Bridged ((X j).addr i n) ((X j).addr i' n') → ∀ v₁ v₂ v₃ v₄ w₁ w₂ w₃ w₄ : ℤ,
    Reads (X j) q₁ ((X j).addr i n) l v₁ → Reads (X j) q₂ ((X j).addr i n) l v₂ → Reads (X j) q₃ ((X j).addr i' n') l' v₃ → Reads (X j) q₄ ((X j).addr i' n') l' v₄ →
    Reads (Y j) q₁ ((Y j).addr i n) l w₁ → Reads (Y j) q₂ ((Y j).addr i n) l w₂ → Reads (Y j) q₃ ((Y j).addr i' n') l' w₃ → Reads (Y j) q₄ ((Y j).addr i' n') l' w₄ →
    (|v₁ - v₂ + σ * (v₃ - v₄)| ≤ B ∨ |w₁ - w₂ + σ * (w₃ - w₄)| ≤ B) → v₁ - v₂ + σ * (v₃ - v₄) = w₁ - w₂ + σ * (w₃ - w₄)

/-- Two marked places which are read at one caller and at one cut have the same order in both sequences. -/
def Order : Rel := fun X Y => ∀ (i n : ℕ) (q q' : Spot) (l : Loc), ∀ᶠ j in atTop, ∀ v v' w w' : ℤ,
  Reads (X j) q ((X j).addr i n) l v → Reads (X j) q' ((X j).addr i n) l v' → Reads (Y j) q ((Y j).addr i n) l w → Reads (Y j) q' ((Y j).addr i n) l w' → (v ≤ v' ↔ w ≤ w')

/-! ## Interfaces -/

/-- The ends of the interfaces have the same places. -/
def Ports : Rel := fun X Y => ∀ᶠ j in atTop,
  portSignature (P965.portLabels (Y j).x (Y j).P (Y j).h (Y j).m) = portSignature (P965.portLabels (X j).x (X j).P (X j).h (X j).m)

/-- Orientation and signature of the transport from the interface k of the piece i to the interface k' of the piece i'. -/
def Stage.carry (S : Stage) (i k i' k' : ℕ) : Bool × List (ℕ × ℤ) := P965.transportRead S.x S.P S.h S.m (i,true,k) (i',false,k')

/-- The interfaces created by pieces of one kind have the same orientation and as many branches to every consumer. -/
def Carry (kind : MosaicRequest → Bool) : Rel := fun X Y => ∀ i k i' k' : ℕ, ∀ᶠ j in atTop, ∀ r, (X j).req i = some r → kind r = true →
  ((Y j).carry i k i' k').1 = ((X j).carry i k i' k').1 ∧ ((Y j).carry i k i' k').2.length = ((X j).carry i k i' k').2.length

def Rel.and (A B : Rel) : Rel := fun X Y => A X Y ∧ B X Y
infixr:67 " ⊗ " => Rel.and

theorem Near.and {A A' T U : Rel} (h1 : Near A T) (h2 : Near A' U) (h : ∀ X Y, A X Y → T X Y → A' X Y) : Near A (T ⊗ U) := by
  intro κ κ' Ω Ω' _ _ _ _ x y T₀ T' F F' L N t hx hy ex ey hv ht hr z a Z ha U₀ W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N1,m1,n1,a1⟩ := h1 κ κ' Ω Ω' x y T₀ T' F F' L N t hx hy ex ey hv ht hr z a Z ha U₀ W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  obtain ⟨N2,m2,n2,a2⟩ := h2 κ κ' Ω Ω' x y T₀ T' F F' L N t hx hy ex ey hv ht hr z a Z ha U₀ W hW K hK hKW e G hG hg ρ hρ hZ m Γ hΓ hl
  refine ⟨N1 ∪ N2,m1.union m2,measure_union_null n1 n2,?_⟩
  filter_upwards [a1,a2] with r b1 b2
  filter_upwards [b1,b2] with u c1 c2 hG hB h' l' w₀ hE
  obtain ⟨V1,v1,d1⟩ := c1 hG hB h' l' w₀ hE
  obtain ⟨V2,v2,d2⟩ := c2 hG hB h' l' w₀ hE
  refine ⟨V1 ∩ V2,Filter.inter_mem v1 v2,fun w hw hN ha => ?_⟩
  have e1 := d1 w hw.1 (fun h => hN (.inl h)) ha
  exact ⟨e1,d2 w hw.2 (fun h => hN (.inr h)) (h _ _ ha e1)⟩

/-- **New text of `P1995.Gap4`**: `P1995.Gap4` over the link of P2067, in which the two explorations are nice. -/
def Gap4New : Prop := P2067.OnLinks fun x y z a _ _ e G m Γ => ∃ N : Set (_ × MosaicMarks), MeasurableSet N ∧ (y.primary.law.prod mosaicMarkLaw) N = 0 ∧
  AtExact x y z a e G m Γ fun p ω' h' l' w₀ => ∃ V ∈ 𝓝 w₀, ∀ w ∈ V, mixed e ω' l' w₀ w ∉ N → ∃ c', Settled x y e.1 h' c' p (mixed e ω' l' w₀ w)

/-- The present text would give the new one. -/
theorem new_of_old (h : P1995.Gap4) : Gap4New := P2067.OnLinks.of_old h

end CriticalFK.P2069

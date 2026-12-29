import CriticalFK.P1553Glue
import CriticalFK.P1896Pair
import CriticalFK.P227PicInside
import CriticalFK.P227World

/-! P2006, plan for `P1553.Gap2` (arrivals) and `P1552.Gap4` (curves): the words of the plan. A visited caller is known from the walls alone (`Live`). Copies are compared in two
windows O ⊂ O₁: a caller inside O₁ is the same caller in both copies, with the same routes (`Inner`); a caller which is not inside O₁ has a partner with the same picture and the same order
of every route in O (`Crossing`). `Slots`, `Pairs` and `Frames` are the facts which the machine of P227 (one fixed sample) needs, for our law. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2006
open CriticalFK.I01
open K13 (Data IsExploration)
open P1552 P1553

/-- The caller n is a side of a loop or an active return: known from the walls of the signed field alone. -/
def Live (D : Data) (n : ℕ) : Prop := K13.Met D.1 n ∧ (K13.caller D.1 n).node.active = true

/-- The copies D (number 0) and E (number 1) as one sample of S11. -/
def two (D E : Data) : S11.ComparisonSample := K13.gather fun s => if s = 0 then D.1 else E.1

/-- The branch (n,j) ends at a point of O, or it visits a point of O before its end. -/
def Meets (O : Window) (D : Data) (n j : ℕ) : Prop := aim D n j ∈ onSphere O ∨ ∃ z ∈ onSphere O, FanBefore D n j z z

/-- Two routes visit the same points of O, in the same order. -/
def SameWay (O : Window) (D : Data) (n j : ℕ) (E : Data) (m k : ℕ) : Prop :=
  ∀ x ∈ onSphere O, ∀ y ∈ onSphere O, FanBefore D n j x y ↔ FanBefore E m k x y

/-- A caller which is not inside O₁ has a partner with the same picture in O, for every route which meets O; if the route ends in O, both end at one point,
and the callers have the same ordered list of targets in O. -/
def Crossing (O O₁ : Window) (D E : Data) : Prop :=
  ∀ n, Live D n → ¬S11.InternalCaller (K13.caller D.1 n) (points O₁) → ∀ j, Meets O D n j →
    ∃ m k, Live E m ∧ ¬S11.InternalCaller (K13.caller E.1 m) (points O₁) ∧
      S11.restrictCaller (K13.caller D.1 n) O [] = S11.restrictCaller (K13.caller E.1 m) O [] ∧ SameWay O D n j E m k ∧
      (aim D n j ∈ onSphere O → aim D n j = aim E m k ∧ ∀ i, P598.localTarget D.1 n O i = P598.localTarget E.1 m O i)

/-- A caller inside O₁ is a caller of the other copy, with the same targets and the same routes. -/
def Inner (O₁ : Window) (D E : Data) : Prop :=
  ∀ n, Live D n → S11.InternalCaller (K13.caller D.1 n) (points O₁) →
    ∃ m, Live E m ∧ P1896.Twin (K13.caller D.1 n) (K13.caller E.1 m) ∧ ∀ j, aim D n j = aim E m j ∧ ∀ x y, FanBefore D n j x y ↔ FanBefore E m j x y

/-! ### The facts for the machine of P227 -/

/-- P6.13 for the sampled paths of two copies, in every window. -/
def Matched (D E : Data) : Prop :=
  ∀ (X : Window) (n m j k : ℕ), K13.Met D.1 n → K13.Met E.1 m → P227.Sm K13.depth (two D E) X 0 n 1 m →
    P227.Mt K13.depth (two D E) X 0 n 1 m (aim D n j) (aim E m k)

/-- Only finitely many callers cross V and leave O. -/
def Few (V O : Window) (D : Data) : Prop := {n | K13.Met D.1 n ∧ S11.CrossingCaller (K13.caller D.1 n) (points V) (points O)}.Finite

/-- All callers of D inside V are callers of E. -/
def Twins (V : Window) (D E : Data) : Prop :=
  ∀ n, K13.Met D.1 n → S11.InternalCaller (K13.caller D.1 n) (points V) → ∃ m, K13.Met E.1 m ∧ P1896.Twin (K13.caller D.1 n) (K13.caller E.1 m)

/-- Finitely many classes; the copies of one class (in any order, also with repetitions) are together a base of P227 for the balls A in O. -/
def Based {K₂ : Set ℂ} {O : Window} {δ : ℝ} {m : ℕ} (A : P227.Balls K₂ O δ m) (ω : ℕ → Full) : Prop :=
  ∃ (M : ℕ) (c : ℕ → Fin M), ∀ e : ℕ → ℕ, (∀ s t, c (e s) = c (e t)) →
    ∃ B : Fin m → Window, P227.Base K13.depth (K13.gather fun s => (ω (e s)).2.1).1 O A B

/-! ### Forms of a gap -/

/-- P holds for almost every input with its exploration. -/
def Almost (P : Data → Prop) : Prop :=
  P598.ForSurfaces fun _ _ x _ _ => ∀ q, IsExploration q (inputLaw x) → ∀ᵐ w ∂K13.jointInput x q, P w.2

/-- For every pool which knows U, the copies have the property R U. -/
def OnPools (R : Window → (ℕ → Full) → Prop) : Prop :=
  P598.ForSurfaces fun _ _ x _ _ => ∀ q, IsExploration q (inputLaw x) → ∀ U : Window, LeavesRoom U →
    ∀ κ, K13.IsJointPools x q seedsLaw κ → K13.Knows x q U κ → OnCopies x q U κ (R U)

/-- For all windows V inside a CONNECTED window O inside U: almost surely the copies have the property R V O. -/
def InRoom (R : Window → Window → (ℕ → Full) → Prop) : Prop :=
  ∀ V O : Window, P598.Inside V O → IsPreconnected (O : Set ℂ) → OnPools fun U ω => P598.Inside O U → R V O ω

def Slots : Prop := Almost fun D => ∀ n, K13.Met D.1 n → P227.Slot K13.depth (K13.alone D.1) 0 n
def Pairs : Prop := OnPools fun _ ω => ∀ s t, Matched (ω s).2 (ω t).2
def Frames : Prop := InRoom fun V O ω => (∀ s, Few V O (ω s).2) ∧ Classes (fun w w' => Twins V w.2 w'.2) ω
def Bases : Prop := ∀ (O : Window) (K₂ : Set ℂ) (δ : ℝ) (m : ℕ) (A : P227.Balls K₂ O δ m), IsCompact K₂ → K₂ ⊆ points O → IsPreconnected (O : Set ℂ) →
  OnPools fun U ω => P598.Inside O U → Based A ω

/-! ### Room -/

/-- A connected window inside U is inside a connected window inside U. -/
theorem exists_room {O U : Window} (hO : IsPreconnected (O : Set ℂ)) (h : P598.Inside O U) :
    ∃ O₁ : Window, IsPreconnected (O₁ : Set ℂ) ∧ P598.Inside O O₁ ∧ P598.Inside O₁ U := by
  have eO : points O = (O : Set ℂ) := rfl
  have eU : points U = (U : Set ℂ) := rfl
  obtain ⟨h1,h2⟩ := h
  rcases (O : Set ℂ).eq_empty_or_nonempty with h0 | ⟨p,hp⟩
  · have e : closure (points O) = ∅ := by rw [eO,h0,closure_empty]
    refine ⟨⊥,by simpa using isPreconnected_empty,⟨h1,by rw [e]; exact empty_subset _⟩,?_,?_⟩ <;> simp [points]
  let C : Window := ⟨connectedComponentIn (U : Set ℂ) p,U.isOpen.connectedComponentIn⟩
  have hc : closure (points O) ⊆ (C : Set ℂ) :=
    (eO ▸ hO.closure).subset_connectedComponentIn (subset_closure (eO ▸ hp)) (h2.trans eU.subset)
  obtain ⟨O₁,a1,a2,a3⟩ := H24.hold (C := C) isPreconnected_connectedComponentIn h1 hc
  refine ⟨O₁,a1,⟨h1,a2⟩,a3.1,a3.2.trans ?_⟩
  exact connectedComponentIn_subset _ _

end CriticalFK.P2006
#print axioms CriticalFK.P2006.exists_room

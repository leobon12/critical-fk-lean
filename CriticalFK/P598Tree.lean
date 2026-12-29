import CriticalFK.P598Reading

/-! When do two embedded inputs look alike in a window W? The definitions read the tree and the places only:
rings (positive callers), passages of callers, and callers which end in W. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P598
open I01

/-! Readings of one node. -/

/-- Address b below the caller a; the addresses which begin with 0 belong to the red root. -/
def below' (a b : S12.Address) : S12.Address :=
  if a = [] then match b with
    | [] => []
    | i :: tail => (i + 1) :: tail
  else a ++ b

/-- The tree below a, with the birth numbers of its own addresses. -/
def treeBelow (a : S12.Address) (T : S12.PrimaryInput) : S12.PrimaryInput := fun b =>
  (T (below' a b)).map id fun p => (Encodable.encode b,p.2)

def nodeAt (v : SurfaceInput) (a : S12.Address) : Option S12.PrimaryNode :=
  match v.1 a with | .inl _ => none | .inr p => some p

/-- Length of the left (k=0) or right (k=1) side between tip and target at time t. -/
def sideOf (p : S12.PrimaryNode) (k : Fin 2) (t : ℝ≥0) : ℝ := p.2.2.2.2.2.2.1 t k
def perimOf (p : S12.PrimaryNode) : ℝ := sideOf p 0 0 + sideOf p 1 0
def lifeOf (p : S12.PrimaryNode) : ℝ≥0∞ := p.2.2.2.2.1
def signOf (p : S12.PrimaryNode) : Bool × Bool := (p.2.1,p.2.2.1)
def sourceOf (p : S12.PrimaryNode) : ℝ := p.2.2.2.1

/-- The entry mode of a caller, as `callerMode` gives it. -/
def modeOf (p : S12.PrimaryNode) : EntryMode :=
  if sourceOf p ≠ 0 then (true,signOf p,freshMode.2.2)
  else (false,signOf p,p.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2)

/-- Child number i of the caller a (the red root is not a child). -/
def kid (a : S12.Address) (i : ℕ) : S12.Address := below' a [i]

/-- The given limit cell; it may be larger than the limit of the finite cells. -/
def placed (v : SurfaceInput) (a : S12.Address) : Set ST1.Sphere :=
  {z | ∀ i, z ∈ ballUnion i → v.2.2 a i = true}

/-- The limit of the finite cells, from the late existing descendants, in the chart g. -/
def core (g : ReadChart) (v : SurfaceInput) (a : S12.Address) : Set ST1.Sphere :=
  gaugeMap g v.2.1.1.1 '' ⋂ n : ℕ, closure (⋃ e ∈ {e : S12.Address | n ≤ Encodable.encode e ∧
    (nodeAt v (below' a e)).isSome = true}, placed v (below' a e))

/-- Child i leaves the caller a at time τ on side k: the side jumps by the perimeter of the child, upwards for a
positive child (its ring is added), downwards for a negative one. -/
def BornAt (v : SurfaceInput) (a : S12.Address) (i : ℕ) (k : Fin 2) (τ : ℝ≥0) : Prop :=
  ∃ p c, nodeAt v a = some p ∧ nodeAt v (kid a i) = some c ∧ 0 < perimOf c ∧ 0 < τ ∧
    (τ : ℝ≥0∞) < lifeOf p ∧ Tendsto (sideOf p k) (𝓝[<] τ)
      (𝓝 (sideOf p k τ + if c.2.1 = true then -perimOf c else perimOf c))

/-- The points which the route of a visits between the times s and t: small children accumulate there. -/
def trunk (g : ReadChart) (v : SurfaceInput) (a : S12.Address) (s t : ℝ≥0) : Set ST1.Sphere :=
  ⋂ ε ∈ Ioi (0 : ℝ), closure (⋃ i ∈ {i | ∃ k τ c, BornAt v a i k τ ∧ s < τ ∧ τ < t ∧
    nodeAt v (kid a i) = some c ∧ perimOf c < ε}, core g v (kid a i))

/-- What is left of the cell of a at time s. -/
def rest (g : ReadChart) (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) : Set ST1.Sphere :=
  closure (⋃ i ∈ {i | ∃ k τ, BornAt v a i k τ ∧ s < τ}, core g v (kid a i))

/-! Comparison of two inputs. -/

/-- Same entry mode, same tree and same places below c and c'. -/
def SameChild (g : ReadChart) (v : SurfaceInput) (c : S12.Address) (v' : SurfaceInput)
    (c' : S12.Address) : Prop :=
  ∃ p p', nodeAt v c = some p ∧ nodeAt v' c' = some p' ∧
    normalMode (modeOf p) = normalMode (modeOf p') ∧
    normalTree (modeOf p) (treeBelow c v.1) = normalTree (modeOf p') (treeBelow c' v'.1) ∧
    ∀ e, core g v (below' c e) = core g v' (below' c' e)

/-- Children which stay in W agree completely, the others in W and in their signs. -/
def KidMatch (g : ReadChart) (W : Set ℂ) (v : SurfaceInput) (c : S12.Address) (v' : SurfaceInput)
    (c' : S12.Address) : Prop :=
  (core g v c ⊆ pt '' W ↔ core g v' c' ⊆ pt '' W) ∧ (core g v c ⊆ pt '' W → SameChild g v c v' c') ∧
  core g v c ∩ pt '' W = core g v' c' ∩ pt '' W ∧ (nodeAt v c).map signOf = (nodeAt v' c').map signOf

/-- The passage of a between s and t is the passage of a' which begins at s': same route, same children in W at
the same relative times, same increments of both sides between two children which leave W. -/
def SamePassage (g : ReadChart) (W : Set ℂ) (v : SurfaceInput) (a : S12.Address) (s t : ℝ≥0)
    (v' : SurfaceInput) (a' : S12.Address) (s' : ℝ≥0) : Prop :=
  ∃ p p', nodeAt v a = some p ∧ nodeAt v' a' = some p' ∧ signOf p = signOf p' ∧ (s = 0 ↔ s' = 0) ∧
    (s = 0 → (sourceOf p = 0 ↔ sourceOf p' = 0)) ∧ ((s' + (t - s) : ℝ≥0) : ℝ≥0∞) < lifeOf p' ∧
    trunk g v a s t = trunk g v' a' s' (s' + (t - s)) ∧
    (∀ (u : ℝ≥0) k, 0 < u → u ≤ t - s →
      (∀ i, BornAt v a i k (s + u) → ∃ i', BornAt v' a' i' k (s' + u) ∧ KidMatch g W v (kid a i) v' (kid a' i')) ∧
      ∀ i', BornAt v' a' i' k (s' + u) → ∃ i, BornAt v a i k (s + u) ∧ KidMatch g W v (kid a i) v' (kid a' i')) ∧
    ∀ (k : Fin 2) (u w : ℝ≥0), u ≤ w → w ≤ t - s →
      (∀ i (r : ℝ≥0), u < r → r ≤ w → BornAt v a i k (s + r) → core g v (kid a i) ⊆ pt '' W) →
      sideOf p k (s + w) - sideOf p k (s + u) = sideOf p' k (s' + w) - sideOf p' k (s' + u)

/-- Every passage of v in W is a passage of v'. -/
def Passages (g : ReadChart) (W : Set ℂ) : Set (SurfaceInput × SurfaceInput) :=
  {r | ∀ (a : S12.Address) (s t : ℝ≥0) p, nodeAt r.1 a = some p → s < t → (t : ℝ≥0∞) < lifeOf p → trunk g r.1 a s t ⊆ pt '' W →
    ∃ a' s', SamePassage g W r.1 a s t r.2 a' s'}

/-- Place of target label j on the rim: signed length from the first target of p, negative on the left side.
The list of labels begins at the source coordinate, and the left side follows the source (`frameAt`). -/
def offset (p : S12.PrimaryNode) (j : ℕ) : Option ℝ :=
  match p.2.2.2.2.2.2.2.1 j with
  | .inl _ => none
  | .inr y => if y < 1 then some (Int.fract (y - sourceOf p) * perimOf p - sideOf p 0 0) else none

/-- The same if the label is still on the rim at time s. -/
def remains (p : S12.PrimaryNode) (s : ℝ≥0) (j : ℕ) : Option ℝ :=
  (offset p j).filter fun z => decide (∀ u ≤ s, -sideOf p 0 u < z ∧ z < sideOf p 1 u)

/-- Label number k among those which are on the rim at time s. -/
def kept (p : S12.PrimaryNode) (s : ℝ≥0) (k : ℕ) : Option ℝ :=
  if h : ∃ j, (remains p s j).isSome = true ∧
      ((List.range j).filter fun l => (remains p s l).isSome).length = k then remains p s h.choose else none

/-- The caller a from time s on is the caller a' from time s' on. -/
def SameEnd (g : ReadChart) (v : SurfaceInput) (a : S12.Address) (s : ℝ≥0) (v' : SurfaceInput)
    (a' : S12.Address) (s' : ℝ≥0) : Prop :=
  ∃ p p', nodeAt v a = some p ∧ nodeAt v' a' = some p' ∧ signOf p = signOf p' ∧ (s = 0 ↔ s' = 0) ∧
    (s = 0 → sourceOf p = sourceOf p') ∧
    (∀ u : ℝ≥0, ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p ↔ ((s' + u : ℝ≥0) : ℝ≥0∞) < lifeOf p') ∧
    (∀ (k : Fin 2) (u : ℝ≥0), ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p → sideOf p k (s + u) = sideOf p' k (s' + u)) ∧
    (∀ k, kept p s k = kept p' s' k) ∧ rest g v a s = rest g v' a' s' ∧
    ∀ (u : ℝ≥0) k, 0 < u →
      (∀ i, BornAt v a i k (s + u) → ∃ i', BornAt v' a' i' k (s' + u) ∧ SameChild g v (kid a i) v' (kid a' i')) ∧
      ∀ i', BornAt v' a' i' k (s' + u) → ∃ i, BornAt v a i k (s + u) ∧ SameChild g v (kid a i) v' (kid a' i')

/-- Every caller of v whose remaining cell lies in W is one of v'. -/
def Ends (g : ReadChart) (W : Set ℂ) : Set (SurfaceInput × SurfaceInput) :=
  {r | ∀ (a : S12.Address) (s : ℝ≥0) p, nodeAt r.1 a = some p → (s : ℝ≥0∞) < lifeOf p → 0 < perimOf p → rest g r.1 a s ⊆ pt '' W →
    ∃ a' s', SameEnd g r.1 a s r.2 a' s'}

/-- Every positive caller of v which meets W has the same trace in W and the same signs as one of v'; the two
sides of the central ring correspond to each other. -/
def Rings (g : ReadChart) (W : Set ℂ) : Set (SurfaceInput × SurfaceInput) :=
  {r | ∀ a p, nodeAt r.1 a = some p → p.2.1 = true → (core g r.1 a ∩ pt '' W).Nonempty →
    ∃ a' p', nodeAt r.2 a' = some p' ∧ signOf p = signOf p' ∧ core g r.1 a ∩ pt '' W = core g r.2 a' ∩ pt '' W ∧
      (a = [] ↔ a' = []) ∧ (a = [0] ↔ a' = [0])}

/-! Classes. The relations above are reflexive and transitive; for such an R the following is "R in both directions".
It is an equivalence for every R, which is all that the assembly uses. -/

def SameClass {V : Type} (R : Set (V × V)) : Set (V × V) := {r | ∀ u, (u,r.1) ∈ R ↔ (u,r.2) ∈ R}

/-- The relation on inputs with the added field. -/
def onField (R : Set (SurfaceInput × SurfaceInput)) : Set (FieldInput × FieldInput) := {r | (r.1.1,r.2.1) ∈ R}

/-- Two inputs with the same fields on U and the same rings, passages and ends in W. -/
def Alike (g : ReadChart) (U : Window) (W : Set ℂ) (v v' : FieldInput) : Prop :=
  P599.localData g U v = P599.localData g U v' ∧ (v,v') ∈ onField (SameClass (Rings g W)) ∧
  (v,v') ∈ onField (SameClass (Passages g W)) ∧ (v,v') ∈ onField (SameClass (Ends g W))

theorem sameClass_symm {V : Type} {R : Set (V × V)} {v w : V} (h : (v,w) ∈ SameClass R) :
    (w,v) ∈ SameClass R := fun u => (h u).symm

theorem sameClass_trans {V : Type} {R : Set (V × V)} {v w z : V} (h : (v,w) ∈ SameClass R)
    (h' : (w,z) ∈ SameClass R) : (v,z) ∈ SameClass R := fun u => (h u).trans (h' u)

/-- Test of the definitions: every input is alike itself for the raw relations too. -/
theorem sameChild_refl (g : ReadChart) (v : SurfaceInput) (c : S12.Address) {p} (h : nodeAt v c = some p) :
    SameChild g v c v c := ⟨p,p,h,h,rfl,rfl,fun _ => rfl⟩

theorem rings_refl (g : ReadChart) (W : Set ℂ) (v : SurfaceInput) : (v,v) ∈ Rings g W :=
  fun a p h _ _ => ⟨a,p,h,rfl,rfl,Iff.rfl,Iff.rfl⟩

theorem kid_node {v : SurfaceInput} {a : S12.Address} {i : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : BornAt v a i k τ) :
    ∃ c, nodeAt v (kid a i) = some c := by obtain ⟨p,c,h1,h2,h3⟩ := h; exact ⟨c,h2⟩

theorem kidMatch_refl (g : ReadChart) (W : Set ℂ) (v : SurfaceInput) (c : S12.Address) {p}
    (h : nodeAt v c = some p) : KidMatch g W v c v c := ⟨Iff.rfl,fun _ => sameChild_refl g v c h,rfl,rfl⟩

theorem passages_refl (g : ReadChart) (W : Set ℂ) (v : SurfaceInput) : (v,v) ∈ Passages g W := by
  intro a s t p h hst ht _
  have e : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  refine ⟨a,s,p,p,h,h,rfl,Iff.rfl,fun _ => Iff.rfl,by rwa [e],by rw [e],fun u k _ _ => ⟨fun i hi => ?_,fun i hi => ?_⟩,
    fun _ _ _ _ _ _ => rfl⟩ <;>
  · obtain ⟨c,hc⟩ := kid_node hi
    exact ⟨i,hi,kidMatch_refl g W v _ hc⟩

theorem ends_refl (g : ReadChart) (W : Set ℂ) (v : SurfaceInput) : (v,v) ∈ Ends g W := by
  intro a s p h _ _ _
  refine ⟨a,s,p,p,h,h,rfl,Iff.rfl,fun _ => rfl,fun _ => Iff.rfl,fun _ _ _ => rfl,fun _ => rfl,rfl,
    fun u k _ => ⟨fun i hi => ?_,fun i hi => ?_⟩⟩ <;>
  · obtain ⟨c,hc⟩ := kid_node hi
    exact ⟨i,hi,sameChild_refl g v _ hc⟩

end CriticalFK.P598

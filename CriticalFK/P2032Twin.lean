import CriticalFK.P2032Defs
import CriticalFK.P1997Match
import CriticalFK.P2080

/-! P2032: two inputs v, v' which agree below the cells in the disk of radius 3 (`InnerAlike`). Pieces with the same set have the same children, at the same addresses; for a caller among the first m addresses
the remaining routes are the same (`SameEnd`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2032
open S15 I01 P701 P598 P1996 P1997 P1899
open P1602 (shellShift shellSphere)

/-! ### One surface: sets of children -/
section One
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω}

/-- `P2080.shown_inj` for any sets of children. -/
theorem kids_inj (O : P2111.Ok y ω) {a a' : S12.Address} {T T' : Set ℕ} (hT : T.Nontrivial) (hT' : T'.Nontrivial)
    (h : closure (⋃ i ∈ T, core .marks (surfaceInput y ω) (kid a i)) = closure (⋃ i ∈ T', core .marks (surfaceInput y ω) (kid a' i))) : a = a' ∧ T = T' := by
  have e : ∀ (a : S12.Address) (T : Set ℕ), closure (⋃ i ∈ T, core .marks (surfaceInput y ω) (kid a i)) =
      gaugeMap .marks (surfaceInput y ω).2.1.1.1 '' P2080.cells y ω (P661.sideOf a).1 (P661.sideOf a).2 T := fun a T => by
    unfold P2080.cells
    rw [Homeomorph.image_closure, image_iUnion₂]
    simp only [P1587.core_eq, P2066.kid_child, ← P1479.child_address, P661.sideAddress_sideOf]
  rw [e, e] at h
  obtain ⟨h1, h2, h3⟩ := P2080.cells_inj O hT hT' ((gaugeMap .marks (surfaceInput y ω).2.1.1.1).injective.image_injective h)
  exact ⟨by rw [← P661.sideAddress_sideOf a, h1, h2, P661.sideAddress_sideOf], h3⟩

theorem span_many (O : P2111.Ok y ω) {l : Spot} (hl : IsSpan (surfaceInput y ω) l) : (P2080.born y ω l.1 fun τ => l.2.1 < τ ∧ τ < l.2.2).Nontrivial := by
  obtain ⟨p, h1, h2, h3⟩ := hl
  obtain rfl := P2080.node_nd O h1
  exact P2080.born_nontrivial O l.1 h2 h3 fun _ h h' => ⟨h, h'⟩

theorem rest_room {v : SurfaceInput} {l : Spot} (hl : IsRest v l) : ∃ p, ∃ u : ℝ≥0, nodeAt v l.1 = some p ∧ l.2.1 < u ∧ (u : ℝ≥0∞) < lifeOf p := by
  obtain ⟨p, h1, h2⟩ := hl
  obtain ⟨u, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  exact ⟨p, u, h1, ENNReal.coe_lt_coe.1 h3, h4⟩

theorem rest_many (O : P2111.Ok y ω) {l : Spot} (hl : IsRest (surfaceInput y ω) l) : (P2080.born y ω l.1 fun τ => l.2.1 < τ).Nontrivial := by
  obtain ⟨p, u, h1, h2, h3⟩ := rest_room hl
  obtain rfl := P2080.node_nd O h1
  exact P2080.born_nontrivial O l.1 h2 h3 fun _ h _ => h
end One

/-! ### Two inputs at one address -/

/-- Everything below d is the same, seen through the similarity in the unit t. -/
def Same (t : ℝ) (z a : ℂ) (v v' : SurfaceInput) (d : S12.Address) : Prop :=
  ∀ b, core .marks v' (below' d b) = affineSphere z a ⁻¹' core .marks v (below' d b) ∧ nodeAt v' (below' d b) = (nodeAt v (below' d b)).map (convertNode t)

theorem Same.cell {t : ℝ} {z a : ℂ} {v v' : SurfaceInput} {d : S12.Address} (h : Same t z a v v' d) : core .marks v' d = affineSphere z a ⁻¹' core .marks v d := by
  have := (h []).1; rwa [below_nil] at this
theorem Same.node {t : ℝ} {z a : ℂ} {v v' : SurfaceInput} {d : S12.Address} (h : Same t z a v v' d) : nodeAt v' d = nodeAt (seenBy t z a v) d := by
  have := (h []).2; rwa [below_nil, ← node_seen (z := z) (a := a)] at this

theorem Same.child {t : ℝ} {z a : ℂ} (ha : a ≠ 0) {v v' : SurfaceInput} (hd : Function.Injective v.2.1.1.1.2) {d : S12.Address} (h : Same t z a v v' d) {p} (hp : nodeAt v' d = some p) :
    SameChild .marks (seenBy t z a v) d v' d := by
  have e : treeBelow d (seenBy t z a v).1 = treeBelow d v'.1 := funext fun b => by
    have h1 : nodeAt v' (below' d b) = nodeAt (seenBy t z a v) (below' d b) := by rw [(h b).2, node_seen]
    cases h2 : nodeAt v' (below' d b) with
    | none => rw [tree_none h2, tree_none (h1.symm.trans h2)]
    | some w => rw [tree_some h2, tree_some (h1.symm.trans h2)]
  exact ⟨p, p, h.node.symm.trans hp, hp, rfl, by rw [e], fun b => by rw [core_seen ha hd, (h b).1]⟩

/-- Births read nodes only up to the area. -/
theorem born_same {v v' : SurfaceInput} {a : S12.Address} {q p : S12.PrimaryNode} (hq : nodeAt v a = some q) (hp : nodeAt v' a = some p) (h : noArea p = noArea q) {i : ℕ}
    (hi : nodeAt v' (kid a i) = nodeAt v (kid a i)) {k : Fin 2} {τ : ℝ≥0} : BornAt v a i k τ ↔ BornAt v' a i k τ := by
  have e1 : sideOf p = sideOf q := show sideOf (noArea p) = sideOf (noArea q) by rw [h]
  have e2 : lifeOf p = lifeOf q := show lifeOf (noArea p) = lifeOf (noArea q) by rw [h]
  constructor
  · rintro ⟨p0, c, h1, h2, h3, h4, h5, h6⟩
    rw [hq] at h1; cases h1
    exact ⟨p, c, hp, hi.trans h2, h3, h4, e2 ▸ h5, by rw [e1]; exact h6⟩
  · rintro ⟨p0, c, h1, h2, h3, h4, h5, h6⟩
    rw [hp] at h1; cases h1
    exact ⟨q, c, hq, hi.symm.trans h2, h3, h4, e2 ▸ h5, by rw [← e1]; exact h6⟩

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {ω : Ω} {ω' : Ω'} (O : P2111.Ok x ω) (O' : P2111.Ok y ω')
  {t : ℝ} (ht : 0 < t) {z a : ℂ} (ha : a ≠ 0) (hd : Function.Injective (surfaceInput x ω).2.1.1.1.2)
include O' ha

/-- **Pieces with the same set have the same children.** -/
theorem kids_same {b b' : S12.Address} {T T' : Set ℕ} (hT : T.Nontrivial) (hT' : T'.Nontrivial) (hS : ∀ i ∈ T, Same t z a (surfaceInput x ω) (surfaceInput y ω') (kid b i))
    (h : closure (⋃ i ∈ T', core .marks (surfaceInput y ω') (kid b' i)) = affineSphere z a ⁻¹' closure (⋃ i ∈ T, core .marks (surfaceInput x ω) (kid b i))) : b = b' ∧ T = T' := by
  refine kids_inj O' hT hT' ?_
  rw [h, ← P1991.move_coe ha, Homeomorph.preimage_closure, preimage_iUnion₂]
  exact congrArg closure (iUnion₂_congr fun i hi => by rw [P1991.move_coe ha]; exact (hS i hi).cell)

include O hd in
/-- The children of a sweep. -/
theorem sweep_pair {l l' : Spot} (hl : IsSpan (surfaceInput x ω) l) (hl' : IsSpan (surfaceInput y ω') l')
    (hS : ∀ d ∈ kidsIn (surfaceInput x ω) l, Same t z a (surfaceInput x ω) (surfaceInput y ω') d)
    (h : P1996.span (surfaceInput y ω') l'.1 l'.2.1 l'.2.2 = affineSphere z a ⁻¹' P1996.span (surfaceInput x ω) l.1 l.2.1 l.2.2) :
    Paired (seenBy t z a (surfaceInput x ω)) (kidsIn (surfaceInput x ω) l) (surfaceInput y ω') (kidsIn (surfaceInput y ω') l') fun _ _ => True := by
  obtain ⟨e1, e2⟩ := kids_same O' ha (span_many O hl) (span_many O' hl') (fun i ⟨k, τ, h1, h2, h3⟩ => hS _ ⟨i, k, τ, rfl, h1, h2, h3⟩) h
  have e : kidsIn (surfaceInput y ω') l' = kidsIn (surfaceInput x ω) l := by
    ext d
    constructor
    · rintro ⟨i, k, τ, rfl, h1, h2, h3⟩
      obtain ⟨k', τ', g1, g2, g3⟩ := e2.symm.subset ⟨k, τ, h1, h2, h3⟩
      exact ⟨i, k', τ', by rw [e1], g1, g2, g3⟩
    · rintro ⟨i, k, τ, rfl, h1, h2, h3⟩
      obtain ⟨k', τ', g1, g2, g3⟩ := e2.subset ⟨k, τ, h1, h2, h3⟩
      exact ⟨i, k', τ', by rw [e1], g1, g2, g3⟩
  have key : ∀ d ∈ kidsIn (surfaceInput x ω) l, SameChild .marks (seenBy t z a (surfaceInput x ω)) d (surfaceInput y ω') d := fun d h => by
    obtain ⟨p, hp⟩ := kids_in d (e.symm ▸ h)
    exact (hS d h).child ha hd hp
  rw [e]
  exact ⟨fun d h => ⟨d, h, key d h, trivial⟩, fun d h => ⟨d, h, key d h, trivial⟩⟩

include O ht hd in
/-- **A remaining cell of a caller whose node is known up to its area.** -/
theorem end_pair {l l' : Spot} (hl : IsRest (surfaceInput x ω) l) (hl' : IsRest (surfaceInput y ω') l')
    (hS : ∀ d ∈ kidsAfter (surfaceInput x ω) l, Same t z a (surfaceInput x ω) (surfaceInput y ω') d)
    (hN : (nodeAt (surfaceInput y ω') l.1).map noArea = (nodeAt (surfaceInput x ω) l.1).map fun p => noArea (convertNode t p))
    (h : rest .marks (surfaceInput y ω') l'.1 l'.2.1 = affineSphere z a ⁻¹' rest .marks (surfaceInput x ω) l.1 l.2.1) :
    SameEnd .marks (seenBy t z a (surfaceInput x ω)) (down t l).1 (down t l).2.1 (surfaceInput y ω') l'.1 l'.2.1 := by
  obtain ⟨b, s, s₂⟩ := l
  obtain ⟨b', s', s₂'⟩ := l'
  obtain ⟨p, u, n1, r1, r2⟩ := rest_room hl
  obtain ⟨p', u', n2, r3, r4⟩ := rest_room hl'
  have hS' : ∀ i ∈ P2080.born x ω b fun τ => s < τ, Same t z a (surfaceInput x ω) (surfaceInput y ω') (kid b i) := fun i ⟨k, τ, h1, h2⟩ => hS _ ⟨i, k, τ, rfl, h1, h2⟩
  obtain ⟨e1, e2⟩ := kids_same O' ha (rest_many O hl) (rest_many O' hl') hS' h
  dsimp only at n1 r1 r2 n2 r3 r4 e1 e2 hN h
  subst e1
  have hT : (0 : ℝ≥0) < t.toNNReal := Real.toNNReal_pos.2 ht
  have m1 : nodeAt (seenBy t z a (surfaceInput x ω)) b = some (convertNode t p) := node_there n1
  have hA : noArea p' = noArea (convertNode t p) := by rw [n1, n2] at hN; exact Option.some.inj hN
  have hb {i : ℕ} (hi : i ∈ P2080.born x ω b fun τ => s < τ) {k τ} : BornAt (seenBy t z a (surfaceInput x ω)) b i k τ ↔ BornAt (surfaceInput y ω') b i k τ := born_same m1 n2 hA (hS' i hi).node
  -- the two stops
  have hs : t.toNNReal⁻¹ * s = s' := by
    obtain rfl := P2080.node_nd O n1
    obtain rfl := P2080.node_nd O' n2
    have g1 : t.toNNReal * s' ≤ s := P2080.start_le O (Q := fun τ => s < τ) (Q' := fun τ => t.toNNReal * s' < τ) (fun i hi => by
      obtain ⟨k, τ, h1, h2⟩ := e2.subset hi
      exact ⟨k, _, (born_seen ht _ _ _ _).1 ((hb hi).2 h1), mul_lt_mul_of_pos_left h2 hT⟩) r1 r2 (fun _ h _ => h) fun _ h => h
    have g2 : t.toNNReal⁻¹ * s ≤ s' := P2080.start_le O' (Q := fun τ => s' < τ) (Q' := fun τ => t.toNNReal⁻¹ * s < τ) (fun i hi => by
      have hi := e2.symm.subset hi
      obtain ⟨k, τ, h1, h2⟩ := id hi
      exact ⟨k, t.toNNReal⁻¹ * τ, (hb hi).1 ((born_back ht).1 h1), mul_lt_mul_of_pos_left h2 (inv_pos.2 hT)⟩) r3 r4 (fun _ h _ => h) fun _ h => h
    refine le_antisymm g2 ?_
    rw [← inv_mul_cancel_left₀ hT.ne' s']
    exact mul_le_mul_right g1 _
  have hk (i k τ) (h1 : BornAt (surfaceInput y ω') b i k τ) (h2 : s' < τ) : i ∈ P2080.born x ω b fun τ => s < τ := e2.symm.subset ⟨k, τ, h1, h2⟩
  have hk' (i k τ) (h1 : BornAt (seenBy t z a (surfaceInput x ω)) b i k τ) (h2 : s' < τ) : i ∈ P2080.born x ω b fun τ => s < τ := by
    refine ⟨k, _, (born_seen ht _ _ _ _).1 h1, ?_⟩
    rw [← time_back ht s, hs]; exact mul_lt_mul_of_pos_left h2 hT
  unfold down
  dsimp only
  rw [hs]
  have s1 : sideOf (convertNode t p) = sideOf p' := (show sideOf (noArea p') = sideOf (noArea (convertNode t p)) by rw [hA]).symm
  have s2 : lifeOf (convertNode t p) = lifeOf p' := (show lifeOf (noArea p') = lifeOf (noArea (convertNode t p)) by rw [hA]).symm
  refine ⟨_, p', m1, n2, (show signOf (noArea p') = signOf (noArea (convertNode t p)) by rw [hA]).symm, Iff.rfl, fun _ => (show sourceOf (noArea p') = sourceOf (noArea (convertNode t p)) by rw [hA]).symm, fun u => by rw [s2], fun k u _ => by rw [s1], fun k => (show kept (noArea p') s' k = kept (noArea (convertNode t p)) s' k by rw [hA]).symm, ?_, fun r k hr => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
  · rw [rest_seen ht ha hd, ← hs, time_back ht, ← h, hs]
  · have h1 := hk' i k _ hi (lt_add_of_pos_right _ hr)
    have h2 := (hb h1).1 hi
    obtain ⟨c, hc⟩ := kid_node h2
    exact ⟨i, h2, (hS' i h1).child ha hd hc⟩
  · have h1 := hk i k _ hi (lt_add_of_pos_right _ hr)
    obtain ⟨c, hc⟩ := kid_node hi
    exact ⟨i, (hb h1).2 hi, (hS' i h1).child ha hd hc⟩
end Two

end CriticalFK.P2032

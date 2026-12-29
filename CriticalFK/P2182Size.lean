import CriticalFK.P1997Final

/-! P2182: names and sizes (life time, area, route) together are the whole node (`eq_of`). The entries of a block have equal sizes: for children of passages this is a part of `SameChild` (`swept_equal`); for a caller
from the time s on, life time and route are read from `SameEnd`, and the area is the sum of the areas of the children (`RootOf`, `stopped_equal`). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2182
open I01 P598 P1996 P1997
open P594 (nodeArea)

/-- What `P1997.named` leaves out: life time, area, route. -/
def sized (n : Unit ⊕ S12.PrimaryNode) : Unit ⊕ (ℝ≥0∞ × ℝ≥0∞ × S12.SidePath) := n.map id fun v => (v.2.2.2.2.1,v.2.2.2.2.2.1,v.2.2.2.2.2.2.1)

theorem eq_of {x y : Unit ⊕ S12.PrimaryNode} (h : named x = named y) (h' : sized x = sized y) : x = y := by
  cases x with
  | inl u => cases y with
    | inl w => rfl
    | inr w => simp [named] at h
  | inr v => cases y with
    | inl w => simp [named] at h
    | inr w =>
      have a : P701.nodeNames v = P701.nodeNames w := Sum.inr.inj h
      have b := Sum.inr.inj h'
      obtain ⟨v1,v2,v3,v4,v5,v6,v7,v8⟩ := v
      obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := w
      simp only [P701.nodeNames, Prod.mk.injEq, true_and] at a b
      obtain ⟨a1,a2,a3,a4,a5⟩ := a
      obtain ⟨b1,b2,b3⟩ := b
      subst a1 a2 a3 a4 a5 b1 b2 b3
      rfl

theorem sized_rekey (n : ℕ) (x : Unit ⊕ S12.PrimaryNode) : sized (P1163.rekey n x) = sized x := by cases x <;> rfl

theorem sized_normal (m : EntryMode) (T : S12.PrimaryInput) (e : S12.Address) : sized (normalTree m T e) = sized (T e) := by
  unfold normalTree
  cases T e with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem area_sized {x y : Unit ⊕ S12.PrimaryNode} (h : sized x = sized y) : nodeArea x = nodeArea y := by
  cases x <;> cases y <;> simp only [sized, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq] at h
  · rfl
  · exact h.2.1

/-- Trees with equal names and equal sizes after renumbering are equal after renumbering. -/
theorem normal_eq {m m' : EntryMode} {T T' : S12.PrimaryInput} (h : ∀ e, named (normalTree m T e) = named (normalTree m' T' e)) (h' : ∀ e, sized (T e) = sized (T' e)) : normalTree m T = normalTree m' T' :=
  funext fun e => eq_of (h e) (by rw [sized_normal, sized_normal, h'])

theorem child_sized {v v' : SurfaceInput} {d d' : S12.Address} (h : SameChild .marks v d v' d') (e : S12.Address) : sized (treeBelow d v.1 e) = sized (treeBelow d' v'.1 e) := by
  obtain ⟨p, p', -, -, -, h, -⟩ := h
  have := congrArg sized (congrFun h e)
  rwa [sized_normal, sized_normal] at this

/-! ### Children of passages -/

/-- The entry is the caller of rank n in D, with its sizes. -/
def SweptSize (v : SurfaceInput) (D : Set S12.Address) (n : ℕ) (T : S12.PrimaryInput) : Prop :=
  (∃ d, HasRank v D d n ∧ ∀ e, sized (T e) = sized (treeBelow d v.1 e)) ∨ ((∀ d, ¬ HasRank v D d n) ∧ ∀ e, T e = .inl ())

theorem swept_equal {v v' : SurfaceInput} {D D' : Set S12.Address} {R : S12.Address → S12.Address → Prop} (h : Paired v D v' D' R)
    (hu : ∀ d ∈ D', ∀ d' ∈ D', ∀ p p', nodeAt v' d = some p → nodeAt v' d' = some p' → perimOf p = perimOf p' → d = d')
    {n : ℕ} {m m' : EntryMode} {T T' : S12.PrimaryInput} (h1 : Swept v D n m T) (h2 : Swept v' D' n m' T') (k1 : SweptSize v D n T) (k2 : SweptSize v' D' n T') :
    normalMode m = normalMode m' ∧ normalTree m T = normalTree m' T' := by
  obtain ⟨a, b⟩ := swept_same h hu h1 h2
  refine ⟨a, normal_eq b fun e => ?_⟩
  rcases k1 with ⟨d, c1, c2⟩ | ⟨c1, c2⟩ <;> rcases k2 with ⟨d', g1, g2⟩ | ⟨g1, g2⟩
  · rw [c2, g2, child_sized (h.rank hu c1 g1).1]
  · rcases h1 with ⟨_, _, _, _, rfl, _⟩ | ⟨q, _⟩
    · have e0 := b e
      rcases h2 with ⟨d', _, q, _⟩ | ⟨_, -, _⟩
      · exact absurd q (g1 d')
      · -- names see that there is a node on one side only
        have e1 : named (T e) = named (T' e) := by
          have z1 : (∃ w, T e = .inr w) ↔ ∃ w, T' e = .inr w := by
            have q1 : ∀ (m : EntryMode) (T : S12.PrimaryInput), (∃ w, T e = .inr w) ↔ ∃ w, named (normalTree m T e) = .inr w := fun m T => by
              unfold normalTree named
              cases T e with
              | inl u => simp
              | inr v => dsimp only; split_ifs <;> simp
            rw [q1 m' T', ← e0]; exact q1 _ T
          have z2 : T' e = .inl () := g2 e
          rw [z2]
          cases z3 : T e with
          | inl u => rfl
          | inr w => obtain ⟨w', hw'⟩ := z1.1 ⟨w, z3⟩; rw [z2] at hw'; cases hw'
        rw [g2 e] at e1 ⊢
        cases z3 : T e with
        | inl u => rfl
        | inr w => rw [z3] at e1; simp [named] at e1
    · exact absurd c1 (q d)
  · exact absurd g1 (h.none c1 d')
  · rw [c2, g2]

/-! ### Callers which are stopped -/

/-- The sizes of the entry which is the caller a from the time s on (`l = (a,s,_)`): life time and route are what is left, the area is the sum over the children, and the children are the later ones. -/
def StoppedSize (v : SurfaceInput) (l : Spot) (T : S12.PrimaryInput) : Prop :=
  ∃ p w, nodeAt v l.1 = some p ∧ T [] = .inr w ∧ lifeOf w = ENNReal.ofReal ((lifeOf p).toReal - l.2.1) ∧ (∀ u, P594.nodeArea (T []) = ∑' r, nodeArea (T [r]) ∧ w.2.2.2.2.2.2.1 u = p.2.2.2.2.2.2.1 (l.2.1 + u)) ∧
    ∀ r, ∃ d, HasRank v (kidsAfter v l) d r ∧ ∀ e, sized (T (r :: e)) = sized (treeBelow d v.1 e)

/-- After its life time the route of a caller is at 0, and life times are finite. -/
structure Ends0 (v : SurfaceInput) : Prop where
  top : ∀ a p, nodeAt v a = some p → lifeOf p ≠ ⊤
  stop : ∀ a p, nodeAt v a = some p → ∀ s : ℝ≥0, lifeOf p ≤ s → p.2.2.2.2.2.2.1 s = 0

theorem ends_of {v : SurfaceInput} (S : Sane v) : Ends0 v where
  top a p h := by rw [S.node_eq h]; exact S.facts.tree.top a
  stop a p h s hs := by rw [S.node_eq h] at hs ⊢; exact S.stop a s hs

/-- Life times which are left. -/
theorem life_left {p p' : S12.PrimaryNode} {s s' : ℝ≥0} (h1 : lifeOf p ≠ ⊤) (h2 : lifeOf p' ≠ ⊤) (h : (s : ℝ≥0∞) < lifeOf p)
    (H : ∀ u : ℝ≥0, ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p ↔ ((s' + u : ℝ≥0) : ℝ≥0∞) < lifeOf p') : (lifeOf p).toReal - s = (lifeOf p').toReal - s' := by
  lift lifeOf p to ℝ≥0 using h1 with x
  lift lifeOf p' to ℝ≥0 using h2 with x'
  have h0 : (s' : ℝ≥0∞) < (x' : ℝ≥0∞) := by simpa using (H 0).1 (by simpa using h)
  simp only [ENNReal.coe_lt_coe] at H h h0
  simp only [ENNReal.coe_toReal]
  obtain ⟨d, rfl⟩ := exists_add_of_le h.le
  obtain ⟨d', rfl⟩ := exists_add_of_le h0.le
  simp only [add_lt_add_iff_left] at H
  have : d = d' := le_antisymm (not_lt.1 fun q => lt_irrefl _ ((H d').1 q)) (not_lt.1 fun q => lt_irrefl _ ((H d).2 q))
  subst this; push_cast; ring

theorem stopped_equal {v v' : SurfaceInput} (hv : Tidy v) (hv' : Tidy v') (z : Ends0 v) (z' : Ends0 v') {l l' : Spot} (E : SameEnd .marks v l.1 l.2.1 v' l'.1 l'.2.1) (hl : IsRest v l)
    {m m' : EntryMode} {T T' : S12.PrimaryInput} (h : Stopped v l m T) (h' : Stopped v' l' m' T') (k : StoppedSize v l T) (k' : StoppedSize v' l' T') :
    normalMode m = normalMode m' ∧ normalTree m T = normalTree m' T' := by
  obtain ⟨a, b⟩ := stopped_same hv hv' E hl h h'
  refine ⟨a, normal_eq b ?_⟩
  obtain ⟨p₀, e0, hlife⟩ := hl
  obtain ⟨p, w, hp, hw, w1, w2, w3⟩ := k
  obtain ⟨p', w', hp', hw', w1', w2', w3'⟩ := k'
  obtain rfl : p = p₀ := Option.some.inj (hp.symm.trans e0)
  have low : ∀ r e, sized (T (r :: e)) = sized (T' (r :: e)) := fun r e => by
    obtain ⟨d, g1, g2⟩ := w3 r
    obtain ⟨d', g1', g2'⟩ := w3' r
    rw [g2, g2', child_sized ((after_paired E).rank (apart_after hv') g1 g1').1]
  obtain ⟨q, q', f1, f2, -, -, -, f3, f4, -⟩ := id E
  obtain rfl : p = q := Option.some.inj (hp.symm.trans f1)
  obtain rfl : p' = q' := Option.some.inj (hp'.symm.trans f2)
  rintro (_ | ⟨r, e⟩)
  · have areas : nodeArea (T []) = nodeArea (T' []) := by
      rw [(w2 0).1, (w2' 0).1]
      exact tsum_congr fun r => area_sized (low r [])
    have lives : lifeOf w = lifeOf w' := by rw [w1, w1', life_left (z.top _ _ hp) (z'.top _ _ hp') hlife f3]
    have routes : w.2.2.2.2.2.2.1 = w'.2.2.2.2.2.2.1 := by
      refine P1694.side_ext fun u => ?_
      rw [(w2 u).2, (w2' u).2]
      by_cases hu : ((l.2.1 + u : ℝ≥0) : ℝ≥0∞) < lifeOf p
      · ext i
        exact f4 i u hu
      · rw [z.stop _ _ hp _ (not_lt.1 hu), z'.stop _ _ hp' _ (not_lt.1 fun q => hu ((f3 u).2 q))]
    rw [hw, hw'] at areas ⊢
    exact congrArg Sum.inr (Prod.ext lives (Prod.ext areas routes))
  · exact low r e

end CriticalFK.P2182

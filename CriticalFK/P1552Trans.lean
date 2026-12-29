import CriticalFK.P1552Copies

/-! P1552: `P598.SamePassage` with ONE sign changed (`u ≤ t - s` for `u < t - s` in the clause of the births).
With this text the relation `Passages` is transitive for all inputs, which `SameClass` needs, because it compares with every input u, not only with typical ones. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1552
open CriticalFK.I01
open P598 (nodeAt signOf sourceOf lifeOf sideOf trunk BornAt KidMatch SameChild kid core)

/-- `P598.SamePassage`; the only change: children are compared for `0 < u ≤ t - s`, so also at the last time t, where the side lengths are read. -/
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

/-- `P598.Passages` over it. -/
def Passages (g : ReadChart) (W : Set ℂ) : Set (SurfaceInput × SurfaceInput) :=
  {r | ∀ (a : S12.Address) (s t : ℝ≥0) p, nodeAt r.1 a = some p → s < t → (t : ℝ≥0∞) < lifeOf p → trunk g r.1 a s t ⊆ pt '' W →
    ∃ a' s', SamePassage g W r.1 a s t r.2 a' s'}

/-- The repaired text implies the old one: users keep everything they had. -/
theorem SamePassage.old {g : ReadChart} {W : Set ℂ} {v v' : SurfaceInput} {a a' : S12.Address} {s t s' : ℝ≥0}
    (h : SamePassage g W v a s t v' a' s') : P598.SamePassage g W v a s t v' a' s' := by
  obtain ⟨p,p',h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  exact ⟨p,p',h1,h2,h3,h4,h5,h6,h7,fun u k h0 hu => h8 u k h0 (by first | exact hu | exact hu.le),h9⟩

theorem sameChild_trans {g : ReadChart} {v v' v'' : SurfaceInput} {c c' c'' : S12.Address}
    (h : SameChild g v c v' c') (h' : SameChild g v' c' v'' c'') : SameChild g v c v'' c'' := by
  obtain ⟨p,q,h1,h2,h3,h4,h5⟩ := h
  obtain ⟨q',r,g1,g2,g3,g4,g5⟩ := h'
  obtain rfl := Option.some.inj (h2.symm.trans g1)
  exact ⟨p,r,h1,g2,h3.trans g3,h4.trans g4,fun e => (h5 e).trans (g5 e)⟩

theorem kidMatch_trans {g : ReadChart} {W : Set ℂ} {v v' v'' : SurfaceInput} {c c' c'' : S12.Address}
    (h : KidMatch g W v c v' c') (h' : KidMatch g W v' c' v'' c'') : KidMatch g W v c v'' c'' := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  obtain ⟨g1,g2,g3,g4⟩ := h'
  exact ⟨h1.trans g1,fun hc => sameChild_trans (h2 hc) (g2 (h1.1 hc)),h3.trans g3,h4.trans g4⟩

theorem samePassage_trans {g : ReadChart} {W : Set ℂ} {v v' v'' : SurfaceInput} {a a' a'' : S12.Address} {s t s' s'' : ℝ≥0}
    (h : SamePassage g W v a s t v' a' s') (h' : SamePassage g W v' a' s' (s' + (t - s)) v'' a'' s'') :
    SamePassage g W v a s t v'' a'' s'' := by
  obtain ⟨p,q,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  obtain ⟨q',r,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩ := h'
  obtain rfl := Option.some.inj (h2.symm.trans g1)
  have e : s' + (t - s) - s' = t - s := add_tsub_cancel_left _ _
  rw [e] at g6 g7 g8 g9
  refine ⟨p,r,h1,g2,h3.trans g3,h4.trans g4,fun hs => (h5 hs).trans (g5 (h4.1 hs)),g6,h7.trans g7,fun u k h0 hu => ⟨fun i hi => ?_,fun i hi => ?_⟩,
    fun k u w huw hw hc => (h9 k u w huw hw hc).trans (g9 k u w huw hw fun i x hx hx' hi => ?_)⟩
  · obtain ⟨i',hi',m⟩ := (h8 u k h0 hu).1 i hi
    obtain ⟨i'',hi'',m'⟩ := (g8 u k h0 hu).1 i' hi'
    exact ⟨i'',hi'',kidMatch_trans m m'⟩
  · obtain ⟨i',hi',m'⟩ := (g8 u k h0 hu).2 i hi
    obtain ⟨i'',hi'',m⟩ := (h8 u k h0 hu).2 i' hi'
    exact ⟨i'',hi'',kidMatch_trans m m'⟩
  · -- this is the place where the last time t is needed
    obtain ⟨i',hi',m⟩ := (h8 x k ((zero_le).trans_lt hx) (hx'.trans hw)).2 i hi
    exact m.1.1 (hc i' x hx hx' hi')

/-- **The repaired relation is transitive.** -/
theorem passages_trans (g : ReadChart) (W : Set ℂ) (u v w : SurfaceInput) (h : (u,v) ∈ Passages g W) (h' : (v,w) ∈ Passages g W) :
    (u,w) ∈ Passages g W := by
  intro a s t p hp hst ht hW
  obtain ⟨a',s',hs⟩ := h a s t p hp hst ht hW
  obtain ⟨p',q,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := id hs
  obtain ⟨a'',s'',hs'⟩ := h' a' s' (s' + (t - s)) q h2 (lt_add_of_pos_right _ (tsub_pos_of_lt hst)) h6 (h7 ▸ hW)
  exact ⟨a'',s'',samePassage_trans hs hs'⟩

theorem passages_refl (g : ReadChart) (W : Set ℂ) (v : SurfaceInput) : (v,v) ∈ Passages g W := by
  intro a s t p h hst ht _
  have e : s + (t - s) = t := add_tsub_cancel_of_le hst.le
  refine ⟨a,s,p,p,h,h,rfl,Iff.rfl,fun _ => Iff.rfl,by rwa [e],by rw [e],fun u k _ _ => ⟨fun i hi => ?_,fun i hi => ?_⟩,
    fun _ _ _ _ _ _ => rfl⟩ <;>
  · obtain ⟨c,hc⟩ := P598.kid_node hi
    exact ⟨i,hi,P598.kidMatch_refl g W v _ hc⟩

/-- `K13.Gap7` over the repaired text. -/
def Gap7' : Prop := K13.FiniteClasses Passages

end CriticalFK.P1552
#print axioms CriticalFK.P1552.passages_trans

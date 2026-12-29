import CriticalFK.P1553Defs

/-! P1553: `P598.Ends` is transitive over inputs whose nodes have positive perimeter, and a fresh child which agrees with another one is the same end.
No probability here. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open P598 (nodeAt signOf sourceOf lifeOf sideOf BornAt SameChild SameEnd kid core rest perimOf treeBelow below' modeOf kept)

theorem sameEnd_trans {g : ReadChart} {v v' v'' : SurfaceInput} {a a' a'' : S12.Address} {s s' s'' : ℝ≥0}
    (h : SameEnd g v a s v' a' s') (h' : SameEnd g v' a' s' v'' a'' s'') : SameEnd g v a s v'' a'' s'' := by
  obtain ⟨p,q,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := h
  obtain ⟨q',r,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10⟩ := h'
  obtain rfl := Option.some.inj (h2.symm.trans g1)
  refine ⟨p,r,h1,g2,h3.trans g3,h4.trans g4,fun e => (h5 e).trans (g5 (h4.1 e)),fun u => (h6 u).trans (g6 u),
    fun k u hu => (h7 k u hu).trans (g7 k u ((h6 u).1 hu)),fun k => (h8 k).trans (g8 k),h9.trans g9,fun u k hu => ⟨fun i hi => ?_,fun i hi => ?_⟩⟩
  · obtain ⟨i',hi',m⟩ := (h10 u k hu).1 i hi
    obtain ⟨i'',hi'',m'⟩ := (g10 u k hu).1 i' hi'
    exact ⟨i'',hi'',P1552.sameChild_trans m m'⟩
  · obtain ⟨i',hi',m'⟩ := (g10 u k hu).2 i hi
    obtain ⟨i'',hi'',m⟩ := (h10 u k hu).2 i' hi'
    exact ⟨i'',hi'',P1552.sameChild_trans m m'⟩

/-- Every node has a positive perimeter at its birth. -/
def Fat (v : SurfaceInput) : Prop := ∀ a p, nodeAt v a = some p → 0 < perimOf p

theorem ends_trans {g : ReadChart} {W : Set ℂ} {u v w : SurfaceInput} (hv : Fat v) (h : (u,v) ∈ P598.Ends g W) (h' : (v,w) ∈ P598.Ends g W) :
    (u,w) ∈ P598.Ends g W := by
  intro a s p hp hs h0 hW
  obtain ⟨a',s',hs'⟩ := h a s p hp hs h0 hW
  obtain ⟨p₀,q,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := id hs'
  obtain rfl := Option.some.inj (hp.symm.trans h1)
  have hl := (h6 0).1 (by rwa [add_zero])
  rw [add_zero] at hl
  have hW' : rest g v a' s' ⊆ pt '' W := h9 ▸ hW
  obtain ⟨a'',s'',hs''⟩ := h' a' s' q h2 hl (hv a' q h2) hW'
  exact ⟨a'',s'',sameEnd_trans hs' hs''⟩

/-! ### Addresses -/

theorem below_nil (c : S12.Address) : below' c [] = c := by unfold below'; split_ifs with h <;> simp [h]
theorem below_cons (c : S12.Address) (i : ℕ) (e : S12.Address) : below' c (i :: e) = below' (kid c i) e := by
  unfold kid below'
  split_ifs with h <;> simp_all
theorem kid_ne (c : S12.Address) (i : ℕ) : kid c i ≠ [] := by unfold kid below'; split_ifs <;> simp

/-- Every address is a root or a child. -/
theorem root_or_kid (a : S12.Address) : (a = [] ∨ a = [0]) ∨ ∃ b i, a = kid b i := by
  rcases List.eq_nil_or_concat a with h | ⟨l,i,h⟩
  · exact .inl (.inl h)
  rcases l.eq_nil_or_concat with h' | ⟨l',i',h'⟩
  · subst h'
    rcases i with _ | i
    · exact .inl (.inr (by simpa using h))
    · exact .inr ⟨[],i,by simpa [kid,below'] using h⟩
  · exact .inr ⟨l,i,by rw [h]; simp [kid,below',h']⟩

/-! ### Fresh children -/

theorem node_below (v : SurfaceInput) (c e : S12.Address) : nodeAt v (below' c e) =
    match treeBelow c v.1 e with | .inl _ => none | .inr _ => nodeAt v (below' c e) := by
  unfold treeBelow nodeAt
  cases v.1 (below' c e) <;> rfl

/-- Equal trees below c and c': the nodes agree up to the birth number. -/
theorem node_eq {v v' : SurfaceInput} {c c' : S12.Address} (h : treeBelow c v.1 = treeBelow c' v'.1) (e : S12.Address) :
    (nodeAt v (below' c e)).map Prod.snd = (nodeAt v' (below' c' e)).map Prod.snd := by
  have h1 := congrFun h e
  unfold treeBelow at h1
  unfold nodeAt
  generalize v.1 (below' c e) = x at h1 ⊢
  generalize v'.1 (below' c' e) = y at h1 ⊢
  rcases x with x | x <;> rcases y with y | y <;> simp_all

theorem tree_kid {v v' : SurfaceInput} {c c' : S12.Address} (h : treeBelow c v.1 = treeBelow c' v'.1) (i : ℕ) :
    treeBelow (kid c i) v.1 = treeBelow (kid c' i) v'.1 := by
  funext e
  have h1 := congrFun h (i :: e)
  unfold treeBelow at h1 ⊢
  rw [below_cons, below_cons] at h1
  generalize v.1 (below' (kid c i) e) = x at h1 ⊢
  generalize v'.1 (below' (kid c' i) e) = y at h1 ⊢
  rcases x with x | x <;> rcases y with y | y <;> simp_all

theorem mode_eq {p q : S12.PrimaryNode} (h : p.2 = q.2) : modeOf p = modeOf q := by
  unfold modeOf sourceOf signOf; rw [h]

/-- Equal trees and cells: the children agree. -/
theorem child_same {g : ReadChart} {v v' : SurfaceInput} {c c' : S12.Address} (h : treeBelow c v.1 = treeBelow c' v'.1)
    (hc : ∀ e, core g v (below' c e) = core g v' (below' c' e)) (i : ℕ) {q} (hq : nodeAt v (kid c i) = some q) : SameChild g v (kid c i) v' (kid c' i) := by
  have h1 := node_eq h [i]
  change (nodeAt v (kid c i)).map Prod.snd = (nodeAt v' (kid c' i)).map Prod.snd at h1
  rw [hq] at h1
  obtain ⟨q',hq',e⟩ := Option.map_eq_some_iff.1 h1.symm
  refine ⟨q,q',hq,hq',by rw [mode_eq e.symm],by rw [mode_eq e.symm, tree_kid h],fun e => ?_⟩
  rw [← below_cons, ← below_cons]; exact hc _

/-- **A fresh child which agrees with another child is the same end.** -/
theorem SameChild.end {g : ReadChart} {v v' : SurfaceInput} {c c' : S12.Address} (h : SameChild g v c v' c') {p} (hp : nodeAt v c = some p)
    (h0 : sourceOf p ≠ 0) : SameEnd g v c 0 v' c' 0 := by
  obtain ⟨p₀,p',h1,h2,h3,h4,h5⟩ := h
  obtain rfl := Option.some.inj (hp.symm.trans h1)
  have m1 : (modeOf p).1 = true := by simp [modeOf,h0]
  have n1 : normalMode (modeOf p) = modeOf p := by unfold normalMode; rw [m1]; rfl
  have m2 : (modeOf p').1 = true := by
    by_contra hn
    rw [n1] at h3
    unfold normalMode at h3
    rw [Bool.eq_false_of_ne_true hn] at h3
    have := congrArg Prod.fst h3
    rw [m1] at this
    exact absurd this (by simp)
  have tr : ∀ {e : EntryMode} {T : S12.PrimaryInput}, e.1 = true → normalTree e T = T := fun {e T} he => by
    funext a
    unfold normalTree
    rw [he]
    cases T a <;> simp
  rw [tr m1, tr m2] at h4
  have e := node_eq h4 []
  rw [below_nil, below_nil, hp, h2] at e
  have e : p.2 = p'.2 := by simpa using e
  have es : ∀ k t, sideOf p k t = sideOf p' k t := fun k t => by unfold sideOf; rw [e]
  have el : lifeOf p = lifeOf p' := by unfold lifeOf; rw [e]
  have ek : ∀ k, kept p 0 k = kept p' 0 k := fun k => by
    have : P598.remains p 0 = P598.remains p' 0 := by
      funext j; unfold P598.remains P598.offset perimOf sourceOf sideOf; rw [e]
    unfold kept; rw [this]
  have ep : perimOf p = perimOf p' := by unfold perimOf; rw [es, es]
  have hb : ∀ i k τ, BornAt v c i k τ ↔ BornAt v' c' i k τ := fun i k τ => by
    have e1 := node_eq h4 [i]
    change (nodeAt v (kid c i)).map Prod.snd = (nodeAt v' (kid c' i)).map Prod.snd at e1
    have es' : sideOf p k = sideOf p' k := funext (es k)
    constructor
    · rintro ⟨x,y,hx,hy,r⟩
      obtain rfl := Option.some.inj (hp.symm.trans hx)
      rw [hy] at e1
      obtain ⟨y',hy',ey⟩ := Option.map_eq_some_iff.1 e1.symm
      refine ⟨p',y',h2,hy',?_⟩
      have : perimOf y' = perimOf y := by unfold perimOf sideOf; rw [ey]
      rw [this, ey, ← es', ← el]; exact r
    · rintro ⟨x,y,hx,hy,r⟩
      obtain rfl := Option.some.inj (h2.symm.trans hx)
      rw [hy] at e1
      obtain ⟨y',hy',ey⟩ := Option.map_eq_some_iff.1 e1
      refine ⟨p,y',hp,hy',?_⟩
      have : perimOf y' = perimOf y := by unfold perimOf sideOf; rw [ey]
      rw [this, ey, es', el]; exact r
  refine ⟨p,p',hp,h2,by unfold signOf; rw [e],Iff.rfl,fun _ => by unfold sourceOf; rw [e],fun u => by rw [el],fun k u _ => es k _,ek,?_,
    fun u k hu => ⟨fun i hi => ?_,fun i hi => ?_⟩⟩
  · unfold rest
    simp only [hb]
    congr 1
    refine iUnion₂_congr fun i _ => h5 [i]
  · obtain ⟨y,hy⟩ := P598.kid_node hi
    exact ⟨i,(hb i k _).1 hi,child_same h4 h5 i hy⟩
  · obtain ⟨y,hy⟩ := P598.kid_node ((hb i k _).2 hi)
    exact ⟨i,(hb i k _).2 hi,child_same h4 h5 i hy⟩

end CriticalFK.P1553
#print axioms CriticalFK.P1553.SameChild.end
#print axioms CriticalFK.P1553.ends_trans

import CriticalFK.P2043Same

/-! P2043, part 6: **`same_child`**: tied addresses which are touched at the same point are the same child in the sense of `P598.SameChild`. No probability. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (nodeAt signOf sourceOf lifeOf sideOf core kept kid below' modeOf treeBelow SameChild)

theorem tree_at {v : SurfaceInput} {c e : S12.Address} {p : S12.PrimaryNode} (h : nodeAt v (below' c e) = some p) :
    treeBelow c v.1 e = .inr (Encodable.encode e,p.2) := by
  unfold treeBelow
  unfold nodeAt at h
  rcases hx : v.1 (below' c e) with u | q
  · rw [hx] at h; cases h
  · rw [hx] at h; obtain rfl := Option.some.inj h; rfl

theorem relabel_id {α : Type} (f : ℕ → Unit ⊕ α) : relabel some f = f := rfl
theorem pairs_id (f : ℕ → Unit ⊕ ℕ) : relabelPairs some f = f := by funext k; unfold relabelPairs; simp
theorem node_id (v : S12.PrimaryNode) : relabelNode some v = v := by
  unfold relabelNode; rw [relabel_id, pairs_id]

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits} {a b : S12.Address}

theorem rim_iff {p : S12.PrimaryNode} (hs : (V a).Shows w.2.1 a p) (hK : Kept w V) (i : ℕ) :
    Rim p.2.2.2.2.2.2.2.1 i ↔ aim w.2 (V a).caller i ∈ core .marks w.1.1 a := by
  rw [← hK a i]; unfold Rim; rw [hs.labels i]; simp [onRim]

theorem mode_zero {p : S12.PrimaryNode} : (modeOf p).1 = false ↔ sourceOf p = 0 := by
  unfold modeOf; split_ifs with h <;> simp_all

variable (B : Both W P O w V w' V')
include B

/-- The targets on the rim of tied addresses are matched as the targets in P are. -/
theorem Both.matched (hT : Tied P O w V w' V' a b) {p q : S12.PrimaryNode} (hp : (V a).Shows w.2.1 a p) (hq : (V' b).Shows w'.2.1 b q) :
    Even (Rim p.2.2.2.2.2.2.2.1) (Rim q.2.2.2.2.2.2.2.1) ∧
      ∀ i j, Rel (Rim p.2.2.2.2.2.2.2.1) (Rim q.2.2.2.2.2.2.2.1) i j → Rel (InP P w (V a).caller) (InP P w' (V' b).caller) i j := by
  obtain ⟨H,hr⟩ := B.read hT
  obtain ⟨hE,hA⟩ := lists hr.targets
  have hc := hr.core B.good B.good' B.finish B.finish'
  have r1 := rim_iff hp B.solo.kept
  have r2 := rim_iff hq B.solo'.kept
  rw [← hc] at r2
  have hS : ∀ i, Rim p.2.2.2.2.2.2.2.1 i → InP P w (V a).caller i := fun i h => hT.inside ((r1 i).1 h)
  have hS' : ∀ i, Rim q.2.2.2.2.2.2.2.1 i → InP P w' (V' b).caller i := fun i h => hT.inside ((r2 i).1 h)
  have hR : ∀ i j, Rel (InP P w (V a).caller) (InP P w' (V' b).caller) i j → (Rim p.2.2.2.2.2.2.2.1 i ↔ Rim q.2.2.2.2.2.2.2.1 j) := fun i j h => by
    rw [r1, r2, hA i j h]
  refine ⟨hE.sub hS hS' hR,fun i j h => ?_⟩
  obtain ⟨k,hk⟩ := hE.right (hS i h.1)
  have := hk.sub hE hS hS' hR h.1
  rwa [rank_inj this.2.1 h.2.1 (this.2.2.symm.trans h.2.2)] at hk

/-- **Tied addresses which are touched at the same point are the same child.** -/
theorem Both.same_child (hT : Tied P O w V w' V' a b) (ht : Touch w V w' V' a b) : SameChild .marks w.1.1 a w'.1.1 b := by
  obtain ⟨p,hp,hs⟩ := node_shows B.good.tour a
  obtain ⟨q,hq,hs'⟩ := node_shows B.good'.tour b
  obtain ⟨H,hr⟩ := B.read hT
  obtain ⟨hE,hM⟩ := B.matched hT hs hs'
  obtain ⟨h1,-,-,-⟩ := hr.node B.good B.good' B.finish B.finish' B.near hT B.solo.dead B.solo'.dead hp hq
  have h5 := (B.sized a b hT ht p q hp hq).1
  -- two lists of matched targets agree after renumbering
  have key : ∀ {c d : S12.Address}, Tied P O w V w' V' c d → Touch w V w' V' c d → (V c).caller = (V a).caller → (V' d).caller = (V' b).caller →
      ∀ {p' q' : S12.PrimaryNode}, (V c).Shows w.2.1 c p' → (V' d).Shows w'.2.1 d q' →
      relabel (transmitted p.2.2.2.2.2.2.2.1) p'.2.2.2.2.2.2.2.1 = relabel (transmitted q.2.2.2.2.2.2.2.1) q'.2.2.2.2.2.2.2.1 ∧
      relabelPairs (transmitted p.2.2.2.2.2.2.2.1) p'.2.2.2.2.2.2.2.2 = relabelPairs (transmitted q.2.2.2.2.2.2.2.1) q'.2.2.2.2.2.2.2.2 := by
    intro c d hcd ht' k1 k2 p' q' g1 g2
    have hl : ∀ i j, Rel (Rim p.2.2.2.2.2.2.2.1) (Rim q.2.2.2.2.2.2.2.1) i j → (V c).label w.2.1 i = (V' d).label w'.2.1 j := fun i j h =>
      B.label hcd ht' (by rw [k1, k2]; exact hM i j h)
    refine ⟨relabel_eq hE fun i j h => ?_,pairs_eq hE fun i j i₂ j₂ h h' => ?_⟩
    · rw [g1.labels, g2.labels, hl i j h]
    · rw [g1.order, g2.order]; simp only [Nat.unpair_pair]; rw [hl i j h, hl i₂ j₂ h']
  refine ⟨p,q,hp,hq,?_,?_,fun e => ?_⟩
  · unfold normalMode
    by_cases h0 : sourceOf p = 0
    · rw [mode_zero.2 h0, mode_zero.2 (h5 ▸ h0)]
      obtain ⟨k1,k2⟩ := key hT ht rfl rfl hs hs'
      have e1 : modeOf p = (false,signOf p,p.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2) := by unfold modeOf; simp [h0]
      have e2 : modeOf q = (false,signOf q,q.2.2.2.2.2.2.2.1,q.2.2.2.2.2.2.2.2) := by unfold modeOf; simp [h5 ▸ h0]
      rw [e1, e2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [k1, k2, h1]
    · have h0' : sourceOf q ≠ 0 := h5 ▸ h0
      have e1 : modeOf p = (true,signOf p,freshMode.2.2) := by unfold modeOf; simp [h0]
      have e2 : modeOf q = (true,signOf q,freshMode.2.2) := by unfold modeOf; simp [h0']
      rw [e1, e2, h1]
  · funext e
    -- the condition for renumbering, in words of the visits
    have cond : ∀ {w : Full} {V : Visits} (_ : Good w V) {a : S12.Address} {p : S12.PrimaryNode}, nodeAt w.1.1 a = some p →
        (((modeOf p).1 = false ∧ ∀ i ≤ e.length, nodeSource (treeBelow a w.1.1.1 (e.take i)) = 0) ↔ ∀ i ≤ e.length, (V (below' a (e.take i))).start ≠ 0) :=
      fun {w V} h {a p} hp => by
        have hz : ∀ i, nodeSource (treeBelow a w.1.1.1 (e.take i)) = 0 ↔ (V (below' a (e.take i))).start ≠ 0 := fun i => by
          obtain ⟨p',hp',-⟩ := node_shows h.tour (below' a (e.take i))
          rw [tree_at hp']; exact h.births.source _ p' hp'
        refine ⟨fun x i hi => (hz i).1 (x.2 i hi),fun x => ⟨?_,fun i hi => (hz i).2 (x i hi)⟩⟩
        have := x 0 zero_le
        rw [List.take_zero, below_nil] at this
        exact mode_zero.2 ((h.births.source a p hp).2 this)
    obtain ⟨hTe,hte⟩ := B.below e a b hT ht
    obtain ⟨p',hp',g1⟩ := node_shows B.good.tour (below' a e)
    obtain ⟨q',hq',g2⟩ := node_shows B.good'.tour (below' b e)
    have hiff : (∀ i ≤ e.length, (V (below' a (e.take i))).start ≠ 0) ↔ ∀ i ≤ e.length, (V' (below' b (e.take i))).start ≠ 0 :=
      forall₂_congr fun i _ => by
        obtain ⟨K,hk⟩ := B.read (B.below (e.take i) a b hT ht).1
        exact not_congr hk.zero
    unfold normalTree
    rw [tree_at hp', tree_at hq']
    dsimp only
    by_cases hc : ∀ i ≤ e.length, (V (below' a (e.take i))).start ≠ 0
    · rw [ite_eq_left ((cond B.good hp).2 hc), ite_eq_left ((cond B.good' hq).2 (hiff.1 hc))]
      have h0 := mode_zero.1 ((cond B.good hp).2 hc).1
      have e1 : (modeOf p).2.2.1 = p.2.2.2.2.2.2.2.1 := by unfold modeOf; simp [h0]
      have e2 : (modeOf q).2.2.1 = q.2.2.2.2.2.2.2.1 := by unfold modeOf; simp [h5 ▸ h0]
      rw [e1, e2]
      obtain ⟨c1,c2⟩ := B.same_caller hT ht e hc
      obtain ⟨k1,k2⟩ := key hTe hte c1 c2 g1 g2
      exact congrArg _ (B.node hTe hte hp' hq' _ k1 k2)
    · rw [ite_eq_right fun x => hc ((cond B.good hp).1 x), ite_eq_right fun x => hc (hiff.2 ((cond B.good' hq).1 x))]
      obtain ⟨a1,a2⟩ := B.inside hT ht e (by push Not at hc; exact hc)
      obtain ⟨K,hk⟩ := B.read hTe
      obtain ⟨hE',-⟩ := lists hk.targets
      have hl : ∀ i, (V (below' a e)).label w.2.1 i = (V' (below' b e)).label w'.2.1 i := fun i => by
        obtain ⟨j,hj⟩ := hE'.right (a1 i)
        have := hj.eq a1 a2
        exact B.label hTe hte (this ▸ hj)
      have := B.node hTe hte hp' hq' (s := some) (s' := some) (Encodable.encode e)
        (by rw [relabel_id, relabel_id]; funext i; rw [g1.labels, g2.labels, hl])
        (by rw [pairs_id, pairs_id]; funext i; rw [g1.order, g2.order, hl, hl])
      rw [node_id, node_id] at this
      exact congrArg _ this
  · obtain ⟨K,hk⟩ := B.read (B.below e a b hT ht).1
    exact hk.core B.good B.good' B.finish B.finish'

end Two
end CriticalFK.P2043
#print axioms CriticalFK.P2043.Both.same_child

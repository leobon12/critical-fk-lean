import CriticalFK.P2043Labels

/-! P2043, part 5: **tied children are the same child** (`same_child`): entry mode and tree in normal form, and all cells. Labels of continuing addresses are numbered again inside the entry (the
targets are matched by rank); below a fresh address all targets lie in P and have the same numbers in both. Sources of fresh addresses and areas are hypotheses here (`Sized`). No probability. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (nodeAt signOf sourceOf lifeOf sideOf core kept kid below' modeOf treeBelow SameChild)

/-! ### Numbering inside an entry -/

section Lists
variable {l l' : ℕ → Unit ⊕ ℝ}

/-- The label i is on the rim. -/
def Rim (l : ℕ → Unit ⊕ ℝ) (i : ℕ) : Prop := onRim (l i) = true

theorem trans_iff (l : ℕ → Unit ⊕ ℝ) (k i : ℕ) : transmitted l k = some i ↔ Rim l i ∧ Nat.count (Rim l) i = k := by
  have hc : ∀ i, ((List.range i).filter fun j => onRim (l j)).length = Nat.count (Rim l) i := fun i => by
    rw [range_count]; unfold Rim; congr!
  unfold transmitted
  simp only [hc]
  split_ifs with h
  · obtain ⟨h1,h2⟩ := h.choose_spec
    constructor
    · intro e; obtain rfl := Option.some.inj e; exact ⟨h1,h2⟩
    · rintro ⟨k1,k2⟩; exact congrArg some (rank_inj (S := Rim l) h1 k1 (h2.trans k2.symm))
  · exact ⟨fun e => (by cases e),fun x => absurd ⟨i,x⟩ h⟩

theorem trans_pair (hE : Even (Rim l) (Rim l')) (k : ℕ) :
    (transmitted l k = none ∧ transmitted l' k = none) ∨
      ∃ i j, transmitted l k = some i ∧ transmitted l' k = some j ∧ Rel (Rim l) (Rim l') i j := by
  rcases e : transmitted l k with _ | i
  · refine .inl ⟨rfl,?_⟩
    rcases e' : transmitted l' k with _ | j
    · rfl
    · obtain ⟨h1,h2⟩ := (trans_iff l' k j).1 e'
      obtain ⟨i,h3,h4⟩ := (hE k).2 ⟨j,h1,h2⟩
      rw [(trans_iff l k i).2 ⟨h3,h4⟩] at e; cases e
  · obtain ⟨h1,h2⟩ := (trans_iff l k i).1 e
    obtain ⟨j,h3,h4⟩ := (hE k).1 ⟨i,h1,h2⟩
    exact .inr ⟨i,j,rfl,(trans_iff l' k j).2 ⟨h3,h4⟩,h1,h3,h2.trans h4.symm⟩

theorem relabel_eq (hE : Even (Rim l) (Rim l')) {α : Type} {f f' : ℕ → Unit ⊕ α}
    (h : ∀ i j, Rel (Rim l) (Rim l') i j → f i = f' j) : relabel (transmitted l) f = relabel (transmitted l') f' := by
  funext k
  unfold relabel
  rcases trans_pair hE k with ⟨e,e'⟩ | ⟨i,j,e,e',hr⟩
  · rw [e, e']; rfl
  · rw [e, e']; exact h i j hr

theorem pairs_eq (hE : Even (Rim l) (Rim l')) {f f' : ℕ → Unit ⊕ ℕ}
    (h : ∀ i j i₂ j₂, Rel (Rim l) (Rim l') i j → Rel (Rim l) (Rim l') i₂ j₂ →
      f (Nat.pair i i₂) = f' (Nat.pair j j₂)) : relabelPairs (transmitted l) f = relabelPairs (transmitted l') f' := by
  funext k
  unfold relabelPairs
  rcases trans_pair hE k.unpair.1 with ⟨e,e'⟩ | ⟨i,j,e,e',hr⟩
  · rw [e, e']
  · rw [e, e']
    rcases trans_pair hE k.unpair.2 with ⟨g,g'⟩ | ⟨i₂,j₂,g,g',hr₂⟩
    · rw [g, g']
    · rw [g, g']; exact h _ _ _ _ hr hr₂
end Lists

theorem below_snoc (e : S12.Address) (i : ℕ) : ∀ d, below' d (e ++ [i]) = kid (below' d e) i := by
  induction e with
  | nil => intro d; rw [List.nil_append, below_cons, below_nil, below_nil]
  | cons j e ih => intro d; rw [List.cons_append, below_cons, below_cons, ih]

/-! ### One exploration -/

/-- What is used of each exploration alone. -/
structure Solo (w : Full) (V : Visits) : Prop where
  dead : Dead w
  kept : Kept w V
  /-- All targets of a fresh caller lie on its closed cell. -/
  whole : ∀ a, (V a).start = 0 → ∀ i, aim w.2 (V a).caller i ∈ core .marks w.1.1 a

/-- A child which does not begin at the time 0 keeps the caller. -/
theorem kid_caller {w : Full} {V : Visits} (h : Good w V) (a : S12.Address) (i : ℕ) (h0 : (V (kid a i)).start ≠ 0) : (V (kid a i)).caller = (V a).caller := by
  obtain ⟨j,-,c,-,hW⟩ := h.tour.1.children a i
  change (V (K13.kid a i)).caller = _
  change (V (K13.kid a i)).start ≠ 0 at h0
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n,-,hE⟩ := hW; exact absurd hE.start h0
  · rw [hW]
  · obtain ⟨n,-,hE⟩ := hW; exact absurd hE.start h0

/-- The point where the rim of a fresh caller was touched. -/
def touchAt (w : Full) (V : Visits) (a : S12.Address) : Sph := (K13.quantum w.2.1 (V a).caller).embed (V a).touch

theorem kid_touch {w : Full} {V : Visits} (h : Good w V) {a : S12.Address} {i : ℕ} {u : ℝ≥0} {σ : S07.Side} (hc : (V a).Cut w.2.1 i (u,σ))
    (h0 : (V (kid a i)).start = 0) : touchAt w V (kid a i) = track w.2 (V a).caller (V a).goal u := by
  obtain ⟨j,hj,c,-,hW⟩ := h.tour.1.children a i
  obtain rfl := K13.cut_unique hc hj
  unfold touchAt
  change (K13.quantum w.2.1 (V (K13.kid a i)).caller).embed (V (K13.kid a i)).touch = _
  change (V (K13.kid a i)).start = 0 at h0
  dsimp only at hW
  split_ifs at hW with h1 h2
  · obtain ⟨n,-,hE⟩ := hW; rw [hE.caller]; exact hE.touch
  · rw [hW] at h0
    exact absurd h0 hc.1.1.1.ne'
  · obtain ⟨n,-,hE⟩ := hW; rw [hE.caller]; exact hE.touch

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits} {a b : S12.Address} {H : ℝ≥0}

/-- Fresh addresses are touched at the same point. -/
def Touch (w : Full) (V : Visits) (w' : Full) (V' : Visits) (a b : S12.Address) : Prop := (V a).start = 0 → touchAt w V a = touchAt w' V' b

/-- **Sized**: tied addresses which are touched at the same point have the same source number and the same area. -/
def Sized (P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop :=
  ∀ a b, Tied P O w V w' V' a b → Touch w V w' V' a b → ∀ p q, nodeAt w.1.1 a = some p → nodeAt w'.1.1 b = some q → sourceOf p = sourceOf q ∧ p.2.2.2.2.2.1 = q.2.2.2.2.2.1

theorem Read.touch (hr : Read P O w V w' V' a b H) (h : Good w V) (h' : Good w' V') {i : ℕ} (hz : (V (kid a i)).start = 0 ↔ (V' (kid b i)).start = 0) :
    Touch w V w' V' (kid a i) (kid b i) := by
  intro h0
  obtain ⟨⟨u,σ⟩,hc,-⟩ := h.tour.1.children a i
  obtain ⟨x,x0,rfl⟩ := cut_time hc
  have hx : x < H := (time_iff hr.life x).1 hc.1.1.2.1
  rw [kid_touch h hc h0, kid_touch h' ((hr.cut i x σ).1 hc) (hz.1 h0)]; exact (hr.track x hx).symm

/-- Everything which is used of a pair. -/
structure Both (W P O : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop where
  good : Good w V
  good' : Good w' V'
  finish : Finish w V
  finish' : Finish w' V'
  near : Near W P O w V w' V'
  PO : onSphere P ⊆ onSphere O
  PW : onSphere P ⊆ onSphere W
  solo : Solo w V
  solo' : Solo w' V'
  unique : Unique w'
  sized : Sized P O w V w' V'

variable (B : Both W P O w V w' V')
include B

theorem Both.read (hT : Tied P O w V w' V' a b) : ∃ H, Read P O w V w' V' a b H := hT.read B.good B.good' B.finish B.finish' B.near B.PW

theorem Both.kid (hT : Tied P O w V w' V' a b) (i : ℕ) : Tied P O w V w' V' (kid a i) (kid b i) ∧ Touch w V w' V' (kid a i) (kid b i) := by
  have hk := hT.kid B.good B.good' B.finish B.finish' B.near B.PO B.PW B.unique i
  obtain ⟨H,hr⟩ := B.read hT
  obtain ⟨K,hs⟩ := B.read hk
  exact ⟨hk,hr.touch B.good B.good' hs.zero⟩

theorem Both.below (e : S12.Address) : ∀ a b, Tied P O w V w' V' a b → Touch w V w' V' a b → Tied P O w V w' V' (below' a e) (below' b e) ∧
    Touch w V w' V' (below' a e) (below' b e) := by
  induction e with
  | nil => intro a b hT ht; rw [below_nil, below_nil]; exact ⟨hT,ht⟩
  | cons i e ih => intro a b hT _; rw [below_cons, below_cons]; exact ih _ _ (B.kid hT i).1 (B.kid hT i).2

/-- All targets of both callers lie in P. -/
def AllIn (P : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) (a b : S12.Address) : Prop :=
  (∀ i, InP P w (V a).caller i) ∧ ∀ i, InP P w' (V' b).caller i

theorem Both.fresh (hT : Tied P O w V w' V' a b) (h0 : (V a).start = 0) : AllIn P w V w' V' a b := by
  obtain ⟨H,hr⟩ := B.read hT
  refine ⟨fun i => hT.inside (B.solo.whole a h0 i),fun i => hT.inside ?_⟩
  rw [hr.core B.good B.good' B.finish B.finish']; exact B.solo'.whole b (hr.zero.1 h0) i

/-- Below a fresh address all targets lie in P. -/
theorem Both.inside (hT : Tied P O w V w' V' a b) (ht : Touch w V w' V' a b) (e : S12.Address) :
    (∃ i ≤ e.length, (V (below' a (e.take i))).start = 0) → AllIn P w V w' V' (below' a e) (below' b e) := by
  induction e using List.reverseRecOn with
  | nil => rintro ⟨i,-,h⟩; rw [List.take_nil] at h; exact B.fresh (B.below [] a b hT ht).1 h
  | append_singleton e i ih =>
    rintro ⟨k,hk,h⟩
    have hb := (B.below (e ++ [i]) a b hT ht).1
    by_cases h0 : (V (below' a (e ++ [i]))).start = 0
    · exact B.fresh hb h0
    · obtain ⟨H,hr⟩ := B.read hb
      have h0' := fun x => h0 (hr.zero.2 x)
      have hk' : k ≤ e.length := by
        by_contra hn
        rw [List.take_of_length_le (by simp; omega)] at h
        exact h0 h
      rw [List.take_append_of_le_length hk'] at h
      have := ih ⟨k,hk',h⟩
      rw [below_snoc] at h0 h0'
      unfold AllIn
      rw [below_snoc, below_snoc, kid_caller B.good _ _ h0, kid_caller B.good' _ _ h0']
      exact this

/-- If no address on the way is fresh, the caller is the one of the entry. -/
theorem Both.same_caller (hT : Tied P O w V w' V' a b) (ht : Touch w V w' V' a b) (e : S12.Address) :
    (∀ i ≤ e.length, (V (below' a (e.take i))).start ≠ 0) → (V (below' a e)).caller = (V a).caller ∧ (V' (below' b e)).caller = (V' b).caller := by
  induction e using List.reverseRecOn with
  | nil => intro _; rw [below_nil, below_nil]; exact ⟨rfl,rfl⟩
  | append_singleton e i ih =>
    intro h
    have h1 := ih fun k hk => by have := h k (by simp; omega); rwa [List.take_append_of_le_length hk] at this
    have h0 := h (e ++ [i]).length le_rfl
    rw [List.take_length] at h0
    obtain ⟨H,hr⟩ := B.read (B.below (e ++ [i]) a b hT ht).1
    have h0' := fun x => h0 (hr.zero.2 x)
    rw [below_snoc] at h0 h0'
    rw [below_snoc, below_snoc, kid_caller B.good _ _ h0, kid_caller B.good' _ _ h0']
    exact h1

/-- **Labels of tied addresses.** -/
theorem Both.label (hT : Tied P O w V w' V' a b) (ht : Touch w V w' V' a b) {i j : ℕ} (hij : Rel (InP P w (V a).caller) (InP P w' (V' b).caller) i j) :
    (V a).label w.2.1 i = (V' b).label w'.2.1 j := by
  obtain ⟨H,hr⟩ := B.read hT
  obtain ⟨p,hp,-⟩ := node_shows B.good.tour a
  obtain ⟨q,hq,-⟩ := node_shows B.good'.tour b
  obtain ⟨-,-,h3,h4⟩ := hr.node B.good B.good' B.finish B.finish' B.near hT B.solo.dead B.solo'.dead hp hq
  exact label_same hr B.good B.good' B.finish B.finish' B.solo.kept B.solo'.kept hT.inside hp hq h3 h4 (B.sized a b hT ht p q hp hq).1 hij

/-- Nodes of tied addresses differ at most in the numbers of the targets. -/
theorem Both.node (hT : Tied P O w V w' V' a b) (ht : Touch w V w' V' a b) {p q : S12.PrimaryNode} (hp : nodeAt w.1.1 a = some p) (hq : nodeAt w'.1.1 b = some q)
    {s s' : ℕ → Option ℕ} (n : ℕ) : relabel s p.2.2.2.2.2.2.2.1 = relabel s' q.2.2.2.2.2.2.2.1 → relabelPairs s p.2.2.2.2.2.2.2.2 = relabelPairs s' q.2.2.2.2.2.2.2.2 →
      relabelNode s (n,p.2) = relabelNode s' (n,q.2) := by
  intro e1 e2
  obtain ⟨H,hr⟩ := B.read hT
  obtain ⟨h1,h2,h3,h4⟩ := hr.node B.good B.good' B.finish B.finish' B.near hT B.solo.dead B.solo'.dead hp hq
  obtain ⟨h5,h6⟩ := B.sized a b hT ht p q hp hq
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := p
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ := q
  obtain ⟨g1,g2⟩ := Prod.mk.inj h1
  have e7 : p7 = q7 := GMCTilings.CadlagPath.ext (funext fun t => by ext k; exact h3 k t)
  unfold relabelNode
  dsimp only at g1 g2 h2 h5 h6 e1 e2 ⊢
  rw [e1, e2, e7, h6]
  change p5 = q5 at h2
  change p4 = q4 at h5
  rw [g1, g2, h2, h5]

end Two
end CriticalFK.P2043
#print axioms CriticalFK.P2043.Both.node

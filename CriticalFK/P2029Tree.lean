import CriticalFK.P1899Rel
import CriticalFK.P2043Moved

/-! P2029, part 1: **the same addresses.** Two explorations w and w' in one frame which are `P2043.Both` in the window P. Every cell in P is a cell of w', but its address there need not be the same: addresses number the
children by size, and a cell above it may leave P. If all cells of w which leave P and meet C are known to be `Known` (same cell, same nodes up to areas, same children), then every address whose cell lies in P and meets C shows the
same node in both (`same_nodes`). No probability. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2029
open CriticalFK.I01
open P1552 P1553 P2043
open P598 (kid nodeAt signOf lifeOf sideOf sourceOf core)
open P1899 (noArea)

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits} {a b : S12.Address}

/-- Source number, labels and their order of two nodes. -/
def SameEnds (p q : S12.PrimaryNode) : Prop := p.1 = q.1 ∧ sourceOf p = sourceOf q ∧ p.2.2.2.2.2.2.2 = q.2.2.2.2.2.2.2

/-- An address with one cell and one node in both, and whose children have one cell and the same ends. -/
structure Seen (w w' : Full) (d : S12.Address) : Prop where
  cell : core .marks w.1.1 d = core .marks w'.1.1 d
  ends : ∀ p q, nodeAt w.1.1 d = some p → nodeAt w'.1.1 d = some q → SameEnds p q
  kids : ∀ j, core .marks w.1.1 (kid d j) = core .marks w'.1.1 (kid d j) ∧
    ∀ p q, nodeAt w.1.1 (kid d j) = some p → nodeAt w'.1.1 (kid d j) = some q → SameEnds p q

/-- The targets on the rim of the address a have the same numbers in both explorations. -/
def Ranked (P : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) (a : S12.Address) : Prop :=
  ∀ i, (aim w.2 (V a).caller i ∈ core .marks w.1.1 a ∨ aim w'.2 (V' a).caller i ∈ core .marks w.1.1 a) → Rel (InP P w (V a).caller) (InP P w' (V' a).caller) i i

variable (B : Both W P O w V w' V')
include B

/-- Tied addresses have one area. -/
theorem area_of {U : Window} (hPU : onSphere P ⊆ onSphere U) (M : Measured w V) (M' : Measured w' V') (hL : restrictField U w.2.1.1.2.1 = restrictField U w'.2.1.1.2.1)
    (hT : Tied P O w V w' V' a b) {p q : S12.PrimaryNode} (hp : nodeAt w.1.1 a = some p) (hq : nodeAt w'.1.1 b = some q) : p.2.2.2.2.2.1 = q.2.2.2.2.2.1 := by
  obtain ⟨H,hr⟩ := B.read hT
  obtain ⟨p₀,hp₀,hs⟩ := node_shows B.good.tour a
  obtain ⟨q₀,hq₀,hs'⟩ := node_shows B.good'.tour b
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  obtain rfl := Option.some.inj (hq₀.symm.trans hq)
  obtain ⟨⟨χ,c⟩,s,r⟩ := part_chart B.good.tour.1 M a
  obtain ⟨⟨χ',c'⟩,s',r'⟩ := part_chart B.good'.tour.1 M' b
  have k : core .marks w.1.1 a = closure ((K13.quantum w.2.1 (V a).caller).embed '' (V a).part) := (B.good.tour.2 a).2.1
  have k' : core .marks w'.1.1 b = closure ((K13.quantum w'.2.1 (V' b).caller).embed '' (V' b).part) := (B.good'.tour.2 b).2.1
  have e : (K13.quantum w.2.1 (V a).caller).embed '' (V a).part = (K13.quantum w'.2.1 (V' b).caller).embed '' (V' b).part :=
    r.eq r' (k.symm.trans ((hr.core B.good B.good' B.finish B.finish').trans k'))
  have hU : (K13.quantum w.2.1 (V a).caller).embed '' (V a).part ⊆ onSphere U := subset_closure.trans (k ▸ hT.inside.trans hPU)
  have C := (M.callers _ ⟨a,rfl⟩ (V a).goal).1
  have C' := (M'.callers _ ⟨b,rfl⟩ (V' b).goal).1
  rw [hs.area, hs'.area]
  exact area_same C.fits C'.fits C.chart.2.2 C'.chart.2.2 hL (M.disks _ ⟨a,rfl⟩) (M'.disks _ ⟨b,rfl⟩) c c' s s' e hU

/-- Equal labels: the targets on the rim have equal numbers. -/
theorem ranked_of (hT : Tied P O w V w' V' a a) (he : ∀ p q, nodeAt w.1.1 a = some p → nodeAt w'.1.1 a = some q → SameEnds p q) : Ranked P w V w' V' a := by
  obtain ⟨p,hp,hs⟩ := node_shows B.good.tour a
  obtain ⟨q,hq,hs'⟩ := node_shows B.good'.tour a
  obtain ⟨-,hM⟩ := B.matched hT hs hs'
  have e := (he p q hp hq).2.2
  have e1 : p.2.2.2.2.2.2.2.1 = q.2.2.2.2.2.2.2.1 := congrArg Prod.fst e
  obtain ⟨H,hr⟩ := B.read hT
  have hc := hr.core B.good B.good' B.finish B.finish'
  have r1 := rim_iff hs B.solo.kept
  have r2 := rim_iff hs' B.solo'.kept
  rw [← hc] at r2
  intro i hi
  have h1 : Rim p.2.2.2.2.2.2.2.1 i := hi.elim (r1 i).2 fun h => e1 ▸ (r2 i).2 h
  exact hM i i ⟨h1,e1 ▸ h1,by rw [e1]⟩

theorem ranked_kid (hR : Ranked P w V w' V' a) (i : ℕ) (hk : Tied P O w V w' V' (kid a i) (kid a i)) : Ranked P w V w' V' (kid a i) := by
  obtain ⟨H,hr⟩ := B.read hk
  by_cases h0 : (V (kid a i)).start = 0
  · obtain ⟨a1,a2⟩ := B.fresh hk h0
    obtain ⟨hE,-⟩ := lists hr.targets
    intro j _
    obtain ⟨l,hl⟩ := hE.right (a1 j)
    have := hl.eq a1 a2
    exact this ▸ hl
  · have h0' := fun x => h0 (hr.zero.2 x)
    intro j hj
    rw [kid_caller B.good _ _ h0, kid_caller B.good' _ _ h0'] at hj ⊢
    exact hR j (hj.imp (fun h => core_kid w a i h) fun h => core_kid w a i h)

/-- **The same node.** -/
theorem node_same (hT : Tied P O w V w' V' a a) (hR : Ranked P w V w' V' a) {p q : S12.PrimaryNode} (hp : nodeAt w.1.1 a = some p) (hq : nodeAt w'.1.1 a = some q)
    (h1 : sourceOf p = sourceOf q) (h2 : p.2.2.2.2.2.1 = q.2.2.2.2.2.1) : p = q := by
  obtain ⟨p₀,hp₀,hs⟩ := node_shows B.good.tour a
  obtain ⟨q₀,hq₀,hs'⟩ := node_shows B.good'.tour a
  obtain rfl := Option.some.inj (hp₀.symm.trans hp)
  obtain rfl := Option.some.inj (hq₀.symm.trans hq)
  obtain ⟨H,hr⟩ := B.read hT
  obtain ⟨n1,n2,n3,n4⟩ := hr.node B.good B.good' B.finish B.finish' B.near hT B.solo.dead B.solo'.dead hp hq
  have hc := hr.core B.good B.good' B.finish B.finish'
  have hl : ∀ i, (V a).label w.2.1 i = (V' a).label w'.2.1 i := fun i => by
    by_cases hi : aim w.2 (V a).caller i ∈ core .marks w.1.1 a ∨ aim w'.2 (V' a).caller i ∈ core .marks w.1.1 a
    · exact label_same hr B.good B.good' B.finish B.finish' B.solo.kept B.solo'.kept hT.inside hp hq n3 n4 h1 (hR i hi)
    · push Not at hi
      have l1 := fun x => hi.1 ((B.solo.kept a i).1 x)
      have l2 := fun x => hi.2 (hc ▸ (B.solo'.kept a i).1 x)
      rw [le_antisymm (label_le _ _ _).1 (not_lt.1 l1), le_antisymm (label_le _ _ _).1 (not_lt.1 l2)]
  have e8 : p₀.2.2.2.2.2.2.2.1 = q₀.2.2.2.2.2.2.2.1 := by funext i; rw [hs.labels, hs'.labels, hl]
  have e9 : p₀.2.2.2.2.2.2.2.2 = q₀.2.2.2.2.2.2.2.2 := by funext i; rw [hs.order, hs'.order, hl, hl]
  have e0 : p₀.1 = q₀.1 := hs.birth.trans hs'.birth.symm
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9⟩ := p₀
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9⟩ := q₀
  obtain ⟨g1,g2⟩ := Prod.mk.inj n1
  have e7 : p7 = q7 := GMCTilings.CadlagPath.ext (funext fun t => by ext k; exact n3 k t)
  dsimp only at g1 g2 h2 e8 e9 e0
  change p5 = q5 at n2
  change p4 = q4 at h1
  rw [e0, g1, g2, h1, n2, h2, e7, e8, e9]

/-- **The addresses near C whose cells lie in P are the same in both.** -/
theorem tied_all {C : Set Sph} (h0 : Seen w w' []) (h1 : Seen w w' [0])
    (hC : ∀ d, (core .marks w.1.1 d ∩ C).Nonempty → ¬core .marks w.1.1 d ⊆ onSphere P → Seen w w' d) :
    ∀ d, (core .marks w.1.1 d ∩ C).Nonempty → core .marks w.1.1 d ⊆ onSphere P → Tied P O w V w' V' d d ∧ Ranked P w V w' V' d ∧
      ∀ p q, nodeAt w.1.1 d = some p → nodeAt w'.1.1 d = some q → sourceOf p = sourceOf q := by
  have start : ∀ d, core .marks w.1.1 d = core .marks w'.1.1 d → (∀ p q, nodeAt w.1.1 d = some p → nodeAt w'.1.1 d = some q → SameEnds p q) →
      core .marks w.1.1 d ⊆ onSphere P → Tied P O w V w' V' d d ∧ Ranked P w V w' V' d ∧
      ∀ p q, nodeAt w.1.1 d = some p → nodeAt w'.1.1 d = some q → sourceOf p = sourceOf q := fun d e1 e2 hP => by
    obtain ⟨b,hb⟩ := exists_tied B.good B.good' B.finish B.near B.PO B.PW hP
    obtain ⟨H,hr⟩ := B.read hb
    have hT : Tied P O w V w' V' d d := by
      rwa [B.unique b d ((hr.core B.good B.good' B.finish B.finish').symm.trans e1)] at hb
    exact ⟨hT,ranked_of B hT e2,fun p q hp hq => (e2 p q hp hq).2.1⟩
  refine K13.address_cases _ (fun _ => start _ h0.cell h0.ends) (fun _ => start _ h1.cell h1.ends) fun d i ih hn hP => ?_
  change (core .marks w.1.1 (kid d i) ∩ C).Nonempty at hn
  change core .marks w.1.1 (kid d i) ⊆ onSphere P at hP
  have hn' := hn.mono (inter_subset_inter_left C (core_kid w d i))
  by_cases hd : core .marks w.1.1 d ⊆ onSphere P
  · obtain ⟨hT,hR,-⟩ := ih hn' hd
    obtain ⟨k1,k2⟩ := B.kid hT i
    exact ⟨k1,ranked_kid B hR i k1,fun p q hp hq => (B.sized _ _ k1 k2 p q hp hq).1⟩
  · obtain ⟨k1,k2⟩ := (hC d hn' hd).kids i
    exact start _ k1 k2 hP

/-- **Same cells and nodes.** -/
theorem same_nodes {U : Window} (hPU : onSphere P ⊆ onSphere U) (M : Measured w V) (M' : Measured w' V') (hL : restrictField U w.2.1.1.2.1 = restrictField U w'.2.1.1.2.1)
    {C : Set Sph} (h0 : Seen w w' []) (h1 : Seen w w' [0]) (hC : ∀ d, (core .marks w.1.1 d ∩ C).Nonempty → ¬core .marks w.1.1 d ⊆ onSphere P → Seen w w' d)
    {d : S12.Address} (hd : (core .marks w.1.1 d ∩ C).Nonempty) (hP : core .marks w.1.1 d ⊆ onSphere P) :
    core .marks w.1.1 d = core .marks w'.1.1 d ∧ nodeAt w.1.1 d = nodeAt w'.1.1 d := by
  obtain ⟨hT,hR,hS⟩ := tied_all B h0 h1 hC d hd hP
  obtain ⟨H,hr⟩ := B.read hT
  obtain ⟨p,hp,-⟩ := node_shows B.good.tour d
  obtain ⟨q,hq,-⟩ := node_shows B.good'.tour d
  refine ⟨hr.core B.good B.good' B.finish B.finish',?_⟩
  rw [hp, hq, node_same B hT hR hp hq (hS p q hp hq) (area_of B hPU M M' hL hT hp hq)]

end Two
end CriticalFK.P2029
#print axioms CriticalFK.P2029.same_nodes

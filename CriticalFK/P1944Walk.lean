import CriticalFK.P1944Slots

/-! P1944: **from birth to birth** (deterministic): the fresh child of a birth which reads a live node reads a node of the second generation, and if it is the inside
of a loop, the side of a wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854
open S10 (heightGap HalfNode AuxiliaryField sweepNode)
open P231 (swp)
open P214 (Live)

/-- What is used of the scene, for all births. -/
structure World (S : Scene) (τ : Tapes) : Prop where
  step : ChartStep
  good : Good S τ
  tree : WallTree S.field S.wall
  kids : ∀ A, BornAt S τ A → Kids (S.germ A.1) (τ A.1) A.2
  twin : ∀ (A : Adr) (D : Window) (k : ℤ) (T : Fld D), P227.Tame (chartAt S τ A) D → Read S τ A D k T →
    Twin (chartAt S τ A) (giftAt S τ A).field D k T
  root : ∀ b, ∃ s R, S11.comparisonWalls S.field S.wall = some R ∧ S10.WallParity false R ∧ ReadN S τ (b,[]) (swp S.field R s []) ∧
    K13.caller S.bare (rootOf S b) = S11.callerFrom K13.depth S.field S.wall S.wall s []
  shape : Shape S

variable {S : Scene} {τ : Tapes} {w : ℕ} {s : Side} {a : List ℕ} {W : S10.Wall}

theorem root_canon {r : ℕ} {J : AuxiliaryField} {R : S10.Wall} (h : S11.comparisonWalls J r = some R) (hp : S10.WallParity false R) (s : Side) :
    Canon J r r s [] R := ⟨h, hp, .inl rfl, rfl, ⟨0, rfl⟩⟩

theorem cut_neg {c : S05.PinchDisk S05.D} (hp : c.positive = true) : S44.cutConst 0 c < 0 ↔ c.side = true := by
  have h0 := S10.heightGap_pos
  unfold S44.cutConst
  rw [ite_eq_left hp]
  cases c.side
  · simp only [Bool.false_eq_true, ite_false, iff_false]; linarith
  · simp only [ite_true, iff_true]; linarith

/-- The sweep below a live node is the sweep of its field. -/
theorem below (H : WallTree S.field S.wall) (h : Canon S.field S.wall w s a W) (hl : Live (swp S.field W s a)) (s' : List ℕ) :
    sweepNode (swp S.field W s a).domain (swp S.field W s a).mean (swp S.field W s a).field s' = swp S.field W s (a ++ s') := by
  rw [P1864.swp_node hl, P214.sweepNode_eq_from, (H.live w s a W h).1 hl]

theorem canon_below (h : Canon S.field S.wall w s a W) {s' : List ℕ} (h2 : s'.length = 2) (hp : (swp S.field W s (a ++ s')).present = true) :
    Canon S.field S.wall w s (a ++ s') W := ⟨h.wall, h.parity, h.away, hp, by rw [List.length_append, h2]; exact h.even.add ⟨1, rfl⟩⟩

theorem field_below (hl : Live (swp S.field W s a)) (s' : List ℕ) : (swp S.field W s (a ++ s')).field =
    restrictField (swp S.field W s (a ++ s')).domain (swp S.field W s a).field := by
  rw [P1864.swp_node hl]; exact P214.from_field _ _ _ _ _

/-- The two generations: in the disk of the birth and below the node. -/
theorem twin_at (H : World S τ) {b : Bool} {B : List ℕ} (h : Canon S.field S.wall w s a W) (hR : ReadN S τ (b,B) (swp S.field W s a)) :
    Twin (chartAt S τ (b,B)) (giftAt S τ (b,B)).field (swp S.field W s a).domain (swp S.field W s a).mean (swp S.field W s a).field := by
  obtain ⟨k, hk⟩ := H.tree.int w s a W h
  have h1 : Read S τ (b,B) (swp S.field W s a).domain k (swp S.field W s a).field := hk ▸ hR
  rw [hk]
  exact H.twin _ _ k _ (H.tree.tame w s a W h _ hR.fits) h1

/-- The region of a cell of the disk of a birth. -/
theorem region_kid (H : World S τ) {b : Bool} {B r : List ℕ} {i : ℕ} {D : Window} {m : ℝ} {T : Fld D} (hR : Read S τ (b,B) D m T) {V : Window}
    (e : points V = rel (S.germ b) (τ b) B (r ++ [i]) '' Metric.ball 0 1) :
    pt ⁻¹' ((chartAt S τ (b,B)).embed '' points V) = region S τ (b,B ++ r ++ [i]) := by
  rw [e, hR.image (rel_maps (z := S.germ b) (τ := τ b) (r ++ [i]) fun t => H.good (b,B ++ t)).2, List.append_assoc, region_rel]

/-- **Down.** The fresh child reads the node s' of the second generation. -/
theorem kid_reads (H : World S τ) {b : Bool} {B r : List ℕ} {i : ℕ} {c : S05.PinchDisk S05.D} 
    (hl : Live (swp S.field W s a)) (hR : ReadN S τ (b,B) (swp S.field W s a)) (hf : Fresh (S.germ b) (τ b) B r i)
    (hc : piece (smpAt S τ (b,B ++ r)) i = some c) {s' : List ℕ}
    (e1 : points (swp S.field W s (a ++ s')).domain = region S τ (b,B ++ r ++ [i]))
    (e2 : (swp S.field W s (a ++ s')).mean = (swp S.field W s a).mean + S44.cutConst 0 c / heightGap) :
    ReadN S τ (b,B ++ r ++ [i]) (swp S.field W s (a ++ s')) := by
  have h1 := (read_fresh H.step H.good hR hf.1 hc e1).2
  unfold ReadN
  rw [e2, field_below hl]
  exact h1

/-- **The node of a fresh child**, before its name is changed. -/
theorem exists_kid (H : World S τ) {b : Bool} {B r : List ℕ} {i : ℕ} {c : S05.PinchDisk S05.D} (hB : BornAt S τ (b,B)) (h : Canon S.field S.wall w s a W)
    (hl : Live (swp S.field W s a)) (hR : ReadN S τ (b,B) (swp S.field W s a)) (hf : Fresh (S.germ b) (τ b) B r i)
    (hc : piece (smpAt S τ (b,B ++ r)) i = some c) : ∃ s' : List ℕ, s'.length = 2 ∧ Canon S.field S.wall w s (a ++ s') W ∧
      (swp S.field W s (a ++ s')).mean = (swp S.field W s a).mean + S44.cutConst 0 c / heightGap ∧
      ReadN S τ (b,B ++ r ++ [i]) (swp S.field W s (a ++ s')) := by
  obtain ⟨t, t1, t2, t3, t4⟩ := (H.kids _ hB).down r i c hf hc
  obtain ⟨s', q1, q2, q3, q4⟩ := (twin_at H h hR).down t t1 t2
  rw [below H.tree h hl] at q2 q3 q4
  have e1 := q3.trans (region_kid H hR t3)
  have hm : (sweepNode dWin 0 (gift (S.germ b) (τ b) B).field t).mean = S44.cutConst 0 c / heightGap :=
    (eq_div_iff S10.heightGap_pos.ne').2 t4
  have e2 := q4.trans (congrArg _ hm)
  exact ⟨s', q1, canon_below h q1 q2, e2, kid_reads H hl hR hf hc e1 e2⟩

/-- **The node of a birth, with its name**: live, and the wall itself for the inside of a loop. -/
structure NodeOf (S : Scene) (τ : Tapes) (A : Adr) (w : ℕ) (s : Side) (a : List ℕ) (W : S10.Wall) : Prop where
  canon : Canon S.field S.wall w s a W
  live : Live (swp S.field W s a)
  reads : ReadN S τ A (swp S.field W s a)
  plus : (giftAt S τ A).plus = true ↔ a = []

theorem kid_node (H : World S τ) {b : Bool} {B r : List ℕ} {i : ℕ} {c : S05.PinchDisk S05.D} (hB : BornAt S τ (b,B)) (h : NodeOf S τ (b,B) w s a W)
    (hf : Fresh (S.germ b) (τ b) B r i) (hc : piece (smpAt S τ (b,B ++ r)) i = some c) :
    ∃ x t e X, NodeOf S τ (b,B ++ r ++ [i]) x t e X ∧ (c.positive = true → (t = .left ↔ c.side = true)) := by
  obtain ⟨s', q1, q2, q3, q4⟩ := exists_kid H hB h.canon h.live h.reads hf hc
  have h0 := S10.heightGap_pos
  have hp : (giftAt S τ (b,B ++ r ++ [i])).plus = true ↔ c.positive = true := plus_iff (H.good (b,B ++ r)) hc
  have hne : a ++ s' ≠ [] := fun e => by
    have := congrArg List.length e
    rw [List.length_append, q1] at this
    simp at this
  cases hcp : c.positive
  · have hz : S44.cutConst 0 c = 0 := const_zero_iff.2 hcp
    rw [hz, zero_div, add_zero, (H.tree.live w s a W h.canon).1 h.live] at q3
    refine ⟨w, s, a ++ s', W, ⟨q2, (H.tree.live _ _ _ _ q2).2 q3, q4, ?_⟩, fun h => by cases h⟩
    rw [hp, hcp]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h hne⟩
  · have hz : S44.cutConst 0 c ≠ 0 := fun h => by rw [const_zero_iff.1 h] at hcp; cases hcp
    have hz' : S44.cutConst 0 c / heightGap ≠ 0 := div_ne_zero hz h0.ne'
    obtain ⟨x, t, X, g1, g2, g3⟩ := H.tree.term w s a W h.canon h.live s' q1 q2.present (by rw [q3]; simpa using hz')
    refine ⟨x, t, [], X, ⟨g1, (H.tree.live _ _ _ _ g1).2 rfl, q4.same g2, ?_⟩, fun _ => ?_⟩
    · rw [hp, hcp]; simp
    · rw [g3, q3, add_lt_iff_neg_left, div_neg_iff, ← cut_neg hcp]
      exact ⟨fun h => h.elim (fun h => absurd h0 (not_lt.2 h.2.le)) And.left, fun h => .inr ⟨h, h0⟩⟩

/-- **Every birth has its node.** -/
theorem birth_node (H : World S τ) (b : Bool) : ∀ B : List ℕ, BornAt S τ (b,B) → ∃ w s a W, NodeOf S τ (b,B) w s a W := by
  intro B
  induction h : B.length using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    intro hB
    rcases born_split (z := S.germ b) (τ := τ b) hB with rfl | ⟨B', r, i, rfl, hB', hf⟩
    · obtain ⟨s, R, h1, h2, h3, -⟩ := H.root b
      have hC := root_canon h1 h2 s
      exact ⟨S.wall, s, [], R, hC, (H.tree.live _ _ _ _ hC).2 rfl, h3, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · obtain ⟨w, s, a, W, hN⟩ := ih B'.length (by rw [← h]; simp only [List.length_append, List.length_singleton]; omega) B' rfl hB'
      obtain ⟨-, c, -, hc, -⟩ := exists_piece (H.good (b,B' ++ r)) i
      obtain ⟨x, t, e, X, h1, -⟩ := kid_node H hB' hN hf hc
      exact ⟨x, t, e, X, h1⟩

end CriticalFK.P1944

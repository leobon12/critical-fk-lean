import CriticalFK.P1862Descent
import CriticalFK.K13Roots
import CriticalFK.P209Loops
import CriticalFK.P202Nest

/-! P1862: the loops and signs which one tour shows (`exists_sign`, `sign_cases`, `side_inj`). Deterministic. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1862
open I01 P704 K13 P1832

variable {r : Tour}

theorem frontier_closure {T A B : Set Sph} (h : P209.TwoSides T A B) : frontier (closure A) = T := by
  have hB : interior (closure A) ⊆ A := by
    intro z hz
    have hd : ∀ w ∈ interior (closure A), w ∉ B := fun w hw hwB => by
      obtain ⟨u, hu, huA⟩ := mem_closure_iff.1 (interior_subset hw) B h.openB hwB
      exact disjoint_left.1 h.disj huA hu
    by_contra hA
    have hzT : z ∈ T := by
      by_contra hT
      have : z ∈ A ∪ B := by rw [h.union]; exact hT
      exact this.elim hA (hd z hz)
    obtain ⟨u, hu, huB⟩ := mem_closure_iff.1 (h.clB hzT) _ isOpen_interior hz
    exact hd u hu huB
  have hi : interior (closure A) = A := hB.antisymm (h.openA.subset_interior_iff.2 subset_closure)
  rw [frontier, closure_closure, hi, h.closureA, union_sdiff_left]
  exact sdiff_subset.antisymm fun x hx => ⟨hx, fun hA => h.disjA.le_bot ⟨hA, hx⟩⟩

theorem wall_two {W : S10.Wall} (hW : W.Valid) (b : Bool) : P209.TwoSides W.loop.trace (W.side (sideName b)) (W.side (sideName !b)) := by
  cases b
  · exact (P209.wall_sides hW).symm
  · exact P209.wall_sides hW

/-- n is a side of a loop off the central one. -/
def Off (r : Tour) (n : ℕ) : Prop := Met r.2.1 n ∧ (caller r.2.1 n).kind = 0 ∧ (S11.callerIndex n).1 ≠ r.2.1.1.2.2.1

/-- The central wall. -/
theorem exists_central (G : Good r) : ∃ W, S11.comparisonWalls r.2.1.1.1 r.2.1.1.2.2.1 = some W ∧ S10.WallParity false W ∧
    W.Valid ∧ W.loop.trace = central r := by
  obtain ⟨W, h1, h2, h3⟩ := G.shown.central
  exact ⟨W, h1, h2, G.walls.valid _ _ h1 h2, h3⟩

theorem central_conn (G : Good r) : IsConnected (central r) := by
  obtain ⟨W, -, -, hW, h⟩ := exists_central G
  rw [← h]; exact P202.trace_connected hW

/-- A caller of kind 0 is a side of its wall. -/
theorem caller_two (G : Good r) {n : ℕ} (hn : Met r.2.1 n) (hk : (caller r.2.1 n).kind = 0) :
    ∃ W, S11.comparisonWalls r.2.1.1.1 (S11.callerIndex n).1 = some W ∧ S10.WallParity false W ∧ W.Valid ∧
      region r n = W.side (sideName (caller r.2.1 n).interiorSide) ∧
      P209.TwoSides W.loop.trace (region r n) (W.side (sideName !(caller r.2.1 n).interiorSide)) := by
  obtain ⟨W, h1, h2, h3, -⟩ := G.walls.side n hn hk
  have hv := G.walls.valid _ _ h1 h2
  rw [← side_eq r.2.1] at h3
  exact ⟨W, h1, h2, hv, h3, by rw [h3]; exact wall_two hv _⟩

theorem off_inner (G : Good r) {n : ℕ} (hn : Off r n) : Inner r (region r n) := by
  obtain ⟨W, h1, h2, hv, h3, h4⟩ := caller_two G hn.1 hn.2.1
  obtain ⟨a, ha, hT⟩ := G.walls.loop _ _ h1 h2
  obtain ⟨-, -, -, -, h5⟩ := G.walls.side n hn.1 hn.2.1
  obtain ⟨W₀, g1, g2, -, g3⟩ := exists_central G
  have h6 : Disjoint W₀.loop.trace W.loop.trace := G.walls.apart _ _ _ _ g1 g2 h1 h2 hn.2.2.symm
  refine ⟨a, _, ha, by rw [hT]; exact h4, fun z hz => ?_⟩
  have h7 : z ∈ region r n ∪ W.side (sideName !(caller r.2.1 n).interiorSide) := by
    rw [h4.union]; exact fun h => disjoint_left.1 h6 (g3 ▸ hz) h
  exact h7.resolve_left (disjoint_left.1 (h5.resolve_left hn.2.2) hz)

theorem off_frontier (G : Good r) {n : ℕ} (hn : Off r n) : frontier (region r n) ≠ central r := by
  obtain ⟨a, B, -, h, hB⟩ := off_inner G hn
  rw [h.frontierA]
  obtain ⟨z, hz⟩ := (central_conn G).nonempty
  exact fun he => disjoint_left.1 h.symm.disjA (hB hz) (he ▸ hz)

/-- Two callers with the same loop, off the central one. -/
theorem side_inj (G : Good r) {n m : ℕ} (hn : Off r n) (hm : Off r m) (h : frontier (region r n) = frontier (region r m)) :
    (caller r.2.1 n).interiorSide = (caller r.2.1 m).interiorSide := by
  obtain ⟨W, h1, h2, hv, h3, h4⟩ := caller_two G hn.1 hn.2.1
  obtain ⟨W', g1, g2, -, g3, g4⟩ := caller_two G hm.1 hm.2.1
  rw [h4.frontierA, g4.frontierA] at h
  have hi := G.walls.one _ _ _ _ h1 h2 g1 g2 h
  rw [hi, g1] at h1
  obtain rfl := Option.some.inj h1
  by_contra hne
  have he : (caller r.2.1 m).interiorSide = !(caller r.2.1 n).interiorSide := by
    revert hne; cases (caller r.2.1 n).interiorSide <;> cases (caller r.2.1 m).interiorSide <;> simp
  rw [he] at g3
  obtain ⟨a, B, -, k, hB⟩ := off_inner G hn
  obtain ⟨a', B', -, k', hB'⟩ := off_inner G hm
  obtain ⟨z, hz⟩ := (central_conn G).nonempty
  have hT : a.val.trace = W'.loop.trace := by rw [← k.frontierA, h4.frontierA]
  have : z ∈ region r n ∪ region r m := by
    rw [g3, h4.union, ← hT]; exact disjoint_left.1 k.symm.disjA (hB hz)
  exact this.elim (fun h => disjoint_left.1 k.disj h (hB hz)) fun h => disjoint_left.1 k'.disj h (hB' hz)

/-! Roots. -/

/-- The two roots are the two sides of the central loop. -/
theorem root_two (G : Good r) (hR : ∀ b, IsRoot r.2.1 b (rootCaller r.2.1 b)) :
    P209.TwoSides (central r) (region r (rootCaller r.2.1 true)) (region r (rootCaller r.2.1 false)) := by
  obtain ⟨W, h1, h2, hv, h3⟩ := exists_central G
  obtain ⟨W₁, a1, a2, -, a3, -⟩ := caller_two G (hR true).1 (hR true).2.1
  obtain ⟨W₂, b1, b2, -, b3, -⟩ := caller_two G (hR false).1 (hR false).2.1
  rw [(hR true).2.2.1, h1] at a1
  rw [(hR false).2.2.1, h1] at b1
  obtain rfl := Option.some.inj a1
  obtain rfl := Option.some.inj b1
  rw [a3, b3, roots_opposite (hR true) (hR false), ← h3]
  exact wall_two hv _

/-- A side of the central loop is one of the roots, with the same bit. -/
theorem central_caller (G : Good r) (hR : ∀ b, IsRoot r.2.1 b (rootCaller r.2.1 b)) {n : ℕ} (hn : Met r.2.1 n)
    (hk : (caller r.2.1 n).kind = 0) (hi : (S11.callerIndex n).1 = r.2.1.1.2.2.1) :
    ∃ b, region r n = region r (rootCaller r.2.1 b) ∧ (caller r.2.1 n).interiorSide = (caller r.2.1 (rootCaller r.2.1 b)).interiorSide := by
  have key : ∀ b, (caller r.2.1 n).interiorSide = (caller r.2.1 (rootCaller r.2.1 b)).interiorSide →
      region r n = region r (rootCaller r.2.1 b) := fun b hb => by
    obtain ⟨W₁, a1, a2, -, a3, -⟩ := caller_two G (hR b).1 (hR b).2.1
    obtain ⟨W₂, b1, b2, -, b3, -⟩ := caller_two G hn hk
    rw [(hR b).2.2.1] at a1
    rw [hi, a1] at b1
    obtain rfl := Option.some.inj b1
    rw [a3, b3, hb]
  have ho := roots_opposite (hR true) (hR false)
  by_cases h : (caller r.2.1 n).interiorSide = (caller r.2.1 (rootCaller r.2.1 true)).interiorSide
  · exact ⟨true, key _ h, h⟩
  · have h' : (caller r.2.1 n).interiorSide = (caller r.2.1 (rootCaller r.2.1 false)).interiorSide := by
      rw [ho]; revert h; cases (caller r.2.1 n).interiorSide <;> cases (caller r.2.1 (rootCaller r.2.1 true)).interiorSide <;> simp
    exact ⟨false, key _ h', h'⟩

/-- A caller of kind 0 whose frontier is the central loop is a side of it. -/
theorem index_of_frontier (G : Good r) {n : ℕ} (hn : Met r.2.1 n) (hk : (caller r.2.1 n).kind = 0)
    (h : frontier (region r n) = central r) : (S11.callerIndex n).1 = r.2.1.1.2.2.1 := by
  by_contra hi
  exact off_frontier G ⟨hn, hk, hi⟩ h

section Tour
variable {V : S12.Address → Visit}

/-- The coin of the central loop. -/
def coin (r : Tour) : Bool := (caller r.2.1 (rootCaller r.2.1 true)).interiorSide

/-- The caller of a visit lies in one of the roots. -/
theorem caller_in (G : Good r) (hV : IsTour r.2 V) : ∀ a, ∃ b, region r (V a).caller ⊆ region r (rootCaller r.2.1 b) := by
  refine address_cases _ ⟨true, by rw [hV.blue.caller]⟩ ⟨false, by rw [hV.red.caller]⟩ fun a i ⟨b, h⟩ => ⟨b, ?_⟩
  obtain ⟨e, k, hs⟩ := kid_step hV a i
  have h1 := (hs.sub G (begun hV a)).trans (((begun hV a).reg_sub G).trans h)
  rcases hs.kind with ⟨h2, -⟩ | ⟨-, h2, -⟩
  · rcases hs.begun.2 with ⟨-, -, -, h3⟩ | ⟨h3, -⟩
    · rw [reg, h3] at h1; exact h1
    · rw [h2] at h3; exact absurd h3 (by simp)
  · rw [h2]; exact h

/-- Positive visits: the two roots with the coin, and sides of loops off the central one with their own bit. -/
theorem positive_cases (G : Good r) (hV : IsTour r.2 V) : ∀ a, (V a).positive = true →
    (reg r (V a) = region r (rootCaller r.2.1 true) ∨ reg r (V a) = region r (rootCaller r.2.1 false)) ∧ (V a).up = coin r ∨
      ∃ m, Off r m ∧ reg r (V a) = region r m ∧ (V a).up = (caller r.2.1 m).interiorSide := by
  refine address_cases _ (fun _ => Or.inl ⟨Or.inl (reg_enters hV.blue), hV.blue.up⟩) (fun _ => Or.inl ⟨Or.inr (reg_enters hV.red), hV.red.up⟩)
    fun a i _ hp => Or.inr ?_
  obtain ⟨e, he, hc⟩ := hV.children a i
  obtain ⟨k, hs⟩ := step (begun hV a) he hc
  obtain ⟨c, hk, hc⟩ := hc
  dsimp only at hc
  split_ifs at hc with h1 h2
  · obtain ⟨m, hm, hW⟩ := hc
    have hmk := hm.1.2.1.2 rfl
    refine ⟨m, ⟨hm.1.1, hmk, fun hi => ?_⟩, reg_enters hW, hW.up⟩
    obtain ⟨b, hb, -⟩ := central_caller G hV.roots hm.1.1 hmk hi
    obtain ⟨b', hb'⟩ := caller_in G hV a
    have h3 := (hs.sub G (begun hV a)).trans ((begun hV a).reg_sub G)
    rw [reg_enters hW, hb] at h3
    have hT := root_two G hV.roots
    have h4 : b = b' := by
      by_contra hne
      have h5 := h3.trans hb'
      cases b <;> cases b' <;> simp only [not_true_eq_false, reduceCtorEq, not_false_eq_true] at hne
      · obtain ⟨z, hz⟩ := hT.connB.nonempty; exact disjoint_left.1 hT.disj (h5 hz) hz
      · obtain ⟨z, hz⟩ := hT.connA.nonempty; exact disjoint_left.1 hT.disj hz (h5 hz)
    subst h4
    exact hs.ne G (begun hV a) (by rw [reg_enters hW, hb]; exact h3.antisymm hb')
  · rw [hc] at hp; exact absurd hp (by simp)
  · obtain ⟨m, hm, hW⟩ := hc
    rw [hW.positive] at hp; exact absurd hp (by simp)

end Tour

/-- The tour with its cells. -/
theorem exists_tour (G : Good r) : ∃ V, IsTour r.2 V ∧ (∀ a, ∃ p, nodeAt r.1 a = some p ∧ (V a).Shows r.2.1 a p) ∧
    ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a)) := by
  obtain ⟨V, hV, h⟩ := G.shown.tour
  exact ⟨V, hV, fun a => (h a).1, fun a => (h a).2⟩

theorem roots (G : Good r) : ∀ b, IsRoot r.2.1 b (rootCaller r.2.1 b) := (exists_tour G).choose_spec.1.roots

theorem coin_sign (G : Good r) : HasSign r.1 (coin r) (central r) := by
  obtain ⟨V, hV, hn, hs⟩ := exists_tour G
  obtain ⟨p, hp, hS⟩ := hn []
  refine ⟨[], p, hp, by rw [hS.sign, hV.blue.positive, hV.blue.up]; rfl, ?_⟩
  rw [(hs []).2, reg_enters hV.blue]
  exact frontier_closure (root_two G hV.roots)

/-- What a sign says. -/
theorem sign_cases (G : Good r) {s : Bool} {T : Set Sph} (h : HasSign r.1 s T) :
    (T = central r ∧ s = coin r) ∨ ∃ m, Off r m ∧ T = frontier (region r m) ∧ s = (caller r.2.1 m).interiorSide := by
  obtain ⟨V, hV, hn, hs⟩ := exists_tour G
  obtain ⟨a, p, hp, h1, h2⟩ := h
  obtain ⟨p', hp', hS⟩ := hn a
  obtain rfl := Option.some.inj (hp.symm.trans hp')
  obtain ⟨h3, h4⟩ := Prod.mk.inj (h1.symm.trans hS.sign)
  rw [(hs a).2] at h2
  rcases positive_cases G hV a h3.symm with ⟨h5, h6⟩ | ⟨m, hm, h5, h6⟩
  · refine Or.inl ⟨?_, h4.trans h6⟩
    rw [← h2]
    have hT := root_two G hV.roots
    rcases h5 with h5 | h5 <;> rw [h5]
    · exact frontier_closure hT
    · exact frontier_closure hT.symm
  · obtain ⟨b, B, -, hT, -⟩ := off_inner G hm
    exact Or.inr ⟨m, hm, by rw [← h2, h5, frontier_closure hT, hT.frontierA], h4.trans h6⟩

/-- **Every loop has a sign.** -/
theorem exists_sign (G : Good r) {a : ST3.NonconstantLoop} (ha : (loops r.1).multiplicity a ≠ 0) : ∃ s, HasSign r.1 s a.val.trace := by
  obtain ⟨V, hV, hn, hs⟩ := exists_tour G
  obtain ⟨n, W, h1, h2, h3⟩ := G.walls.wall a ha
  obtain ⟨W₀, g1, g2, -, g3⟩ := exists_central G
  have hv := G.walls.valid _ _ h1 h2
  by_cases hi : n = r.2.1.1.2.2.1
  · subst hi
    rw [g1] at h1
    obtain rfl := Option.some.inj h1
    exact ⟨_, by rw [h3, g3]; exact coin_sign G⟩
  have hd : Disjoint (central r) W.loop.trace := g3 ▸ G.walls.apart _ _ _ _ g1 g2 h1 h2 (Ne.symm hi)
  obtain ⟨I, B, hT, hB⟩ : ∃ I B, P209.TwoSides a.val.trace I B ∧ central r ⊆ B := by
    have hT := P209.wall_sides hv
    rw [h3]
    rcases hT.side_of (central_conn G).isPreconnected hd with h | h
    · exact ⟨_, _, hT.symm, h⟩
    · exact ⟨_, _, hT, h⟩
  have hI : Inner r I := ⟨a, B, ha, hT, hB⟩
  have hR := root_two G hV.roots
  obtain ⟨z, hz⟩ := (central_conn G).nonempty
  have hdI : Disjoint I (central r) := hT.disj.mono_right hB
  have hstart : ∃ a₀, I ⊆ reg r (V a₀) ∧ I ≠ reg r (V a₀) := by
    have hne : ∀ A A', P209.TwoSides (central r) A A' → I ≠ A := fun A A' hA he => by
      have h4 : a.val.trace = central r := by rw [← hT.frontierA, he, hA.frontierA]
      exact disjoint_left.1 hT.symm.disjA (hB hz) (h4 ▸ hz)
    rcases hR.side_of hT.connA.isPreconnected hdI with h | h
    · exact ⟨[], by rw [reg_enters hV.blue]; exact ⟨h, hne _ _ hR⟩⟩
    · exact ⟨[0], by rw [reg_enters hV.red]; exact ⟨h, hne _ _ hR.symm⟩⟩
  obtain ⟨a₀, h4, h5⟩ := hstart
  obtain ⟨b, m, z, -, hm, hk, hE, he⟩ := found G hV hs hI h4 h5
  obtain ⟨p, hp, hS⟩ := hn b
  refine ⟨_, b, p, hp, by rw [hS.sign, hE.positive, hE.up], ?_⟩
  rw [(hs b).2, reg_enters hE, he]
  exact frontier_closure hT

end CriticalFK.P1862

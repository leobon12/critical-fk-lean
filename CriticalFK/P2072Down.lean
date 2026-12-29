import CriticalFK.P2072Sub

/-! P2072, down in the tour. From a visited caller n' the tour goes down to every active return two steps below (`return_visited`), so all active callers
are visited (`live_visited`); and visited callers are active (`visited_live`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P2072
open S10 S11 P214 P223 P202 P227 P231 K13 P1832 P1862 P1901 P1864
open P1853 (baseOf)

variable {r : Tour} {V : S12.Address → Visit}

/-- A fresh caller which is entered at a jump which is not positive is not the side of a loop. -/
theorem kid_kind (hV : IsTour r.2 V) (a : S12.Address) (i : ℕ) : ∃ e k, Step r (V a) (V (kid a i)) e k ∧
    (¬ 0 < S07.sideJump (S07.branchPath (br (marks r (V a).caller) (height r (V a).caller) (filling r (V a).caller) (V a).goal)) e.2 e.1 →
      (V (kid a i)).fresh = true → (caller r.2.1 (V (kid a i)).caller).kind ≠ 0) := by
  obtain ⟨e, he, hc⟩ := hV.children a i
  obtain ⟨k, hk⟩ := step (begun hV a) he hc
  refine ⟨e, k, hk, fun hj hf => ?_⟩
  obtain ⟨c, -, h⟩ := hc
  dsimp only at h
  split_ifs at h with h1 h2
  · exact absurd h1 hj
  · rw [h] at hf; exact absurd hf (by simp)
  · obtain ⟨n, hn, hW⟩ := h
    rw [hW.caller]
    exact fun h0 => absurd (hn.1.2.1.1 h0) (by simp)

theorem fresh_reg (hV : IsTour r.2 V) {a : S12.Address} (h : (V a).fresh = true) : reg r (V a) = region r (V a).caller := by
  rcases (begun hV a).2 with ⟨-, -, -, h1⟩ | h1
  · rw [reg, h1]; rfl
  · rw [h1.1] at h; exact absurd h (by simp)

/-- Every visited caller has a visit which begins with the whole disk. -/
theorem fresh_visit (hV : IsTour r.2 V) : ∀ a, ∃ b, (V b).caller = (V a).caller ∧ (V b).fresh = true := by
  refine address_cases _ ⟨[], rfl, hV.blue.fresh⟩ ⟨[0], rfl, hV.red.fresh⟩ fun a i ⟨b, h1, h2⟩ => ?_
  obtain ⟨e, k, h⟩ := kid_step hV a i
  rcases h.kind with ⟨h3, -⟩ | ⟨-, h3, -⟩
  · exact ⟨_, rfl, h3⟩
  · exact ⟨b, h1.trans h3.symm, h2⟩

/-- **Visited callers are active.** -/
theorem visited_live (R : Room r) (hV : IsTour r.2 V) : ∀ a, Live (caller r.2.1 (V a).caller).node := by
  refine address_cases _ ?_ ?_ fun a i ih => ?_
  · rw [hV.blue.caller]; exact live_zero R.facts (hV.roots true).1 (hV.roots true).2.1
  · rw [hV.red.caller]; exact live_zero R.facts (hV.roots false).1 (hV.roots false).2.1
  obtain ⟨e, k, h, -⟩ := kid_kind hV a i
  rcases h.kind with ⟨h1, h2⟩ | ⟨-, h2, -⟩
  · by_cases hj : 0 < S07.sideJump (S07.branchPath (br (marks r (V a).caller) (height r (V a).caller) (filling r (V a).caller) (V a).goal)) e.2 e.1
    · obtain ⟨n, z, hn, hk, hE⟩ := h2 hj
      rw [hE.caller]; exact live_zero R.facts hn hk
    · obtain ⟨b, hb⟩ := caller_in R.good hV a
      exact active_piece R.good R.facts R.tame (begun hV a).1 h.begun.1 hb h.piece hj ((fresh_reg hV h1).symm.trans h.place)
  · rw [h2]; exact ih

/-- **From n' down to a fresh piece around the return n.** -/
theorem down (R : Room r) (hV : IsTour r.2 V)
    (hs : ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a)))
    {n n' i j : ℕ} (hn' : Met r.2.1 n') (hn : Met r.2.1 n) (B : Below (caller r.2.1 n').node (caller r.2.1 n).node i j)
    (hv : ∃ a, (V a).caller = n') :
    ∃ b, Met r.2.1 (V b).caller ∧ (caller r.2.1 (V b).caller).kind ≠ 0 ∧ region r n ⊆ region r (V b).caller ∧
      region r (V b).caller ⊆ region r n' ∧ region r (V b).caller ≠ region r n' := by
  have G := R.good
  by_contra hno
  have hsub : region r n ⊆ region r n' := region_mono R.facts R.tame hn hn' B.sub
  have key : ∀ a, (V a).caller = n' ∧ region r n ⊆ reg r (V a) → ∃ l, ((V (kid a l)).caller = n' ∧ region r n ⊆ reg r (V (kid a l))) ∧
      (V (kid a l)).fresh = false := by
    rintro a ⟨h1, h2⟩
    obtain ⟨l, x, hx, hx'⟩ := meets_kid G hV hs (region_open R.facts hn) (region_conn r n).nonempty h2
    obtain ⟨e, k, h, hk⟩ := kid_kind hV a l
    have hP := h.piece
    have hp := h.place
    have hne := h.ne G (begun hV a)
    have hle := (h.sub G (begun hV a)).trans ((begun hV a).reg_sub G)
    have hkd := h.kind
    rw [h1] at hP hp hk hne hle hkd
    obtain ⟨h3, h4⟩ := kept R hn' hn B hP ⟨x, hx, by rw [← hp]; exact hx'⟩
    rw [← hp] at h3
    refine ⟨l, ?_⟩
    rcases hkd with ⟨h5, -⟩ | ⟨h5, h6, -⟩
    · have h7 := fresh_reg hV h5
      rw [h7] at h3 hne hle
      exact absurd ⟨_, h.begun.1, hk h4 h5, h3, hle, hne⟩ hno
    · exact ⟨⟨h6, h3⟩, h5⟩
  obtain ⟨a, ha⟩ := hv
  obtain ⟨a₀, h0, h0'⟩ := fresh_visit hV a
  rw [ha] at h0
  choose! nx hnx hfr using key
  let A : ℕ → S12.Address := fun l => Nat.rec a₀ (fun _ a => kid a (nx a)) l
  have hA : ∀ l, (V (A l)).caller = n' ∧ region r n ⊆ reg r (V (A l)) := fun l => by
    induction l with
    | zero => exact ⟨h0, by show _ ⊆ reg r (V a₀); rw [fresh_reg hV h0', h0]; exact hsub⟩
    | succ l ih => exact hnx _ ih
  have hold : ∀ l, (V (A (l + 1))).fresh = false := fun l => hfr _ (hA l)
  have hst : ∀ l, ∃ e k, Step r (V (A l)) (V (A (l + 1))) e k := fun l => kid_step hV (A l) (nx (A l))
  choose e k hek using hst
  have hkind := fun l => (hek l).kind.resolve_left fun h => by rw [hold l] at h; exact absurd h.1 (by simp)
  obtain ⟨l, hl⟩ := G.chain n' hn' (fun l => (V (A l)).goal) e k (fun l => by
      have h1 := hkind l
      have h2 := (hek l).piece
      have h3 := (hek (l + 1)).later.2
      rw [h1.2.2.1] at h3
      rw [(hA l).1] at h1 h2
      exact ⟨h2, h1.2.2.2.1, h3, h1.2.2.2.2.1, h1.2.2.2.2.2⟩)
    ((quantum r.2.1 n').embed ⁻¹' region r n ∩ Metric.ball 0 1)
    (((region_open R.facts hn).preimage (quantum r.2.1 n').continuous_embed).inter Metric.isOpen_ball) (by
      obtain ⟨z, hz⟩ := (region_conn r n).nonempty
      obtain ⟨w, hw, rfl⟩ := hsub hz
      exact ⟨w, hz, hw⟩)
  refine hl fun w hw => ?_
  have h4 := (hA (l + 1)).2 hw.1
  have hp := (hek l).piece
  rw [(hek l).place, (hA l).1] at h4
  rw [(hA l).1] at hp
  obtain ⟨y, hy, hy'⟩ := h4
  have : y = w := inj G hn' (((G.pieces _ hn').sub _ _ _ hp).1 hy) hw.2 hy'
  exact this ▸ hy

/-- The wall of a caller lies off the central one, or is the central one. -/
theorem root_off {m : ℕ} {t : Side} {a : List ℕ} {W C : S10.Wall}
    (h : CallerAt K13.depth (signs r) ((baseOf r.2).roots 0) m t a W) (hC : comparisonWalls (signs r) ((baseOf r.2).roots 0) = some C) :
    W = C ∨ Disjoint C.loop.trace (W.side t) := by
  rcases h.root with h0 | h0
  · subst h0; exact Or.inl (Option.some.inj (h.wall.symm.trans hC))
  · refine Or.inr ?_
    have : wallTrace (comparisonWalls (signs r)) ((baseOf r.2).roots 0) = C.loop.trace := by simp only [wallTrace, hC]
    rwa [this] at h0

/-- **An active return two steps below a visited caller is visited.** -/
theorem return_visited (R : Room r) (hV : IsTour r.2 V)
    (hs : ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a)))
    {n n' m : ℕ} {t : Side} {a : List ℕ} {i j : ℕ} {W : S10.Wall} (hn' : Met r.2.1 n') (hn : Met r.2.1 n) (ea : Even a.length)
    (h' : CallerAt K13.depth (signs r) ((baseOf r.2).roots 0) m t a W)
    (e' : caller r.2.1 n' = callerFrom K13.depth (signs r) ((baseOf r.2).roots 0) m t a)
    (e : caller r.2.1 n = callerFrom K13.depth (signs r) ((baseOf r.2).roots 0) m t (a ++ [i, j]))
    (hl : Live (caller r.2.1 n).node) (hv : ∃ a, (V a).caller = n') : ∃ a, (V a).caller = n := by
  have hW := P231.occurs_of R.facts.fair h'.wall h'.parity
  have d' : (caller r.2.1 n').node = swp (signs r) W t a := by rw [e', P231.caller_node h'.wall]
  have d : (caller r.2.1 n).node = swp (signs r) W t (a ++ [i, j]) := by rw [e, P231.caller_node h'.wall]
  have e1 : swp (signs r) W t (a ++ [i, j]) = nextHalf (baseMean W t) (swp (signs r) W t (a ++ [i])) j := by
    rw [← swp_snoc]; congr 1; simp
  have hl2 := hl
  rw [d, e1] at hl2
  have l1 := (child_flags hl2.1).1
  have l0 : Live (swp (signs r) W t a) := by
    have h := l1.1
    rw [swp_snoc] at h; exact (child_flags h).1
  have m0 := (live_mean R.facts.fair hW t a l0).1 ea
  have m2 := (live_mean R.facts.fair hW t _ (d ▸ hl)).1 (by simpa [parity_simps] using ea)
  have B : Below (caller r.2.1 n').node (caller r.2.1 n).node i j := by
    refine ⟨by rw [d']; exact l0, ?_, ?_, ?_, by rw [d, d', m0, m2], hl⟩
    · rw [d', m0, ← swp_snoc]; exact l1
    · rw [d', m0, ← swp_snoc]; exact (fine_facts R.facts.fair hW t).2.1 _ l1
    · rw [d, d', m0, ← swp_snoc]; exact e1
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := down R hV hs hn' hn B hv
  refine ⟨b, ?_⟩
  have hlb := visited_live R hV b
  obtain ⟨t₂, b₂, X, hX, eX⟩ := R.facts.own _ h1
  have oX := P231.occurs_of R.facts.fair hX.wall hX.parity
  have dX : (caller r.2.1 (V b).caller).node = swp (signs r) X t₂ b₂ := by rw [eX, P231.caller_node hX.wall]
  have kX : (if b₂ = [] then (0 : Fin 3) else if Even b₂.length then 2 else 1) ≠ 0 := by rw [← P231.caller_kind, ← eX]; exact h2
  have kX1 : (if b₂ = [] then (0 : Fin 3) else if Even b₂.length then 2 else 1) ≠ 1 := by rw [← P231.caller_kind, ← eX]; exact h1.2
  have hb0 : b₂ ≠ [] := fun h => kX (by rw [ite_eq_left h])
  have eb : Even b₂.length := by
    by_contra h; exact kX1 (by rw [ite_eq_right hb0, ite_eq_right h])
  obtain ⟨C, c1, c2⟩ := rooted R.good
  have oC := P231.occurs_of R.facts.fair c1 c2
  have hd : points (caller r.2.1 (V b).caller).node.domain ⊆ points (caller r.2.1 n).node.domain := by
    have a1 := dom_mono R.facts hn h1 h3
    have a2 := dom_mono R.facts h1 hn' h4
    have a3 : points (caller r.2.1 (V b).caller).node.domain ≠ points (caller r.2.1 n').node.domain := fun h =>
      h5 (h4.antisymm (region_mono R.facts R.tame hn' h1 h.ge))
    rw [dX, d] at a1
    rw [dX, d'] at a2 a3
    rw [dX, d]
    exact nest_addr R.facts.fair hW oX oC (root_off h' c1) (root_off hX c1) (d ▸ hl.1) (dX ▸ hlb.1) ea eb a1 a2 a3
  refine number R.good R.facts h1 hn ((region_mono R.facts R.tame h1 hn hd).antisymm h3) ?_
  rw [eX, e, P231.caller_kind, P231.caller_kind, ite_eq_right hb0, ite_eq_left eb, ite_eq_right (by simp), ite_eq_left (by simpa [parity_simps] using ea)]

/-- The sides of loops are visited (`P1862.found`). -/
theorem zero_visited (R : Room r) (hV : IsTour r.2 V)
    (hs : ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a)))
    {n : ℕ} (hn : Met r.2.1 n) (hk : (caller r.2.1 n).kind = 0) : ∃ a, (V a).caller = n := by
  have G := R.good
  have hR := root_two G hV.roots
  by_cases hi : (callerIndex n).1 = r.2.1.1.2.2.1
  · obtain ⟨b, hb, -⟩ := central_caller G hV.roots hn hk hi
    have h := number G R.facts hn (hV.roots b).1 hb (hk.trans (hV.roots b).2.1.symm)
    cases b
    · exact ⟨[0], hV.red.caller.trans h.symm⟩
    · exact ⟨[], hV.blue.caller.trans h.symm⟩
  · have hI := off_inner G ⟨hn, hk, hi⟩
    obtain ⟨a, B, -, hT, hB⟩ := id hI
    obtain ⟨z, hz⟩ := (central_conn G).nonempty
    have hdI : Disjoint (region r n) (central r) := hT.disj.mono_right hB
    have hstart : ∃ a₀, region r n ⊆ reg r (V a₀) ∧ region r n ≠ reg r (V a₀) := by
      have hne : ∀ A A', P209.TwoSides (central r) A A' → region r n ≠ A := fun A A' hA he => by
        have h4 : a.val.trace = central r := by rw [← hT.frontierA, he, hA.frontierA]
        exact disjoint_left.1 hT.symm.disjA (hB hz) (h4 ▸ hz)
      rcases hR.side_of hT.connA.isPreconnected hdI with h | h
      · exact ⟨[], by rw [reg_enters hV.blue]; exact ⟨h, hne _ _ hR⟩⟩
      · exact ⟨[0], by rw [reg_enters hV.red]; exact ⟨h, hne _ _ hR.symm⟩⟩
    obtain ⟨a₀, h4, h5⟩ := hstart
    obtain ⟨b, m, z, -, hm, hk', hE, he⟩ := found G hV hs hI h4 h5
    exact ⟨b, hE.caller.trans (number G R.facts hm hn he (hk'.trans hk.symm))⟩

/-- **All active callers are visited.** Induction on the address of the caller. -/
theorem live_visited (R : Room r) (hV : IsTour r.2 V)
    (hs : ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a))) (m : ℕ) (t : Side) (W : S10.Wall) :
    ∀ (l : ℕ) (a : List ℕ), a.length = 2 * l → CallerAt K13.depth (signs r) ((baseOf r.2).roots 0) m t a W → ∀ n, Met r.2.1 n →
      caller r.2.1 n = callerFrom K13.depth (signs r) ((baseOf r.2).roots 0) m t a → Live (caller r.2.1 n).node → ∃ a, (V a).caller = n := by
  intro l
  induction l with
  | zero =>
    intro a ha _ n hn e _
    refine zero_visited R hV hs hn ?_
    rw [e, P231.caller_kind, ite_eq_left (List.length_eq_zero_iff.1 (by omega))]
  | succ l ih =>
    intro a ha hC n hn e hl
    obtain ⟨b, i, j, rfl⟩ : ∃ b i j, a = b ++ [i, j] := by
      rcases List.eq_nil_or_concat a with h | ⟨c, j, h⟩
      · subst h; simp at ha
      · rcases List.eq_nil_or_concat c with h' | ⟨b, i, h'⟩
        · subst h' h; simp at ha; omega
        · subst h' h; exact ⟨b, i, j, by simp⟩
    have hb : b.length = 2 * l := by simp at ha; omega
    have eb : Even b.length := ⟨l, by omega⟩
    have hd : (caller r.2.1 n).node = swp (signs r) W t (b ++ [i, j]) := by rw [e, P231.caller_node hC.wall]
    have hp := hl.1
    rw [hd, swp_append] at hp
    have lb := (fold_child hp).1
    have hC' : CallerAt K13.depth (signs r) ((baseOf r.2).roots 0) m t b W :=
      ⟨hC.wall, hC.parity, hC.root, by rw [P231.caller_node hC.wall]; exact lb.1⟩
    obtain ⟨n', h1, h2⟩ := P1896.slot_of (d := K13.depth) (b := baseOf r.2) (s := 0) R.facts.fair (rooted R.good)
      ⟨m, t, b, W, hC'.wall, hC'.parity, hC'.root, rfl, hC'.present⟩
    have h2' : caller r.2.1 n' = callerFrom K13.depth (signs r) ((baseOf r.2).roots 0) m t b := h2
    have hn' : Met r.2.1 n' := ⟨h1, by
      rw [h2', P231.caller_kind]; split_ifs <;> decide⟩
    have hl' : Live (caller r.2.1 n').node := by rw [h2', P231.caller_node hC'.wall]; exact lb
    exact return_visited R hV hs hn' hn eb hC' h2' e hl (ih b hb hC' n' hn' h2' hl')

/-- **The callers which the tour visits are the active ones.** -/
theorem visited_iff (R : Room r) (hV : IsTour r.2 V)
    (hs : ∀ a, core r.1 a = closure (reg r (V a)) ∧ frame r.1.2.1.1.1 '' placed r.1 a = closure (reg r (V a))) (n : ℕ) :
    (∃ a, (V a).caller = n) ↔ Met r.2.1 n ∧ (caller r.2.1 n).node.active = true := by
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨(begun hV a).1, (visited_live R hV a).2⟩
  · rintro ⟨hn, hl⟩
    obtain ⟨t, a, W, hC, e⟩ := R.facts.own n hn
    have hk := hn.2
    rw [e, P231.caller_kind] at hk
    have ha : Even a.length := by
      by_contra h
      have h0 : a ≠ [] := fun h0 => h (by rw [h0]; simp)
      exact hk (by rw [ite_eq_right h0, ite_eq_right h])
    obtain ⟨l, h⟩ := ha
    exact live_visited R hV hs _ t W l a (by omega) hC n hn e ⟨hn.1.1.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2, hl⟩

end CriticalFK.P2072
#print axioms CriticalFK.P2072.visited_iff

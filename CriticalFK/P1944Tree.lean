import CriticalFK.P1944Defs

/-! P1944: the tree of addresses: the birth of a rim is a prefix of the address and a birth itself; addresses on the rim of one birth;
pieces of a good step; relative maps. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854
open S10 (heightGap)

variable {z : Germ} {τ : Tape}

theorem snoc_birth (a : List ℕ) (i : ℕ) : (gift z τ (a ++ [i])).rim.birth = (gift z τ a).rim.birth ∨ (gift z τ (a ++ [i])).rim.birth = a ++ [i] := by
  rw [gift_snoc]; exact child_birth ..

/-- The birth is a prefix, and it is a birth. -/
theorem birth_prefix (a : List ℕ) : ∃ r, a = (gift z τ a).rim.birth ++ r ∧ Born z τ (gift z τ a).rim.birth := by
  induction a using List.reverseRecOn with
  | nil => exact ⟨[], rfl, born_nil z τ⟩
  | append_singleton a i ih =>
    rcases snoc_birth (z := z) (τ := τ) a i with h | h
    · obtain ⟨r, h1, h2⟩ := ih
      rw [h]
      exact ⟨r ++ [i], by rw [← List.append_assoc, ← h1], h2⟩
    · rw [h]
      exact ⟨[], by rw [List.append_nil], h⟩

/-- Addresses between a birth and an address on its rim lie on its rim. -/
theorem family_prefix {B : List ℕ} : ∀ {r s : List ℕ}, (gift z τ (B ++ (r ++ s))).rim.birth = B → (gift z τ (B ++ r)).rim.birth = B := by
  intro r s
  induction s using List.reverseRecOn with
  | nil => intro h; rwa [List.append_nil] at h
  | append_singleton s i ih =>
    intro h
    rw [← List.append_assoc, ← List.append_assoc] at h
    rcases snoc_birth (z := z) (τ := τ) (B ++ r ++ s) i with e | e
    · rw [h] at e
      exact ih (by rw [← List.append_assoc]; exact e.symm)
    · rw [h] at e
      have := congrArg List.length e
      simp only [List.length_append, List.length_singleton] at this
      omega

/-- Every birth but the root is a fresh child below another birth. -/
theorem born_split {a : List ℕ} (h : Born z τ a) : a = [] ∨ ∃ B r i, a = B ++ r ++ [i] ∧ Born z τ B ∧ Fresh z τ B r i := by
  rcases List.eq_nil_or_concat a with h0 | ⟨b, i, h0⟩
  · exact .inl h0
  · obtain rfl : a = b ++ [i] := by simpa using h0
    obtain ⟨r, h1, h2⟩ := birth_prefix (z := z) (τ := τ) b
    set B := (gift z τ b).rim.birth with hB
    refine .inr ⟨B, r, i, by rw [← h1], h2, ?_, ?_⟩
    · rw [← h1, ← hB]
    · rw [← h1]; exact h

/-! ### Relative maps -/

theorem rel_nil (B : List ℕ) : rel z τ B [] = id := rfl
theorem rel_snoc (B r : List ℕ) (i : ℕ) : rel z τ B (r ++ [i]) =
    rel z τ B r ∘ (P650.step (smp z τ (B ++ r))).map (S48.bySize (P650.path (smp z τ (B ++ r))) i) := by
  unfold rel
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  show relRev z τ B r.reverse ∘ _ = _
  rw [List.reverse_reverse]

theorem view_rel (B r : List ℕ) : (gift z τ (B ++ r)).view = (gift z τ B).view ∘ rel z τ B r := by
  induction r using List.reverseRecOn with
  | nil => rw [List.append_nil]; rfl
  | append_singleton r i ih =>
    rw [← List.append_assoc, gift_snoc, rel_snoc]
    show (gift z τ (B ++ r)).view ∘ _ = _
    rw [ih, Function.comp_assoc]

/-! ### Pieces of a good step -/

section
variable {w : P650.Smp} (h : StepFacts w)
include h

theorem matched : S07.MatchedJumps (P650.br w) := h.step.2.2.2.2.2.2.1

/-- The piece number i, its jump and its size. -/
theorem exists_piece (i : ℕ) : ∃ (j : ℝ≥0 × S07.Side) (c : S05.PinchDisk S05.D),
    S07.jumpEnumeration (P650.path w) (S48.bySize (P650.path w) i) = some j ∧ piece w i = some c ∧
    c.side = S07.toBool j.2 ∧ c.perimeter = |S07.sideJump (P650.path w) j.2 j.1| ∧
    (c.positive = true ↔ 0 < S07.sideJump (P650.path w) j.2 j.1) ∧
    S07.jumpSize (P650.path w) (S48.bySize (P650.path w) i) = c.perimeter ∧ S07.IsJump (P650.path w) j := by
  obtain ⟨j, hj, -⟩ := h.sizes i
  have hs : (P650.pc w (S48.bySize (P650.path w) i)).isSome :=
    h.step.2.2.2.2.2.2.2.2.1 _ (show (S07.jumpEnumeration (P650.path w) _).isSome by rw [hj]; rfl)
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  have hc' := hc
  unfold P650.pc at hc'
  rw [hj] at hc'
  change S07.jumpComponent (P650.br w) j.1 j.2 = some c at hc'
  unfold S07.jumpComponent at hc'
  split_ifs at hc' with h1
  obtain ⟨c₁, e1, e2, e3⟩ := Nat.find_spec h1
  obtain rfl : c₁ = c := Option.some.inj (e1.symm.trans hc')
  obtain ⟨a, a1, a2, a3, a4⟩ := (matched h).1 _ _ hc'
  have ha : a = j.2 := by
    have := a1.trans e3
    revert this
    cases a <;> cases j.2 <;> simp [S07.toBool]
  subst ha
  rw [e2] at a2 a3 a4
  refine ⟨j, c₁, hj, hc, e3, a3, a4, ?_, a2⟩
  unfold S07.jumpSize
  rw [hj]
  exact a3.symm

/-- Two pieces do not meet. -/
theorem piece_disj {i k : ℕ} (hik : i ≠ k) : Disjoint ((P650.step w).map (S48.bySize (P650.path w) i) '' Metric.ball 0 1)
    ((P650.step w).map (S48.bySize (P650.path w) k) '' Metric.ball 0 1) := by
  obtain ⟨-, c, -, hc, -⟩ := exists_piece h i
  obtain ⟨-, c', -, hc', -⟩ := exists_piece h k
  refine h.step.2.2.2.2.2.2.2.2.2.2.1 _ _ (fun e => hik ?_) (Option.isSome_iff_exists.2 ⟨_, hc⟩) (Option.isSome_iff_exists.2 ⟨_, hc'⟩)
  obtain ⟨j, j1, j2, -⟩ := h.sizes i
  obtain ⟨l, l1, l2, -⟩ := h.sizes k
  rw [e, l1] at j1
  obtain rfl := Option.some.inj j1
  rw [j2] at l2
  exact_mod_cast l2

theorem piece_map {i : ℕ} : ContinuousOn (P650.cht w (S48.bySize (P650.path w) i)) (Metric.closedBall 0 1) ∧
    MoT.Conf (P650.cht w (S48.bySize (P650.path w) i)) dWin dWin := by
  obtain ⟨-, c, -, hc, -⟩ := exists_piece h i
  exact ⟨(h.fits _ c hc).1.cont, (h.fits _ c hc).1.conf⟩

theorem step_eq {i : ℕ} {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) 1) :
    (P650.step w).map (S48.bySize (P650.path w) i) x = P650.cht w (S48.bySize (P650.path w) i) x := P650.step_map (piece_map h).1 hx

/-- The closed disk of a piece lies in the closed disk. -/
theorem step_closed {i : ℕ} {x : ℂ} (hx : x ∈ Metric.closedBall (0 : ℂ) 1) :
    (P650.step w).map (S48.bySize (P650.path w) i) x ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [step_eq h hx]
  obtain ⟨h1, h2⟩ := piece_map h (i := i)
  have e : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  have hm : MapsTo (P650.cht w (S48.bySize (P650.path w) i)) (Metric.ball 0 1) (Metric.ball 0 1) := by
    have := h2.maps; rwa [P189.points_disk] at this
  have := (hm.closure_of_continuousOn (by rwa [e]))
  rw [e] at this
  exact this hx

theorem step_open {i : ℕ} : (P650.step w).map (S48.bySize (P650.path w) i) '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
  rintro _ ⟨x, hx, rfl⟩
  rw [step_eq h (Metric.ball_subset_closedBall hx)]
  have := (piece_map h (i := i)).2.maps
  rw [P189.points_disk] at this
  exact this hx

end

/-- A child which keeps the rim belongs to a negative jump: its constant is 0. -/
theorem keep_const {a : List ℕ} {i : ℕ} (h : StepFacts (smp z τ a)) (hb : (gift z τ (a ++ [i])).rim.birth = (gift z τ a).rim.birth)
    {c : S05.PinchDisk S05.D} (hc : piece (smp z τ a) i = some c) : S44.cutConst 0 c = 0 := by
  obtain ⟨j, c₁, h1, h2, -, -, h3, -, -⟩ := exists_piece h i
  obtain rfl : c₁ = c := Option.some.inj (h2.symm.trans hc)
  have hn : ¬ c₁.positive = true := by
    rw [h3]
    intro hp
    rw [gift_snoc] at hb
    have e : ((gift z τ a).child (smp z τ a) i (a ++ [i])).rim = S48.Rim.whole (a ++ [i]) := by
      show (gift z τ a).rim.child _ _ _ = _
      unfold S48.Rim.child
      rw [h1]; dsimp only; rw [ite_eq_left hp]
    rw [e] at hb
    have := birth_len z τ a
    rw [← hb] at this
    change (a ++ [i]).length ≤ _ at this
    simp at this
  unfold S44.cutConst
  rw [ite_eq_right hn]

/-- The sign bit of a child. -/
theorem plus_iff {a : List ℕ} {i : ℕ} (h : StepFacts (smp z τ a)) {c : S05.PinchDisk S05.D} (hc : piece (smp z τ a) i = some c) :
    (gift z τ (a ++ [i])).plus = true ↔ c.positive = true := by
  obtain ⟨j, c₁, h1, h2, -, -, h3, -, -⟩ := exists_piece h i
  obtain rfl : c₁ = c := Option.some.inj (h2.symm.trans hc)
  rw [h3, gift_snoc]
  show decide (S07.positiveJump (P650.path (smp z τ a)) _) = true ↔ _
  rw [decide_eq_true_iff]
  unfold S07.positiveJump
  rw [h1]
  exact ⟨fun ⟨l, e, hl⟩ => by rwa [Option.some.inj e], fun hl => ⟨j, rfl, hl⟩⟩

theorem const_zero_iff {c : S05.PinchDisk S05.D} : S44.cutConst 0 c = 0 ↔ c.positive = false := by
  have h0 := S10.heightGap_pos
  unfold S44.cutConst
  split_ifs with h1 h2
  · exact ⟨fun h => by linarith, fun h => by rw [h] at h1; cases h1⟩
  · exact ⟨fun h => by linarith, fun h => by rw [h] at h1; cases h1⟩
  · exact ⟨fun _ => by simpa using h1, fun _ => rfl⟩

/-- `rel` maps the closed disk into itself, and the open one too. -/
theorem rel_maps {B : List ℕ} : ∀ (r : List ℕ), (∀ s, StepFacts (smp z τ (B ++ s))) →
    (∀ x ∈ Metric.closedBall (0 : ℂ) 1, rel z τ B r x ∈ Metric.closedBall (0 : ℂ) 1) ∧ rel z τ B r '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
  intro r h
  induction r using List.reverseRecOn with
  | nil => exact ⟨fun x hx => hx, by rw [rel_nil, image_id]⟩
  | append_singleton r i ih =>
    rw [rel_snoc]
    refine ⟨fun x hx => ih.1 _ (step_closed (h r) hx), ?_⟩
    rw [image_comp]
    exact (image_mono (step_open (h r))).trans ih.2

end CriticalFK.P1944

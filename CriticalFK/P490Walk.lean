import CriticalFK.P490Escape

/-! P490: walks along one frontier, and the tips of consecutive frontiers. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P490
open ST1 S03 I01 S48 P84 S08 F14

variable {D : Filling} {J : JoinedDisk D.1 D.2} {l : List (Piece D)} {G : Cap J → ℂ} {z : ℂ} {r ε : ℝ}
  {b : SideLengths} {w : List F14.Step} {c : ℕ → SideLengths} {E : ℕ → Piece D}

/-- The frontier vertex of an occurrence. -/
def fr (J : JoinedDisk D.1 D.2) (w : List F14.Step) (c : ℕ → SideLengths) (E : ℕ → Piece D) (i : ℕ) (o : Occurrence) : Cap J :=
  if h : ∃ x, Fr J w c E i o x then h.choose else redPoint J

theorem Front.fr_eq {i : ℕ} {o : Occurrence} {x : Cap J} (h : Fr J w c E i o x) : fr J w c E i o = x := by
  have h1 : ∃ x, Fr J w c E i o x := ⟨x, h⟩
  unfold fr; rw [dite_eq_left h1]
  exact h1.choose_spec.2.2.unique h.2.2

variable (hJ : J.Exact) (hT : Track D (wholePiece D) b w l c E)
include hT

theorem fr_spec {i : ℕ} (hi : i ≤ w.length) {o : Occurrence} (ho : o.height ≤ (c i).get o.side) :
    Fr J w c E i o (fr J w c E i o) := by
  obtain ⟨a, ha⟩ := bd_exists (E i).filling.2 (by rw [hT.per i hi]; unfold SideLengths.perimeter; omega) (occSlot (c i) o)
  have h1 : Fr J w c E i o (origin J ((E i).dart a)) := ⟨hi, ho, a, ha, rfl⟩
  rw [h1.fr_eq]; exact h1

include hJ

theorem fr_keep {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) {o : Occurrence}
    (ho : ∀ k, i ≤ k → k ≤ j → o.height ≤ (c k).get o.side) : fr J w c E i o = fr J w c E j o :=
  (hT.keep (Sub.whole D) (whole_turn hJ hT) hij hj ho (fr_spec hT (hij.trans hj) (ho i le_rfl hij))).fr_eq.symm

theorem fr_side {i : ℕ} (hi : i ≤ w.length) {o : Occurrence} (ho : o.height ≤ (c i).get o.side) :
    fr J w c E i o ∈ capSide J := by
  obtain ⟨-, -, a, -, h⟩ := fr_spec (J := J) hT hi ho
  rw [← h]
  refine cells_side hJ (wholePiece D) (mem_iUnion.2 ⟨(E i).dart a, origin_cell hJ _⟩)

variable (hS : FreeSmall J l G ε)
include hS

/-- Consecutive slots of one survivor. -/
theorem slot_step {i : ℕ} (hi : i ≤ w.length) {o o' : Occurrence} (ho : o.height ≤ (c i).get o.side)
    (ho' : o'.height ≤ (c i).get o'.side) (hs : (occSlot (c i) o + 1) % (c i).perimeter = occSlot (c i) o' % (c i).perimeter)
    (hz : dist (G (fr J w c E i o)) z < r) : JoinedIn (W J G z (r + 2 * ε)) (fr J w c E i o) (fr J w c E i o') := by
  obtain ⟨-, -, a, ha, h1⟩ := fr_spec (J := J) hT hi ho
  have h2 := (fr_spec (J := J) hT hi ho').2.2
  obtain ⟨h3, h4⟩ := hT.cuts (Sub.whole D) (whole_turn hJ hT) hi
  have h5 : At (E i).filling (origin J ∘ (E i).dart) (occSlot (c i) o') (origin J (diskFlip D.2 ((E i).dart a))) := by
    refine At.mod (m := occSlot (c i) o + 1) ⟨_, bd_next _ ha, ?_⟩ (by rw [hT.per i hi]; exact hs)
    rw [h4.next]; exact congrArg (origin J) (h3.flip a)
  rw [h2.unique h5]
  rw [← h1] at hz ⊢
  exact base_near hJ hS (fun h6 => Slot.uncrossed ⟨_, ha⟩ ((h3.cross a).2 h6))
    ((hT.slots (Sub.whole D) (whole_turn hJ hT) (fun _ h => h) hi).1 a ⟨_, ha⟩) hz

/-- Along one side of a frontier. -/
theorem side_walk {i : ℕ} (hi : i ≤ w.length) {a : Side} {m m' : ℕ} (hm : m ≤ m') (hm' : m' ≤ (c i).get a)
    (hz : ∀ k, m ≤ k → k ≤ m' → dist (G (fr J w c E i ⟨a, k⟩)) z < r) (hε : 0 < ε) :
    JoinedIn (W J G z (r + 2 * ε)) (fr J w c E i ⟨a, m⟩) (fr J w c E i ⟨a, m'⟩) := by
  induction m', hm using Nat.le_induction with
  | base => exact JoinedIn.refl ⟨fr_side hJ hT hi hm', by linarith [hz m le_rfl le_rfl]⟩
  | succ m' hm ih =>
    refine (ih (by omega) fun k h1 h2 => hz k h1 (by omega)).trans ?_
    have hp : (c i).perimeter = (c i).left + (c i).right + 2 := rfl
    cases a
    · simp only [SideLengths.get] at hm'
      refine (slot_step hJ hT hS hi (o := ⟨.left, m'+1⟩) (o' := ⟨.left, m'⟩) hm' (show m' ≤ (c i).left by omega) ?_
        (hz _ (by omega) le_rfl)).symm
      simp only [occSlot]; congr 1; omega
    · simp only [SideLengths.get] at hm'
      refine slot_step hJ hT hS hi (o := ⟨.right, m'⟩) (o' := ⟨.right, m'+1⟩) (show m' ≤ (c i).right by omega) hm' ?_
        (hz _ hm (by omega))
      simp only [occSlot, Nat.mod_mod, Nat.mod_add_mod]; congr 1

/-- The two tips. -/
theorem tip_step {i : ℕ} (hi : i ≤ w.length) (hz : dist (G (fr J w c E i ⟨.right, (c i).right⟩)) z < r) :
    JoinedIn (W J G z (r + 2 * ε)) (fr J w c E i ⟨.right, (c i).right⟩) (fr J w c E i ⟨.left, (c i).left⟩) := by
  have hp : (c i).perimeter = (c i).left + (c i).right + 2 := rfl
  refine slot_step hJ hT hS hi (o := ⟨.right, (c i).right⟩) (o' := ⟨.left, (c i).left⟩) le_rfl le_rfl ?_ hz
  simp only [occSlot]
  rw [show (c i).left + 2 + (c i).right = (c i).perimeter by omega, Nat.mod_self, show (c i).left + 1 - (c i).left = 0 + 1 by omega]

/-- The two vertices at the target. -/
theorem bottom_step {i : ℕ} (hi : i ≤ w.length) (hz : dist (G (fr J w c E i ⟨.left, 0⟩)) z < r) :
    JoinedIn (W J G z (r + 2 * ε)) (fr J w c E i ⟨.left, 0⟩) (fr J w c E i ⟨.right, 0⟩) :=
  slot_step hJ hT hS hi (o := ⟨.left, 0⟩) (o' := ⟨.right, 0⟩) (Nat.zero_le _) (Nat.zero_le _)
    (by simp only [occSlot, Nat.mod_mod]; congr 1) hz

/-- The tips of consecutive frontiers. -/
theorem tips_walk {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length)
    (hz : ∀ k, i ≤ k → k ≤ j → ∀ a, dist (G (fr J w c E k ⟨a, (c k).get a⟩)) z < r) (_ : 0 < ε) (a a' : Side) :
    JoinedIn (W J G z (r + 2 * ε)) (fr J w c E i ⟨a, (c i).get a⟩) (fr J w c E j ⟨a', (c j).get a'⟩) := by
  have key : ∀ k, i ≤ k → k ≤ j → ∀ a a', JoinedIn (W J G z (r + 2 * ε)) (fr J w c E k ⟨a, (c k).get a⟩)
      (fr J w c E k ⟨a', (c k).get a'⟩) := by
    intro k h1 h2 a a'
    have h3 := tip_step hJ hT hS (h2.trans hj) (hz k h1 h2 .right)
    cases a <;> cases a'
    · exact JoinedIn.refl h3.target_mem
    · exact h3.symm
    · exact h3
    · exact JoinedIn.refl h3.source_mem
  induction j, hij using Nat.le_induction generalizing a' with
  | base => exact key i le_rfl le_rfl a a'
  | succ j hij ih =>
    obtain ⟨C, E', -, -, h1, -⟩ := hT.step j hj
    have h2 : (c (j+1)).get w[j].side.other = (c j).get w[j].side.other := by
      have := P165.step_get h1 w[j].side.other
      rw [ite_eq_right (P165.other_ne _).symm] at this
      simpa using this
    have h3 := ih (by omega) (fun k h1 h2 => hz k h1 (by omega)) w[j].side.other (fun k h1 h2 => key k h1 (by omega))
    refine h3.trans ?_
    have h4 : fr J w c E j ⟨w[j].side.other, (c j).get w[j].side.other⟩ =
        fr J w c E (j+1) ⟨w[j].side.other, (c (j+1)).get w[j].side.other⟩ := by
      rw [h2]
      refine fr_keep hJ hT (Nat.le_succ j) hj fun k h5 h6 => ?_
      rcases Nat.lt_or_ge j k with h7 | h7
      · obtain rfl : k = j + 1 := by omega
        exact h2.ge
      · obtain rfl : k = j := by omega
        exact le_rfl
    rw [h4]; exact key (j+1) (by omega) le_rfl _ _

end CriticalFK.P490

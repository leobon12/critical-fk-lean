import CriticalFK.P1963Wall
import CriticalFK.P231CallersOf
import CriticalFK.P1945Cell
import CriticalFK.K13Roots
import CriticalFK.P220GraphBridge

/-! P1963, part 8 (no measures): **what a good signed field shows in two charts** (`reads_of`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S11 P223 P1942 P705
open ST3 (Loop)

/-- **A good field with the central loop l.1, whose side l.2 is blue.** -/
structure Seen (Lf : LiftFamily) (l : Loop × Bool) (J : AuxiliaryField) : Prop where
  good : GoodJ J
  lift : LiftGood Lf J
  wall : ∃ W, Occurs (walls false J) W ∧ W.loop = l.1 ∧ Zero4 (W.datum (sideOf W l.2))

variable {Lf : LiftFamily} {l : Loop × Bool} {J : AuxiliaryField}

/-- The central wall and its number. -/
theorem central_of (h : GoodJ J) {W : S10.Wall} (hW : Occurs (walls false J) W) : comparisonWalls J (central J W.loop) = some W := by
  obtain ⟨n, hn⟩ := hW
  have hne : {n | n % 2 = 1 ∧ ∃ V, comparisonWalls J n = some V ∧ V.loop = W.loop}.Nonempty :=
    ⟨2 * n + 1, by omega, W, (P220.comparisonWalls_odd J n).trans hn, rfl⟩
  obtain ⟨h1, V, h2, h3⟩ := Nat.sInf_mem hne
  change comparisonWalls J (central J W.loop) = some V at h2
  have h4 : walls false J (central J W.loop / 2) = some V := by
    have h1 : central J W.loop % 2 = 1 := h1
    simpa [comparisonWalls, h1] using h2
  have h5 := (h.valid false).2.1 _ _ _ _ h4 hn h3
  rw [h5, hn] at h4
  rw [h2, ← h4]

/-- **The caller on a side of the central wall has a slot, and its number names this side.** -/
theorem slot_of (h : GoodJ J) (hL : LiftGood Lf J) {n : ℕ} {W : S10.Wall} (hW : comparisonWalls J n = some W) (hp : WallParity false W)
    (e : SphereClosureMap) (t : Side) :
    let σ : K13.Slice := K13.withBase (J,0,n,fun _ => ⟨(0,0,0),e⟩)
    ∃ k, K13.present σ k ∧ callerIndex k = (n,decide (t = .left),[]) := by
  intro σ
  have hC : CallerAt K13.depth ((K13.alone σ).1.scalar 0) ((K13.alone σ).1.roots 0) n t [] W := ⟨hW, hp, .inl rfl, rfl⟩
  obtain ⟨k, h1, h2⟩ := P231.exists_slot hC
  refine ⟨k, h1, ?_⟩
  have h3 := (cand_own (d := K13.depth) (r := n) (n := (callerIndex k).1) (s := if (callerIndex k).2.1 then Side.left else Side.right)
    (a := (callerIndex k).2.2) h hL).1 h1.1
  have h4 : (K13.caller σ k).kind = 0 := h2.2.2.1.symm
  have h5 := K13.kind_zero h4
  have h6 : (K13.caller σ k).interiorSide = decide (t = .left) := h2.2.2.2.symm
  rw [K13.side_eq] at h6
  have h7 : (if (callerIndex k).2.1 then Side.left else Side.right) = t := by rw [h6]; cases t <;> rfl
  obtain ⟨V, hV⟩ := Option.ne_none_iff_exists'.1 h3.1
  have eV : cwall J (callerIndex k).1 = V := by simp [cwall, selectedWall, hV]
  have pV : WallParity false V := eV ▸ h3.2.1
  have h8 : sideWindow W t = sideWindow V t := by
    have a := h2.1
    change (callerFrom K13.depth J n n t []).node.domain = (callerFrom K13.depth J n (callerIndex k).1 _ (callerIndex k).2.2).node.domain at a
    rw [h5, h7] at a
    have b1 : (callerFrom K13.depth J n n t []).node.domain = sideWindow (selectedWall (comparisonWalls J) n) t := rfl
    have b2 : (callerFrom K13.depth J n (callerIndex k).1 t []).node.domain = sideWindow (selectedWall (comparisonWalls J) (callerIndex k).1) t := rfl
    rw [b1, b2] at a
    simpa [selectedWall, hW, hV] using a
  obtain ⟨w1, m1⟩ := comparison_parity h.valid hW hp
  obtain ⟨w2, m2⟩ := comparison_parity h.valid hV pV
  have hS := h.valid false
  have hl : W.loop = V.loop := by
    by_contra hne
    exact trace_meet (P202.valid_of hS ⟨_, w1⟩) (P202.valid_of hS ⟨_, w2⟩) (h.ok W ⟨_, w1⟩).1 h8 (P202.disj_of hS ⟨_, w1⟩ ⟨_, w2⟩ hne)
  have h9 := hS.2.1 _ _ _ _ w1 w2 hl
  exact Prod.ext (by show (callerIndex k).1 = n; omega) (Prod.ext h6 h5)

theorem zero4_int' {x : ℝ} : Zero4 x ↔ ∃ k : ℤ, x / heightGap = 4 * k := by
  have h0 : heightGap ≠ 0 := S10.heightGap_pos.ne'
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, by field_simp⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [← hk]; field_simp⟩

/-- Exactly one side is blue. -/
theorem zero4_opp {W : S10.Wall} (hp : WallParity false W) (s : Side) : Zero4 (W.datum s.opp) ↔ ¬Zero4 (W.datum s) := by
  obtain ⟨a, ha⟩ := datum_even hp s
  obtain ⟨a', ha'⟩ := datum_even hp s.opp
  have h0 : heightGap ≠ 0 := S10.heightGap_pos.ne'
  have hd : W.datum s.opp = W.datum s + 2 * heightGap ∨ W.datum s.opp = W.datum s - 2 * heightGap := by
    cases s
    · left; simp [Wall.datum, sideHeight, Side.opp, Side.sign]; ring
    · right; simp [Wall.datum, sideHeight, Side.opp, Side.sign]; ring
  have hz : a' = a + 1 ∨ a' = a - 1 := by
    rw [ha, ha'] at hd
    rcases hd with hd | hd
    · left
      have : ((a' : ℤ) : ℝ) = ((a + 1 : ℤ) : ℝ) := by
        refine mul_right_cancel₀ h0 ?_
        push_cast at hd ⊢; linarith
      exact Int.cast_injective this
    · right
      have : ((a' : ℤ) : ℝ) = ((a - 1 : ℤ) : ℝ) := by
        refine mul_right_cancel₀ h0 ?_
        push_cast at hd ⊢; linarith
      exact Int.cast_injective this
  rw [ha, ha', zero4_int, zero4_int]
  omega

theorem blue_iff {W : S10.Wall} (hp : WallParity false W) {c : Bool} (h : Zero4 (W.datum (sideOf W c))) (b : Bool) :
    Zero4 (W.datum (sideOf W (xor c b))) ↔ b = false := by
  have k := zero4_opp hp (sideOf W false)
  rw [← sideOf_opp] at k
  cases b
  · rw [Bool.xor_false]; exact iff_of_true h rfl
  · refine iff_of_false (fun h2 => ?_) (by simp)
    rw [Bool.xor_true] at h2
    cases c
    · exact k.1 h2 h
    · exact k.1 h h2

theorem one_blue {W : S10.Wall} (hp : WallParity false W) (s : Side) : Zero4 (W.datum s) ∨ Zero4 (W.datum s.opp) := by
  rw [zero4_opp hp]; exact em _

/-- **The two root callers.** -/
theorem roots_of (h : GoodJ J) (hL : LiftGood Lf J) {W : S10.Wall} (hW : Occurs (walls false J) W) {c : Bool} (hb : Zero4 (W.datum (sideOf W c)))
    (e : SphereClosureMap) (b : Bool) :
    K13.IsRoot (sliceOf J W.loop e) (!b) (rootAt J W.loop e b) ∧
      callerIndex (rootAt J W.loop e b) = (central J W.loop,decide (sideOf W (xor c b) = .left),[]) := by
  have hc := central_of h hW
  have hp := ((h.valid false).1 W hW).2.1
  have mean : ∀ k t, callerIndex k = (central J W.loop,decide (t = .left),[]) → (K13.caller (sliceOf J W.loop e) k).node.mean = W.datum t / heightGap := by
    intro k t hk
    change (callerFrom K13.depth J _ (callerIndex k).1 (if (callerIndex k).2.1 then Side.left else Side.right) (callerIndex k).2.2).node.mean = _
    rw [hk]
    have b1 : (callerFrom K13.depth J (central J W.loop) (central J W.loop) (if decide (t = .left) then Side.left else Side.right) []).node.mean =
      (selectedWall (comparisonWalls J) (central J W.loop)).datum (if decide (t = .left) then Side.left else Side.right) / heightGap := rfl
    refine b1.trans ?_
    rw [show selectedWall (comparisonWalls J) (central J W.loop) = W by simp [selectedWall, hc]]
    cases t <;> rfl
  have hne : {n | K13.IsRoot (sliceOf J W.loop e) (!b) n}.Nonempty := by
    obtain ⟨k, k1, k2⟩ := slot_of h hL hc hp e (sideOf W (xor c b))
    have k3 : (K13.caller (sliceOf J W.loop e) k).kind = 0 := by
      change (callerFrom K13.depth J _ (callerIndex k).1 _ (callerIndex k).2.2).kind = 0
      rw [k2]; rfl
    refine ⟨k, ⟨k1, by rw [k3]; decide⟩, k3, by rw [k2]; rfl, ?_⟩
    rw [mean k _ k2, ← zero4_int', blue_iff hp hb]
    cases b <;> simp
  have hr : K13.IsRoot (sliceOf J W.loop e) (!b) (rootAt J W.loop e b) := Nat.sInf_mem hne
  refine ⟨hr, ?_⟩
  obtain ⟨-, r1, r2, r3⟩ := hr
  set k := rootAt J W.loop e b
  obtain ⟨b', hb'⟩ : ∃ b' : Bool, (callerIndex k).2.1 = decide (sideOf W (xor c b') = .left) := by
    have h1 := sideOf_opp W
    by_cases hB : (callerIndex k).2.1 = decide (sideOf W false = .left)
    · exact ⟨c, by rw [Bool.xor_self]; exact hB⟩
    · refine ⟨!c, ?_⟩
      rw [Bool.xor_not_self, h1]
      revert hB
      generalize (callerIndex k).2.1 = B
      generalize sideOf W false = s
      cases B <;> cases s <;> simp [Side.opp]
  have ek : callerIndex k = (central J W.loop,decide (sideOf W (xor c b') = .left),[]) := Prod.ext r2 (Prod.ext hb' (K13.kind_zero r1))
  rw [mean k _ ek, ← zero4_int', blue_iff hp hb] at r3
  have : b' = b := by revert r3; cases b <;> cases b' <;> simp
  rw [ek, this]

end CriticalFK.P1963

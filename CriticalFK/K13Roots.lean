import CriticalFK.K13Defs
import CriticalFK.S44StatementsField

/-! K13, test (B): the two roots have opposite interior sides and the same direction bit. So one orientation bit for both roots, as the older text
`P598.Follows` asks for it, does not exist. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13

theorem kind_zero {σ : Slice} {n : ℕ} (h : (caller σ n).kind = 0) : (S11.callerIndex n).2.2 = [] := by
  by_contra ha
  have h1 : (caller σ n).kind = if (S11.callerIndex n).2.2 = [] then 0 else if Even (S11.callerIndex n).2.2.length then 2 else 1 := rfl
  rw [h1] at h
  split_ifs at h <;> simp_all

theorem side_eq (σ : Slice) (n : ℕ) : (caller σ n).interiorSide = (S11.callerIndex n).2.1 := by
  have h1 : (caller σ n).interiorSide = decide ((if (S11.callerIndex n).2.1 then Side.left else Side.right) = Side.left) := rfl
  rw [h1]
  cases (S11.callerIndex n).2.1 <;> simp

/-- The two sides of the central wall: opposite interior sides. -/
theorem roots_opposite {σ : Slice} {n m : ℕ} (hn : IsRoot σ true n) (hm : IsRoot σ false m) :
    (caller σ m).interiorSide = !(caller σ n).interiorSide := by
  obtain ⟨-,h1,h2,h3⟩ := hn
  obtain ⟨-,g1,g2,g3⟩ := hm
  by_contra hne
  have he : (S11.callerIndex m).2.1 = (S11.callerIndex n).2.1 := by
    rw [side_eq, side_eq] at hne
    revert hne
    cases (S11.callerIndex m).2.1 <;> cases (S11.callerIndex n).2.1 <;> simp
  have hi : S11.callerIndex m = S11.callerIndex n :=
    Prod.ext (g2.trans h2.symm) (Prod.ext he ((kind_zero g1).trans (kind_zero h1).symm))
  have hc : caller σ m = caller σ n := by
    change S11.callerFrom depth _ _ _ _ _ = S11.callerFrom depth _ _ _ _ _
    rw [hi]
  rw [hc] at g3
  exact absurd (g3.1 (h3.2 rfl)) (by decide)

/-- **The roots of a tour show one bit, their interior sides are opposite**; no single bit o gives `up = xor o interiorSide` for both. -/
theorem no_common_bit {D : Data} {V : S12.Address → Visit} (h : IsTour D V) :
    (V []).up = (V [0]).up ∧ ¬∃ o : Bool, (V []).up = xor o (caller D.1 (V []).caller).interiorSide ∧
      (V [0]).up = xor o (caller D.1 (V [0]).caller).interiorSide := by
  have h1 : (V []).up = (V [0]).up := h.blue.up.trans h.red.up.symm
  refine ⟨h1,?_⟩
  rintro ⟨o,h2,h3⟩
  rw [h.blue.caller] at h2
  rw [h.red.caller, roots_opposite (h.roots true) (h.roots false), ← h1, h2] at h3
  revert h3
  cases o <;> cases (caller D.1 (rootCaller D.1 true)).interiorSide <;> simp

/-- **One rule for the direction bit**. The inside of a loop has the constant which the branch gives to a positive child
(`S44.cutConst`, `S07.LabelRule`), counted from the constant on the other side of the wall, exactly if the child lies on the side `interiorSide`, where true is the
right side (`S07.toBool`, `S48.FanSpace.rightward`). So `up = interiorSide` in `Child` agrees with the direction bit of the fans, for blue and red disks alike. -/
theorem side_rule (σ : Slice) (n : ℕ) (hk : (caller σ n).kind = 0) (ch : S05.PinchDisk S05.D) (hp : ch.positive = true) :
    (caller σ n).node.mean * S10.heightGap =
      S44.cutConst ((S10.selectedWall (S11.comparisonWalls σ.1.1) (S11.callerIndex n).1).datum
        (if (S11.callerIndex n).2.1 then Side.right else Side.left)) ch ↔ ch.side = (caller σ n).interiorSide := by
  have hg : S10.heightGap ≠ 0 := by unfold S10.heightGap; positivity
  have hg' : 0 < S10.heightGap := by unfold S10.heightGap; positivity
  have h1 : (caller σ n).node.mean = (S10.selectedWall (S11.comparisonWalls σ.1.1) (S11.callerIndex n).1).datum
      (if (S11.callerIndex n).2.1 then Side.left else Side.right) / S10.heightGap := by
    have h2 : (caller σ n).address = [] := kind_zero hk
    unfold S11.UnroutedCaller.node
    rw [h2]; rfl
  rw [h1, div_mul_cancel₀ _ hg, side_eq]
  unfold S44.cutConst S10.Wall.datum S10.sideHeight
  rw [ite_eq_left hp]
  cases (S11.callerIndex n).2.1 <;> cases ch.side <;> simp [Side.sign] <;> linarith

end CriticalFK.K13
#print axioms CriticalFK.K13.no_common_bit
#print axioms CriticalFK.K13.side_rule

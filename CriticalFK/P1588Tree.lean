import CriticalFK.P1589Final
import CriticalFK.P1291Local

/-! P1588: the tree of a fresh entry. The mode changes sign and direction of the root node; every other node is the node of the
fresh caller with the unchanged tape: the loop of the anchor of the cap has no crossed dart inside of the disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1588
open I01 S03 S08 S48 P656 P659
open P564 (entryTape)
open P1589 (Good tree_same fresh_rel cap_injective cap_direction)

/-- Sign and direction of the mode, written into a node. -/
def patch (m : EntryMode) (v : S12.PrimaryNode) : S12.PrimaryNode := (v.1, m.2.1.1, m.2.1.1 && m.2.1.2, v.2.2.2)

/-- The same at the root of a tree. -/
def patchTree (m : EntryMode) (t : S12.PrimaryInput) : S12.PrimaryInput := fun a => if a = [] then Sum.map id (patch m) (t a) else t a

variable {n : ℕ} {D : Disk n} {J : JoinedDisk n D}

theorem tape_seed (u : Seeds) {m : EntryMode} (hm : m.1 = true) {q : SeedKey} (hq : q.1 ≠ 0) : entryTape J u m q = u q := by
  unfold entryTape
  rw [ite_eq_right (fun h => hq (congrArg Prod.fst h)), ite_eq_right (by simp [hm])]

theorem tape_coin (u : Seeds) {m : EntryMode} (hm : m.1 = true) {l : ℕ}
    (hl : l ≠ physicalLoopKey (ST1.representative J.sample.1) J.anchor) : entryTape J u m (0, [], l) = u (0, [], l) := by
  unfold entryTape
  rw [ite_eq_right (fun h => hl (by simpa using h)), ite_eq_right (by simp [hm])]

/-- The two tapes of one cap agree on all which is inside of the disk. -/
def same (hJ : joinedDisk D = some J) (u : Seeds) {m : EntryMode} (hm : m.1 = true) :
    Across (k := J.index) (l := J.index) (J.sample, u) (J.sample, entryTape J u m) where
  rel s t := s = t ∧ ∃ a, J.interior.dart a = s
  names := Equiv.refl ℕ
  number := by rintro s t ⟨rfl, -⟩; rfl
  coin := by
    rintro s t ⟨rfl, a, ha⟩
    cases s with
    | inr q => rfl
    | inl t =>
      have := tape_coin (J := J) u hm (P1291.cap_off hJ ha)
      simp only [sideCoin, physicalDirection, loopSign, this]
      rfl

theorem same_marked (hJ : joinedDisk D = some J) (u : Seeds) {m : EntryMode} (hm : m.1 = true) : Marked (same hJ u hm) false := by
  constructor
  intro E F h hb hp
  have hbd : F.boundary = E.boundary := by simpa [same] using h.boundary (same hJ u hm).number
  have hper : E.filling.1 = F.filling.1 := congrArg Sigma.fst h.choose
  have hk : F.key = E.key := by
    unfold EmbeddedDisk.key
    rw [hbd, hb, ← hper, ite_eq_right hp.ne', ite_eq_right hp.ne']
    simp
  rw [hk]
  exact ⟨(tape_seed (J := J) u hm (by change (1 : Fin 6) ≠ 0; decide)).symm, fun j => (tape_seed (J := J) u hm (by change (2 : Fin 6) ≠ 0; decide)).symm⟩

theorem fresh_good (hJ : joinedDisk D = some J) (u : Seeds) (b : Bool) :
    Good (x := (J.sample, u)) (k := J.index) (freshCaller (k := J.index) (J.sample, u) J.interior b) :=
  ⟨fresh_valid (x := (J.sample, u)) J.interior cap_injective _, cap_located (D := ⟨n, D⟩) (J := J) (P1118.joined_exact hJ)⟩

/-- Without the sign of the root the two trees are equal. -/
theorem unsigned_tree (hJ : joinedDisk D = some J) (u : Seeds) {m : EntryMode} (hm : m.1 = true) (P unit : ℝ) (a : List ℕ) :
    callerTree (k := J.index) (J.sample, u) (freshCaller (k := J.index) (J.sample, u) J.interior false) P unit a =
      callerTree (k := J.index) (J.sample, entryTape J u m) (freshCaller (k := J.index) (J.sample, entryTape J u m) J.interior false) P unit a :=
  tree_same (same_marked hJ u hm) (fresh_rel (same_marked hJ u hm) ⟨rfl, fun a => ⟨rfl, a, rfl⟩⟩ (by simp) false rfl)
    (fresh_good hJ u false) (fresh_good hJ _ false) P unit a

/-- **The tree of a fresh entry.** -/
theorem fresh_tree (hJ : joinedDisk D = some J) (hn : 0 < n) (u : Seeds) {m : EntryMode} (hm : m.1 = true) (P : ℝ) :
    P564.entryTree P ⟨n, D⟩ u m = patchTree m (callerTree (k := J.index) (J.sample, u)
      (freshCaller (k := J.index) (J.sample, u) J.interior true) P (pairAreaUnit P)) := by
  have e0 : P564.entryTree P ⟨n, D⟩ u m = callerTree (k := J.index) (J.sample, P564.entryTape J u m)
      (P564.entryCaller J (P564.entryTape J u m) m) P (pairAreaUnit P) := by
    unfold P564.entryTree
    dsimp only
    rw [hJ]
  rw [e0]
  have hc : ∀ v, P564.entryCaller J v m = freshCaller (k := J.index) (J.sample, v) J.interior m.2.1.1 := fun v => by
    unfold P564.entryCaller; rw [ite_eq_left hm]
  funext a
  rw [hc]
  have h := unsigned_tree hJ u hm P (pairAreaUnit P) a
  cases a with
  | nil =>
    have h1 := congrArg (Sum.map id (patch m)) h
    refine Eq.trans ?_ h1.symm
    have hd := cap_direction hJ hn u m
    change Sum.inr _ = Sum.inr _
    refine congrArg Sum.inr (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl)))
    change (m.2.1.1 && physicalDirection _ _) = _
    exact congrArg (m.2.1.1 && ·) hd
  | cons i a =>
    change _ = callerTree _ _ _ _ (i :: a)
    exact h.symm

#print axioms fresh_tree
end CriticalFK.P1588

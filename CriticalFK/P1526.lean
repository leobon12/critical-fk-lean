import CriticalFK.P1340
import CriticalFK.P1292Plan
import CriticalFK.K20Tapes

/-! P1526: the dictionary between the ranked entries of a block and query zero of its payload.
`P1292.Gap3` lacks the orientation of the start flag; here is the text
with this clause, proved. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1526
open I01

/-- `P1292.Gap3` with the clause `x.2.2.2 = false`: the bit of the marked start flag. -/
def Gap3 : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks),
    x.2.2.2 = false → c.Realized x P m → ∀ (b : Fin c.blocks) (i : ℕ) (r : LocalReading c b),
      match blockEntry c b x P m i with
      | none => payloadTree (actualBlockPair c b x P m r).2 i 0 = S12.emptyPrimary
      | some e => e.fresh = true →
          e = freshCaller x.2.1 e.disk e.positive ∧
          Function.Injective e.disk.dart ∧ P659.Located e.disk ∧
          payloadTree (actualBlockPair c b x P m r).2 i 0 =
            P1292.localFreshTree x.2.1 e.disk P (pairAreaUnit P)

theorem fresh_move {F G : S08.Filling} (h : F = G) (u : Seeds) (P unit : ℝ) :
    diskFreshTree F.2 u P unit = diskFreshTree G.2 u P unit := by
  subst h; rfl

/-- The tree of a disk with its localized tape. -/
theorem fresh_local {k : ℕ} (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1))
    (u : Seeds) (hu : ∀ J, joinedDisk D.filling.2 = some J → u = localizedDiskSeeds x D J)
    (P unit : ℝ) : diskFreshTree D.filling.2 u P unit = P1292.localFreshTree x D P unit := by
  cases hj : joinedDisk D.filling.2 with
  | none => simp only [diskFreshTree, P1292.localFreshTree, hj]
  | some J =>
    obtain rfl := hu J hj
    simp only [diskFreshTree, P1292.localFreshTree, hj]
    funext a
    unfold callerTree
    cases descendCaller (J.sample, localizedDiskSeeds x D J)
      (freshCaller (J.sample, localizedDiskSeeds x D J) J.interior true) a <;> rfl

theorem Gap3_repaired : Gap3 := by
  intro c _ x P m hx hr b i r
  cases he : blockEntry c b x P m i with
  | none =>
    dsimp only
    rw [P1340.payload_zero, fresh_move (P1340.entry_none hr he)]
    unfold diskFreshTree
    rw [P506.joinedDisk_zero]
  | some e =>
    intro hf
    obtain ⟨h1, h2, h3, h4⟩ := P1340.entry_fresh hx hr he hf
    refine ⟨h1, h2.1.1, h2.2, ?_⟩
    rw [P1340.payload_zero, fresh_move h4]
    refine fresh_local x.2.1 e.disk _ (fun J hJ => ?_) P _
    exact K20.seeds_disk h3 hJ

#print axioms Gap3_repaired
end CriticalFK.P1526

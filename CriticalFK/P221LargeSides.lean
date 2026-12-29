import CriticalFK.P220Nest
import CriticalFK.P211Sides
import CriticalFK.P209Cut

/-! The wall null-family controls large restart domains, not just their rims. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem closure_sideWindow {W : S10.Wall} (hW : W.Valid) (s : Side) :
    closure (points (sideWindow W s)) = P220.disk W s := by
  rw [P209.points_sideWindow hW, ← P209.closure_pre _ (P209.side_open hW s),
    (P209.sides hW s).closureA]
  rfl

theorem sideWindow_of_EW {S : WallSystem} {E : Window} (hE : P211.EW S E)
    {p : Bool} (hS : ValidSystem p S) :
    ∃ W s, Occurs S W ∧ E = sideWindow W s := by
  obtain ⟨W, hW, s, he⟩ := hE
  refine ⟨W, s, hW, TopologicalSpace.Opens.ext ?_⟩
  change points E = points (sideWindow W s)
  rw [P209.points_sideWindow (P202.valid_of hS hW), he]
  ext z
  exact P211.pt_mem.symm

/-- Possible large wall-side windows contained in one compact planar set
form a finite set, even though both sides and every wall slot are allowed. -/
theorem finite_large_wall_sides {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
    {K : Set ℂ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    {E : Window | P211.EW S E ∧ closure (points E) ⊆ K ∧
      ε ≤ Metric.diam (closure (points E))}.Finite := by
  let I := {n | ∃ W s, S n = some W ∧ pole ∉ W.side s ∧
    P220.disk W s ⊆ K ∧ ε ≤ Metric.diam (P220.disk W s)}
  have hI : I.Finite := P220.large_finite hS hp hK hε
  let pick (n : ℕ) : S10.Wall := (S n).getD (Classical.choice inferInstance)
  have lefts := hI.image (fun n => sideWindow (pick n) .left)
  have rights := hI.image (fun n => sideWindow (pick n) .right)
  apply (lefts.union rights).subset
  rintro E ⟨hE, hK', hd⟩
  obtain ⟨W, s, hW, rfl⟩ := sideWindow_of_EW hE hS
  obtain ⟨n, hn⟩ := hW
  have hv := P202.valid_of hS ⟨n, hn⟩
  have hb := (hK.isBounded.subset hK').subset subset_closure
  have hs := P211.bounded_no_pole hv hb
  rw [closure_sideWindow hv] at hK' hd
  have hi : n ∈ I := ⟨W, s, hn, hs, hK', hd⟩
  have he : pick n = W := by simp [pick, hn]
  cases s
  · exact Or.inl ⟨n, hi, by simp only [he]⟩
  · exact Or.inr ⟨n, hi, by simp only [he]⟩

end CriticalFK.P221

import CriticalFK.P468TreeBeads
import CriticalFK.P25NbC

/-! Every even-level old-side disk is a cell of the completed layer. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 S10

theorem tree_cell_layer {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U))
    {T : Tr} {B : ℝ} (h : T.Ok B) (A : Set Nd) (ω : Om) (c : ℝ) {ν : Nd}
    (hν : T.bd A ω ν) :
    ∃ n, CellIndex U (mkL U φ c (T.rg A ω) (T.vf A ω)) n ∧
      points (cell U (mkL U φ c (T.rg A ω) (T.vf A ω)) n) = φ '' V (T.ch ν ω) ∧
      (mkL U φ c (T.rg A ω) (T.vf A ω)).label n = c + (T.vl ν).1 := by
  let z := localCoord (T.ch ν ω) Complex.I
  have hz : z ∈ V (T.ch ν ω) := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩
  have hr : z ∈ T.rg A ω := mem_iUnion₂.2 ⟨ν, hν, hz⟩
  have ho : φ z ∈ points U \ (mkL U φ c (T.rg A ω) (T.vf A ω)).trace := by
    rw [mkL_off hφ (h.rg_open A ω) (h.rg_sub A ω)]
    exact ⟨z, hr, rfl⟩
  obtain ⟨n, hn⟩ := P202.exists_cell ho
  have hi := P202.index_of_mem hn
  obtain ⟨μ, hμ, he, hl⟩ := layer_cell hφ h A ω c hi
  obtain ⟨w, hw, hwz⟩ : φ z ∈ φ '' V (T.ch μ ω) := by rwa [← he]
  have hwz' : w = z := hφ.2.injOn ((h.gd μ ω).V_sub hw) ((h.gd ν ω).V_sub hz) hwz
  subst w
  have hmn : μ = ν := by
    by_contra hne
    exact disjoint_left.1 ((h.cl_props A ω).2.2.1 hne)
      (by rw [Tr.cl_eq hμ]; exact hw) (by rw [Tr.cl_eq hν]; exact hz)
  subst μ
  exact ⟨n, hi, he, hl⟩

theorem even_old_layer_cell {φ : ℂ → ℂ} {U : Window}
    (hφ : IsConformalBijection φ (points hWin) (points U)) (ω : Om) (c : ℝ)
    (s : Side) {σ : List ℕ} (hσ : σ ≠ []) (he : Even σ.length) (k : ℕ)
    (hω : ω ∈ cuttingTree.ex ((s, k) :: beadAddress s σ)) :
    ∃ n, CellIndex U (mkL U φ c (cuttingTree.rg (cuttingInterior 0) ω)
        (cuttingTree.vf (cuttingInterior 0) ω)) n ∧
      points (cell U (mkL U φ c (cuttingTree.rg (cuttingInterior 0) ω)
        (cuttingTree.vf (cuttingInterior 0) ω)) n) =
          φ '' V (cuttingTree.ch ((s, k) :: beadAddress s σ) ω) ∧
      (mkL U φ c (cuttingTree.rg (cuttingInterior 0) ω)
        (cuttingTree.vf (cuttingInterior 0) ω)).label n = c + s.sign * (2 * lm4) := by
  obtain ⟨n, hn, hd, hl⟩ := tree_cell_layer hφ cuttingTree_ok (cuttingInterior 0) ω c
    (beadAddress_old_bd s hσ he k hω)
  refine ⟨n, hn, hd, ?_⟩
  rw [hl, cuttingTree_vl, beadAddress_old s hσ]
  simp [PrefixState.ty, oldType, he, Pm.yl]

end CriticalFK.P468

#print axioms CriticalFK.P468.even_old_layer_cell

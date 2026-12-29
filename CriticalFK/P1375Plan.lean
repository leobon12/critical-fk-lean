import CriticalFK.P1375Selection

/-! P1375: terminal observations, split into spatial and chronological work. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1375
open S48 I01

/-- Whole primary cells are Cauchy, including the reverse set-nearness direction.
Use `P1179.seen_cell_near` for one direction. For the other, `P660.dense_cells`
and `S48.FanMesh` give small descendant cells near every point of the parent;
eventual presence, finite nesting (`P913.descend_subset`), and compactness pin
the finite parent. Handle zero-perimeter anchors explicitly. -/
def Gap1 : Prop := S48.FanMesh →
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ P x e H L,
      P660.Seen Φ P x q e H L →
        ∀ a, SetCauchy (fun j => finitePrimaryCell (P660.oneData P x H L) () j a)

/-- Chronological selection stabilizes for each fixed primary address.
Use the node/path limits in `P661Clauses`, `P661J1`, the cutoff gaps and ring
balance, and `P874Names` to identify mosaic callers and designated jumps.
`P1179.marks_avoid_nodes` excludes ordinary cuts at a lifetime or jump.
Check before/after cuts with the weak inequality in `TerminalSelect`.
No spatial convergence or covering conclusion is required. -/
def Gap2 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ P x e H L,
      P660.Seen Φ P x q e H L →
      ExplorationMesh (P660.oneData P x H L) →
      PrimaryRequests (P660.oneData P x H L) →
        SelectionStable (P660.oneData P x H L)

/-- Uniform finite covers of survivors by later detached primary children.
Use `P874.level_cover`, `P872.sweep_covers`, and `P872.event_cover`
for finite incidence. Choose finitely many future children using node
convergence and `PrimaryRequests`; `SweepMesh` covers the intervening runs
and `EndMesh` the final interval. At start use the whole caller. -/
def Gap3 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ P x e H L,
      P660.Seen Φ P x q e H L →
      ExplorationMesh (P660.oneData P x H L) →
      PrimaryRequests (P660.oneData P x H L) →
        TerminalCover (P660.oneData P x H L)

/-- Terminal convergence from whole cells, chronological stabilization, and
finite covers. FanMesh is an explicit earlier statement, not a hidden input. -/
theorem Gap2_plan (hM : CriticalFK.S48.FanMesh)
    (g1 : CriticalFK.P1375.Gap1) (g2 : CriticalFK.P1375.Gap2)
    (g3 : CriticalFK.P1375.Gap3) : CriticalFK.P1179.Gap2 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [g1 hM Ω Z T Φ hΦ h0, g2 Ω Z T Φ hΦ h0,
    g3 Ω Z T Φ hΦ h0] with q h1 h2 h3
  intro P x e H L hs hm hr
  exact terminal_cauchy_of_selection _ (h1 P x e H L hs)
    (h2 P x e H L hs hm hr) (h3 P x e H L hs hm hr)

end CriticalFK.P1375
#print axioms CriticalFK.P1375.Gap2_plan

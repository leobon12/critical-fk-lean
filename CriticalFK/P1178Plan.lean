import CriticalFK.P1178Units

/-! P1178: three independent deterministic steps, after the already proved
J1 matching theorem `P1153.matched_ev`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1178
open S48 I01
open P660 (oneData)

/-- Identify the child perimeter with an isolated jump of the parent's scaled
path. Use `P660.perAt_tendsto`, the size recursion, `P661.sidesPath_tendsto`,
`P661.lifetime_tendsto`, and uniqueness of limits of coordinate projections.
For the scalar jump use `CornerRegular` (no simultaneous side jumps),
`P142.isJumpEnumeration` and `RankSet`; at the root shift the child index by one.
Compare only path and lifetime coordinates, so no central sign is needed. -/
def Gap1 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ P x q e H L,
    P660.Seen Φ P x q e H L → RegularPair Φ q →
    ∀ a i, a ++ [i] ≠ [0] → ∃ v τ m,
      NodeJump (oneData P x H L) () a (a ++ [i]) v τ m

/-- Exclude the terminal caller as a fixed child. Its perimeter is small by the
late clause of `PathNearLate`, `P661.callerSides_run`, and
`P910.terminal_perimeter`. The fixed child's perimeter has a positive limit by
`P660.perAt_tendsto` and `P660.size_pos`. Then `P873.finiteCaller_child` and
`List.mergeSort_perm` put it in the trace part of `callerChildren`.
Handle the root's shifted address separately. -/
def Gap2 : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ P x q e H L,
    P660.Seen Φ P x q e H L → RegularPair Φ q →
    ∀ a i, a ++ [i] ≠ [0] → TraceChild (oneData P x H L) () a (a ++ [i])

/-- Numerical selection from a matching. `P1153.child_size` and ring balance
make the selected step size converge to `m`. Finitely many jumps above `m/2`
and uniqueness force its matched time to equal `τ`. Choose a rational cutoff
using `P1153.cutoff_exists` and `sep_exists` (in P1153Kid.lean).
Apply `P1153.jump_rank`, `size_gap` for the margin, and `Matched.near` for time.
The second unit is already handled by `P1178.two_units`. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω)
    (a b : S12.Address) (w : S12.SidePath) (Λ m : ℝ) (τ : ℝ≥0),
    Tendsto p.scale atTop atTop →
    0 < τ → (τ : ℝ) < Λ → 0 < m → |P1153.G w τ| = m →
    (∀ σ ≤ (Λ + 2).toNNReal, |P1153.G w σ| = m → σ = τ) →
    Tendsto (fun j => (P660.perAt (p.finite j ω) b : ℝ) / p.scale j) atTop (𝓝 m) →
    RingBalance p ω → TraceChild p ω a b →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ R,
      P1153.Matched (p.finite j ω) a (p.scale j) (P1153.G w) (Λ + 2).toNNReal ε R) →
    ScaleRequestAt p ω a b Λ

/-- The requested P660 clause from the three independent deterministic steps. -/
theorem Gap7_plan (h1 : CriticalFK.P1178.Gap1) (h2 : CriticalFK.P1178.Gap2)
    (h3 : CriticalFK.P1178.Gap3) : CriticalFK.P660.Gap7 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [regularPair_ae hΦ] with q hq
  intro P x e H L hseen hmesh
  have hmodels := h1 Ω Z T Φ hΦ h0 P x q e H L hseen hq
  have hblue := blue_tendsto hseen.2.2.2.2.1
  have htraces := h2 Ω Z T Φ hΦ h0 P x q e H L hseen hq
  have hb : RingBalance (oneData P x H L) () := by
    have h : SweepMesh (oneData P x H L) () ∧ EndMesh (oneData P x H L) () ∧
        RingMesh (oneData P x H L) () ∧ RingBalance (oneData P x H L) () ∧
        SliceBalance (oneData P x H L) () := by
      simpa only [ExplorationMesh, oneData, ae_dirac_eq, eventually_pure] using hmesh
    exact h.2.2.2.1
  apply Eventually.of_forall
  intro u a i ha _
  cases u
  obtain ⟨v, τ, m, hm⟩ := hmodels a i ha
  have hn : Tendsto (fun j => finitePrimary ((oneData P x H L).finite j ())
      ((oneData P x H L).scale j) (pairAreaUnit ((oneData P x H L).scale j)) a)
      atTop (𝓝 (((oneData P x H L).limit ()).tree a)) := hseen.2.2.2.2.2.1 a
  have hmatch := fun ε (hε : 0 < ε) =>
    P1153.matched_ev hseen.2.1 hm.node hn hm.finite hb hε
  have hscale :=
    h3 Unit (oneData P x H L) () a (a ++ [i]) (P1153.path v)
      (P1153.life v).toReal m τ hseen.2.1
      hm.positive_time hm.before_end hm.positive_size hm.size hm.unique hm.perimeter
      hb (htraces a i ha) hmatch
  obtain ⟨f, ε, ε', r, r', t, η, he, he', hη, ht0, ht, hev⟩ :=
    two_units (p := oneData P x H L) (ω := ()) (a := a) (b := a ++ [i])
      (Λ := (P1153.life v).toReal) (r := q.1) hseen.2.1 hseen.2.2.1 hblue hscale
  refine ⟨f, ε, ε', r, r', t, η, he, he', hη, ?_, hev⟩
  intro v' hv'
  have hv : v = v' := Sum.inr.inj (hm.node.symm.trans hv')
  subst v'
  exact (ENNReal.ofReal_lt_iff_lt_toReal ht0 hm.finite).mpr ht

end CriticalFK.P1178
#print axioms CriticalFK.P1178.Gap7_plan

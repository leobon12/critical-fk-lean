import CriticalFK.P1008Plan
import CriticalFK.P615Good
import CriticalFK.P611Split
import CriticalFK.P468ChartMatch

/-! P1105: the actual chart of a cell is injective on the closed half-plane. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1105
open S49 ST3 S44

/-- At every bead the canonical lists are the cut, and the cut is weldable. -/
def GoodCuts (x : Duo) : Prop := ∀ s σ v, bead s x σ = some v →
  let d := nodeLists s σ.length v
  let a := (v.duo.1, nodeLine s σ.length v.duo.2)
  S41.IsCut 2 (S41.Cut.raw a) d ∧ S41.Weldable2 (S41.Cut.weld a d)

/-- `P615.lines_ok` with the trivial class of curves. -/
theorem goodCuts_ae (c1 : S41.C1) (c2 : S41.C2) : ∀ᵐ x ∂duoLaw, GoodCuts x := by
  have hlines := P615.lines_ok (𝒞 := Set.univ)
    (fun _ _ _ _ => Filter.Eventually.of_forall fun _ => mem_univ _) c1 c2
  filter_upwards [hlines, ae_all_iff.2 (P467.root_ok c1)] with x hx hr s σ v hv
  obtain ⟨hN, hL⟩ := hx s σ v hv
  have hT : ∀ t, S41.Cut.side 2 t (v.duo.1, nodeLine s σ.length v.duo.2) ∈
      P467.T0 (if σ.length = 0 then t.opp else s.opp) := by
    intro t
    by_cases h0 : σ.length = 0
    · obtain rfl := List.length_eq_zero_iff.1 h0
      simp only [bead, Option.some.injEq] at hv
      subst v
      simpa only [List.length_nil, ite_true, P467.node_zero] using (hr t).side t
    · simpa only [ite_eq_right h0] using hN.side t
  have hcut : S41.IsCut 2 (S41.Cut.raw (v.duo.1, nodeLine s σ.length v.duo.2))
      (nodeLists s σ.length v) :=
    fun t => (P467.cutList_row (s := t) (x := v.duo) hN.gc (hT t)).1
  exact ⟨hcut, hL.1 _ hcut⟩

/-- One step down the cut tree keeps the chart injective. -/
theorem next_inj {x : Duo} (hg : GoodCuts x) {s t : Side} {σ : List ℕ} {k : ℕ}
    {u v : Node} (hu : bead s x σ = some u) (hn : P611.IsNext s σ.length u t k v)
    (hi : InjOn u.chart (closure half)) : InjOn v.chart (closure half) := by
  obtain ⟨hcut, hweld⟩ := hg s σ u hu
  have hp := P611.piece_of (x := S41.Cut.weld (u.duo.1, nodeLine s σ.length u.duo.2)
    (nodeLists s σ.length u)) hcut hn.1
  rw [hn.2.2]
  exact hi.comp (P611.piece_inj hweld hp) (P468.piece_closure hp)

theorem bead_inj {x : Duo} (hg : GoodCuts x) (s : Side) (σ : List ℕ)
    {v : Node} (hv : bead s x σ = some v) : InjOn v.chart (closure half) := by
  induction σ generalizing v with
  | nil =>
    simp only [bead, Option.some.injEq] at hv
    subst v
    exact injOn_id _
  | cons k σ ih =>
    rw [S49.bead_cons] at hv
    obtain ⟨u, hu, huv⟩ := Option.bind_eq_some_iff.1 hv
    exact next_inj hg hu (P611.isNext_map huv) (ih hu)

theorem cell_inj {x : Duo} (hg : GoodCuts x) {s : Side} {σ : List ℕ}
    {v : Node} (hv : cell s x σ = some v) : InjOn v.chart (closure half) := by
  obtain ⟨hσ, u, k, hu, huv⟩ := P468.cell_entry hv
  have hn : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.mp h)
  have hnext : P611.IsNext s σ.length u s k v := by
    apply P611.isNext_map
    simpa only [Node.piece, nodeLists, ite_eq_right hn] using huv
  exact next_inj hg hu hnext (bead_inj hg s σ hu)

end CriticalFK.P1105
#print axioms CriticalFK.P1105.goodCuts_ae
#print axioms CriticalFK.P1105.cell_inj

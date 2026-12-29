import CriticalFK.P861Local
import CriticalFK.P861Arc
import CriticalFK.P201Touch

/-! P861: the boundaries of the final cells of the independent tree are regular, given the
counting estimate at the contacts (`P614.Gap2`). -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open IGBlueprint.Lib

namespace CriticalFK.P861
open P25

/-- The geometric statement for one sample. -/
theorem regular_cell {ω : Om} (hc : P614.ContactCounts ω)
    (hm : ∀ κ ∈ A4, P302.Mild H (ω κ).finiteTrace) {ν : Nd} (hν : (T0 p4).bd A4 ω ν)
    (hin : MapsTo ((T0 p4).ch ν ω) (closure half) half) :
    P614.Regular (IGBlueprint.pt ⁻¹' frontier ((T0 p4).cs ν ω)) := by
  classical
  have hg := (T0_ok p4).gd ν ω
  obtain ⟨E, hE, hloc⟩ := loc ν hν.1.1 hν.2
  have hcount : ∀ κ : Nd, ∃ e : Set ℂ, e.Countable ∧ (κ ∈ A4 → ω ∈ (T0 p4).ex κ →
      (ω κ).trace ⊆ closure half → ∀ x ∈ (P614.treeLine ω κ ∩ H) \ e,
        ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ P302.Count U (P614.treeLine ω κ)) := fun κ => by
    by_cases h : κ ∈ A4 ∧ ω ∈ (T0 p4).ex κ ∧ (ω κ).trace ⊆ closure half
    · obtain ⟨e, he, h1⟩ := count_at h.1 h.2.1 hc (hm κ h.1) h.2.2
      exact ⟨e, he, fun _ _ _ => h1⟩
    · exact ⟨∅, countable_empty, fun a b c => (h ⟨a, b, c⟩).elim⟩
  choose e hec hcn using hcount
  have hnull := null_cell hm ν hν.1.1 hν.2
  refine ⟨isClosed_frontier.preimage OnePoint.continuous_coe,
    (⋃ κ, e κ) ∪ IGBlueprint.pt ⁻¹' ((T0 p4).ch ν ω '' (E ∪ {pole})),
    (countable_iUnion hec).union (((hE.union (countable_singleton _)).image _).preimage
      OnePoint.coe_injective), ?_⟩
  rw [show frontier ((T0 p4).cs ν ω) = (T0 p4).ch ν ω '' bdr from frontier_cell hg]
  rintro x ⟨⟨z, hz, hzx⟩, hxe⟩
  have hzE : z ∉ E := fun h => hxe (Or.inr ⟨z, Or.inl h, hzx⟩)
  have hzp : z ≠ pole := fun h => hxe (Or.inr ⟨z, Or.inr h, hzx⟩)
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, z = realPt u := by
    rcases bdr_cases .left hz with h | h | ⟨u, -, h⟩ | ⟨u, -, h⟩
    · exact (hzp h).elim
    · exact ⟨0, h.trans (congrArg IGBlueprint.pt (by simp))⟩
    · exact ⟨u, h⟩
    · exact ⟨u, h⟩
  have hhalf := hin hz.1
  obtain ⟨W, hW, huW, hL⟩ := hloc _ ⟨hz, hzE⟩
  rcases hL with hL | ⟨κ, hκ, hex, hcl, hL⟩
  · exact ((hL _ ⟨huW, hz⟩).2 hhalf).elim
  have hxH : x ∈ H := by
    rw [hzx] at hhalf
    obtain ⟨w, hw, h⟩ := hhalf
    exact OnePoint.coe_injective h ▸ hw
  have hxl : x ∈ P614.treeLine ω κ := by
    show IGBlueprint.pt x ∈ ln ω κ
    rw [← show _ = IGBlueprint.pt x from hzx]; exact hL _ ⟨huW, hz⟩
  obtain ⟨U, hU, hxU, hcU⟩ := hcn κ hκ hex hcl x
    ⟨⟨hxl, hxH⟩, fun h => hxe (Or.inl (mem_iUnion.2 ⟨κ, h⟩))⟩
  obtain ⟨O, hO, hxO, harc, hsub⟩ := arc_at hg hin hW huW
  have hvx : value ((T0 p4).ch ν ω (realPt u)) = x := congrArg value hzx
  rw [hvx] at hxO
  refine ⟨O ∩ U, hO.inter hU, ⟨hxO, hxU⟩, P296.arcs_mono harc inter_subset_left (hO.inter hU),
    measure_mono_null inter_subset_left hnull, hcU.mono inter_subset_right ?_⟩
  rintro y ⟨hy, hyO, -⟩
  obtain ⟨a, ha, h⟩ := hsub ⟨hy, hyO⟩
  show IGBlueprint.pt y ∈ ln ω κ
  rw [← show _ = IGBlueprint.pt y from h]; exact hL a ha

/-- **The second gap of the plan P614.** -/
theorem Gap2_of : CriticalFK.P614.Gap2 := by
  intro hc
  obtain ⟨φ, hφ⟩ := exists_chart P201.bd_dWin
  obtain ⟨F, hF⟩ := exists_twoValuedMap dWin P201.bd_dWin 0 p4.a p4.b p4.ha p4.hb p4.hab
  filter_upwards [hc, P614.ae_tree_mild p4, no_touch hφ P201.bd_dWin hF] with ω h1 h2 h3 ν hν
  exact regular_cell h1 h2 hν (h3 ν hν)

end CriticalFK.P861

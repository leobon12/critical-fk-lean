import CriticalFK.P801TopologyDefs
import CriticalFK.P209Enc
import CriticalFK.P208Circle

/-! Two sides of simple loops which meet, are not nested and avoid a common point
have a proper boundary component. The common point excludes the case in which the
union is the sphere; one tangency (a full turn of the circle) is included. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1119
open S10 P801

/-- The component of the angles which are sent into an open set. -/
theorem exists_component {X : Type*} [TopologicalSpace X] {φ : ℝ → X} (hφ : Continuous φ)
    (hper : ∀ t, φ (t + 2 * Real.pi) = φ t) {A : Set X} (hA : IsOpen A)
    {t₀ t₁ : ℝ} (h0 : φ t₀ ∈ A) (h1 : φ t₁ ∉ A) (hl : t₁ ≤ t₀) (hr : t₀ ≤ t₁ + 2 * Real.pi) :
    ∃ α β : ℝ, α < β ∧ β - α ≤ 2 * Real.pi ∧ (∀ t ∈ Ioo α β, φ t ∈ A) ∧
      φ α ∈ frontier A ∧ φ β ∈ frontier A := by
  have hc : IsClosed {t | φ t ∉ A} := (hA.preimage hφ).isClosed_compl
  let L : Set ℝ := {t | φ t ∉ A} ∩ Iic t₀
  let R : Set ℝ := {t | φ t ∉ A} ∩ Ici t₀
  have hL1 : t₁ ∈ L := ⟨h1, hl⟩
  have hR1 : t₁ + 2 * Real.pi ∈ R := ⟨by show φ _ ∉ A; rwa [hper], hr⟩
  have bL : BddAbove L := ⟨t₀, fun _ h => h.2⟩
  have bR : BddBelow R := ⟨t₀, fun _ h => h.2⟩
  have mL : sSup L ∈ L := (hc.inter isClosed_Iic).csSup_mem ⟨_, hL1⟩ bL
  have mR : sInf R ∈ R := (hc.inter isClosed_Ici).csInf_mem ⟨_, hR1⟩ bR
  have hα : sSup L < t₀ := lt_of_le_of_ne mL.2 fun e => mL.1 (e ▸ h0)
  have hβ : t₀ < sInf R := lt_of_le_of_ne mR.2 fun e => mR.1 (e ▸ h0)
  have hin : ∀ t ∈ Ioo (sSup L) (sInf R), φ t ∈ A := by
    intro t ht
    by_contra hn
    rcases le_total t t₀ with h | h
    · exact not_lt.2 (le_csSup bL ⟨hn, h⟩) ht.1
    · exact not_lt.2 (csInf_le bR ⟨hn, h⟩) ht.2
  have hlt := hα.trans hβ
  have hcl : ∀ t ∈ Icc (sSup L) (sInf R), φ t ∈ closure A := by
    intro t ht
    rw [← closure_Ioo hlt.ne] at ht
    exact map_mem_closure hφ ht hin
  refine ⟨_, _, hlt, ?_, hin, ?_, ?_⟩
  · linarith [le_csSup bL hL1, csInf_le bR hR1]
  · rw [hA.frontier_eq]; exact ⟨hcl _ (left_mem_Icc.2 hlt.le), mL.1⟩
  · rw [hA.frontier_eq]; exact ⟨hcl _ (right_mem_Icc.2 hlt.le), mR.1⟩

theorem exists_properBoundaryComponent {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid)
    {s t : Side} {x : ST3.Sphere} (hxW : x ∉ W.side s) (hxV : x ∉ V.side t)
    (hm : (W.side s ∩ V.side t).Nonempty) (h1 : ¬ W.side s ⊆ V.side t)
    (h2 : ¬ V.side t ⊆ W.side s) : ProperBoundaryComponent (W.side s) (V.side t) := by
  have sW := P209.sides hW s
  have sV := P209.sides hV t
  -- the boundary of the second side meets the first one
  have hin : ∃ y ∈ V.loop.trace, y ∈ W.side s := by
    by_contra hn
    push Not at hn
    rcases sV.side_of sW.connA.isPreconnected
      (disjoint_left.2 fun y hy hy' => hn y hy' hy) with h | h
    · exact h1 h
    · obtain ⟨y, hy, hy'⟩ := hm
      exact sV.disj.le_bot ⟨hy', h hy⟩
  -- and it is not contained in the first one, because of the common point
  have hout : ∃ y ∈ V.loop.trace, y ∉ W.side s := by
    by_contra hn
    push Not at hn
    have hd : Disjoint (W.side s.opp ∪ W.loop.trace) V.loop.trace :=
      (disjoint_union_left.2 ⟨sW.disj.symm, sW.disjA.symm⟩).mono_right hn
    have hx : x ∈ W.side s.opp ∪ W.loop.trace := by
      by_cases hxT : x ∈ W.loop.trace
      · exact Or.inr hxT
      · exact Or.inl ((sW.union ▸ hxT : x ∈ W.side s ∪ W.side s.opp).resolve_left hxW)
    rcases sV.side_of (P202.side_union_connected hW s.opp).isPreconnected hd with h | h
    · exact hxV (h hx)
    · refine h2 ((P209.sub_iff hW sV.openA).2 ?_)
      exact sV.disj.mono_right (subset_union_left.trans h)
  obtain ⟨hf, hi⟩ := P205.sideChart_spec hV t
  set f := sideChart V t
  have hfr : f '' frontier disc = V.loop.trace := P208.sideChart_frontier hV t
  have hφ : Continuous fun u : ℝ => f (cpt u) := by
    apply continuousOn_univ.mp
    exact hf.2.comp P208.cpt_continuous.continuousOn
      (fun _ _ => frontier_subset_closure (P208.cpt_frontier _))
  have hper : ∀ u, f (cpt (u + 2 * Real.pi)) = f (cpt u) := fun u => by
    rw [P208.cpt_one_turn]
  obtain ⟨y, hy, hyA⟩ := hin
  obtain ⟨z, hz, hzA⟩ := hout
  rw [← hfr] at hy hz
  obtain ⟨y', hy', rfl⟩ := hy
  obtain ⟨z', hz', rfl⟩ := hz
  rw [← P208.cpt_full_turn 0] at hy'
  obtain ⟨t₀, -, rfl⟩ := hy'
  rw [← P208.cpt_full_turn (t₀ - 2 * Real.pi)] at hz'
  obtain ⟨t₁, ht₁, rfl⟩ := hz'
  obtain ⟨α, β, hlt, hlen, hI, hα, hβ⟩ := exists_component hφ hper sW.openA hyA hzA
    (by linarith [ht₁.2]) (by linarith [ht₁.1])
  refine ⟨f, hf, hi, Ioo α β, isOpen_Ioo, isConnected_Ioo hlt, nonempty_Ioo.2 hlt,
    Metric.isBounded_Ioo α β, hI, ?_, ?_, ?_⟩
  · rw [csInf_Ioo hlt]; exact hα
  · rw [csSup_Ioo hlt]; exact hβ
  · rw [csInf_Ioo hlt, csSup_Ioo hlt]; exact hlen

end CriticalFK.P1119

import CriticalFK.P522Plan
import CriticalFK.P521
import CriticalFK.P546Mesh

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1408

/-- The endpoint part of L9.4, on one common sample event. -/
def EndpointRegular {Ω : Type} {O : Window} {W : ℕ → Type}
    (E : S17.PassageData Ω O W) (ω : Ω) : Prop :=
  ∀ U : Set O, IsOpen U → ∀ x ∈ U,
    ContinuousOn (fun p : O × O => S17.F_U E ω U p.1 p.2)
      (connectedComponentIn U x ×ˢ connectedComponentIn U x)

/-- Deterministic countable detection; it includes neither a law nor a mass selection. -/
def Detection : Prop :=
  ∀ O : Window, ∃ T : Set (S18.Witness O), T.Countable ∧
    (∀ v ∈ T, v.Safe ∧ S17.SameComponent v.W v.p₀ v.p₁) ∧
    ∀ (Ω : Type) (W : ℕ → Type) (E : S17.PassageData Ω O W) (ω : Ω)
      (d : P02.Distance O), P02.IsLocalLengthMetric d → EndpointRegular E ω →
      ∀ c : ℝ, 0 ≤ c →
      (∃ v : S18.Witness O, v.Safe ∧ ω ∈ v.event E (fun _ => d) c 0) →
      ∃ v ∈ T, ω ∈ v.event E (fun _ => d) c 0

/-- Assembly outline: deterministic detection and the existing ordinary regularity/localization. -/
theorem Gap1_outline (hi : I01.OrdinaryShortcutInput) (h4 : S17.L9_4)
    (ht : Detection) : P522.Gap1 := by
  intro ξ D hD Ω _ _ x hdiv hpos hfin C η hη hηC
  obtain ⟨T, hT, hs, ht⟩ := ht I01.prototypeChart.1
  refine ⟨T, hT, hs, ?_⟩
  obtain ⟨q, a, b, hq, hq8, ha, hb, hin⟩ := hi ξ D hD
  have hx := hin Ω x
  have hf := hfin
  rw [I01.ordinary_upperOptimum] at hf
  have hC := (P368.U9_optima_of Ω _ _ x.val.law (x.val.passage ξ.val 0)
    (x.val.metric ξ D)).1 _ (ENNReal.coe_toNNReal hf.ne).symm
  have hS := P521.circuits_of_upper ξ.property (by norm_num) (by norm_num)
    hq (by linarith) ha hb hx hC
  have hreg := hx.2.2.2.2.1
  have hc := P546.continuity_local (D := x.val.metric ξ D) h4.2.2.1
    (hx.2.2.2.1 0).2.2 (hx.2.2.2.1 0).1 hdiv
    (hreg.and hS |>.mono fun ω h => ⟨h.1.1, (h.1.2 0).1, h.2⟩) _ hC
  filter_upwards [hreg, hS, hc] with ω hd hS hc
  intro hnone
  apply P521.localization_at (hx.2.2.2.1 0).2.2 (hx.2.2.2.1 0).1 hd.1 hS C η hη hηC
  intro v hv h1 h2 h3 h4'
  by_contra hn
  have he : ω ∈ v.event (x.val.passage ξ.val 0) (fun _ => x.val.metric ξ D ω)
      (C - η) 0 := by
    exact ⟨h1, h2, h3, h4', by simpa using (not_le.1 hn)⟩
  obtain ⟨v', hv', he'⟩ := ht Ω _ _ ω _ hd.1 (fun U hU p hp => (hc U hU p hp).2.1)
    (C - η) (by linarith) ⟨v, hv, he⟩
  exact hnone v' hv' (by simpa only [S18.Witness.event, mem_setOf_eq, sub_zero] using he')

end CriticalFK.P1408

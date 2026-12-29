import CriticalFK.P888Plan

/-! P1000: the common Borel version separates into a pointwise construction
and support of the marked root and recentered cells. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1000
open S49 ST3 P719

def Good (R : Reader) (p : MDuo) : Prop :=
  p.2 ∈ H ∧ (R.disk p.1).IsSimpleDisjoint ∧
    ∀ i : Occurrence (R.disk p.1), (occurrenceLoop i).trace ⊆ half

def BorelVersion : Prop := ∀ R : Reader, Reads R →
  ∃ V : MDuo → Core, Measurable V ∧ ∀ p, Good R p → V p = view R p

def GoodSupport : Prop := S41.C1 → S41.C2 → ∀ R : Reader, Reads R →
  (∀ᵐ p ∂markedLaw, Good R p) ∧
  ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
    ∀ᵐ p ∂markedLaw.restrict (At s σ), Good R (content s σ p)

theorem outline (hb : BorelVersion) (hs : GoodSupport) : P888.Gap1 := by
  intro c1 c2 R hR
  obtain ⟨V, mV, hV⟩ := hb R hR
  have hg := hs c1 c2 R hR
  refine ⟨V, mV, fun p hw hd hi => hV p ⟨hw, hd, hi⟩,
    hg.1.mono (fun p hp => hV p hp), ?_⟩
  intro s σ hσ
  exact (hg.2 s σ hσ).mono fun p hp => hV _ hp

end CriticalFK.P1000
#print axioms CriticalFK.P1000.outline

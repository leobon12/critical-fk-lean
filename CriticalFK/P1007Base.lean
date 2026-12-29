import CriticalFK.P889Plan
import CriticalFK.P607Good

/-! The inverse mark and the full event for P889.Gap1, with its assembly. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1007
open S49 P719 P889

theorem content_mark {s : Side} {σ : List ℕ} {p : MDuo}
    {v : S44.Node} (hv : S44.cell s p.1 σ = some v) (hz : p.2 ∈ v.region) :
    (content s σ p).2 ∈ H ∧
      localCoord v.chart (content s σ p).2 = p.2 := by
  simp only [content, hv, Option.elim_some]
  exact ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩

theorem marked_good : ∀ᵐ p ∂markedLaw,
    p.2 ∈ H ∧ P47.CriticalGood p.1.1 := by
  have hg : ∀ᵐ x ∂S44.duoLaw, P47.CriticalGood x.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (P607.ae_goodSet.mono fun _ h => P607.goodSet_area h)
  exact P607.mark_in_half.and (P607.ae_mark hg)

/-- Two deterministic steps suffice: the marked disk map and the field
identity in that map. Goodness is transported on the original sample space. -/
theorem Gap1_assemble
    (hm : ∀ (s : Side) (σ : List ℕ) (p : MDuo), p ∈ At s σ →
      DiskMap (cellIncl s σ p))
    (hf : ∀ (s : Side) (σ : List ℕ) (p : MDuo), p ∈ At s σ →
      chg 2 pWin (rootH (content s σ p).2) (content s σ p).1.1 =
        chg 2 pWin (cellIncl s σ p) (chg 2 pWin (rootH p.2) p.1.1)) :
    CriticalFK.P889.Gap1 := by
  intro R
  filter_upwards [marked_good] with p hp
  intro s σ hAt
  obtain ⟨v, hv, hz⟩ := hAt
  exact ⟨hm s σ p ⟨v, hv, hz⟩,
    (P291.ag_chart (P603.conf_rootH hp.1) hp.2).1,
    hf s σ p ⟨v, hv, hz⟩, (content_mark hv hz).1⟩

end CriticalFK.P1007

#print axioms CriticalFK.P1007.marked_good
#print axioms CriticalFK.P1007.Gap1_assemble

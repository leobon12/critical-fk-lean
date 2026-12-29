import CriticalFK.P1008Plan
import CriticalFK.P613LoopGlue

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1104
open S49 ST3 P719 P889

/-- The geometric restriction before removing the final cell's rim. -/
def CellCoverage : Prop := S41.C1 → S41.C2 → ∀ R : Reader, Reads R →
  ∀ᵐ p ∂markedLaw, ∀ s σ, p ∈ At s σ → ∀ i, Eligible (view R p) i →
    ∃ (hp : p.2 ∈ H) (v : S44.Node), S44.cell s p.1 σ = some v ∧
      ∃ j : Occurrence (R.cell s σ.length v.duo),
        (occurrenceLoop i).trace =
          P612.diskChart p.2 hp '' (v.chart '' (occurrenceLoop j).trace)

theorem remove_edge (R : Reader) (s : Side) (n : ℕ) (x : S44.Duo)
    (j : Occurrence (R.cell s n x)) :
    (occurrenceLoop j).trace = frontier half ∨
    ∃ k : Occurrence (R.disk (Reader.level s n x)),
      (occurrenceLoop j).trace = (occurrenceLoop k).trace := by
  have aux (Γ : LoopCollection) (j : Occurrence (withEdge Γ)) :
      (occurrenceLoop j).trace = frontier half ∨
      ∃ k : Occurrence Γ, (occurrenceLoop j).trace = (occurrenceLoop k).trace := by
    obtain ⟨b, hb, -, he⟩ := P611.withEdge_spec Γ
    rcases hj : b.symm j with _ | k
    · exact Or.inl (by rw [← b.apply_symm_apply j, hj, he])
    · exact Or.inr ⟨k, by rw [← b.apply_symm_apply j, hj, hb]⟩
  have h : ∀ Γ : LoopCollection, Γ = R.cell s n x →
      ∀ j : Occurrence Γ, (occurrenceLoop j).trace = frontier half ∨
        ∃ k : Occurrence (R.disk (Reader.level s n x)),
          (occurrenceLoop j).trace = (occurrenceLoop k).trace := by
    intro Γ hΓ
    by_cases hn : Even n
    · have hcell : R.cell s n x = withEdge (R.disk (Reader.level s n x)) := by
        unfold Reader.cell
        rw [if_pos hn]
      rw [hΓ.trans hcell]
      exact aux _
    · have hcell : R.cell s n x = R.disk (Reader.level s n x) := by
        unfold Reader.cell
        rw [if_neg hn]
      rw [hΓ.trans hcell]
      exact fun j => Or.inr ⟨j, rfl⟩
  exact h _ rfl j

theorem Gap1_outline (hcov : CellCoverage) : P1008.Gap1 := by
  intro c1 c2 R hR
  have hc := P626.cells_inherit c1 c2 (P1000.geometry_dil hR)
    (P1000.geometry_root hR)
  filter_upwards [hcov c1 c2 R hR, P1008.matching_ae c1 c2 R hR,
    P607.ae_mark hc] with p hcov hm hc s σ hAt e he i hi
  obtain ⟨hp, v, hv, j, hj⟩ := hcov s σ hAt i hi
  rcases remove_edge R s σ.length v.duo j with hedge | ⟨k, hk⟩
  · exact Or.inl ⟨hp, v, hv, hj.trans (by rw [hedge])⟩
  · right
    have hlevel : (content s σ p).1 = Reader.level s σ.length v.duo := by
      simp only [content, hv, Option.elim_some]
    have hq := P1008.content_good hc hAt
    rw [hk] at hj
    have hex : ∃ k : Occurrence (R.disk (content s σ p).1),
        (occurrenceLoop i).trace =
          P612.diskChart p.2 hp '' (v.chart '' (occurrenceLoop k).trace) := by
      rw [hlevel]
      exact ⟨k, hj⟩
    obtain ⟨k, hj⟩ := hex
    obtain ⟨ez, hez, -⟩ := P1008.pull_equiv hq.1 hq.2.1 hq.2.2
    let z : Occurrence (view R (content s σ p)).2 := ez.symm k
    have hz : (occurrenceLoop k).trace =
        P612.rootChart (content s σ p).2 hq.1 '' (occurrenceLoop z).trace := by
      have hz := hez (ez.symm k)
      rw [ez.apply_symm_apply] at hz
      exact hz
    refine ⟨z, P613.occurrence_trace_injective (hm s σ hAt).1.1 ?_⟩
    change (occurrenceLoop (e z)).trace = (occurrenceLoop i).trace
    rw [he, hj, hz]
    symm
    rw [← image_comp, ← image_comp]
    apply P1008.finite_trace_image ((hm s σ hAt).2.1.2 z)
    intro u hu
    exact (P1008.cellIncl_sphere hp hq.1 hv hu).symm

end CriticalFK.P1104
#print axioms CriticalFK.P1104.Gap1_outline

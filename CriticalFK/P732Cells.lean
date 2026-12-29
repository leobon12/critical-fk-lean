import CriticalFK.P732Pieces
import CriticalFK.P468Recenter

/-! P732: under `duoLaw` the fields of all cells are regular. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P732
open S41 S44 P468

theorem good_shape : ∀ᵐ ω ∂noise, P47.CriticalGood (beadShape 2 2 ω) := by
  have hh := critical_disk_good_area 1
  filter_upwards [hh, P281.disk_shift P149.local_chaos, P291.ae_shift 2] with ω hω hd hs
  rw [hd 1 zero_lt_one, hs] at hω
  exact (good_shift_iff _ _).1 hω

theorem good_D2 : ∀ᵐ h ∂D2, P47.CriticalGood h := by
  obtain ⟨G, _, hG, hg, _, _⟩ := P291.exists_bead good_dil_iff good_shift_iff 2 good_shape
  exact hg.mono hG

theorem good_normalized : ∀ᵐ h ∂D2.map P467.nrm, P47.CriticalGood h := by
  have hh : ∀ᵐ h ∂D2, P47.CriticalGood (P467.nrm h) := by
    filter_upwards [good_D2, P467.ae_G2] with h hfull hg
    rw [P467.nrm_eq hg]
    exact (good_dil_iff _ (P467.md_pos hg) h).2 hfull
  exact MoT.S34J1.ae_map' P467.measurable_nrm hh

theorem cells_good (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) :
    ∀ᵐ x ∂duoLaw, ∀ s σ v, cell s x σ = some v → P47.CriticalGood v.duo.1 := by
  have hcell (s : Side) (σ : List ℕ) (hσ : σ ≠ []) :
      ∀ᵐ x ∂duoLaw, ∀ v, cell s x σ = some v → P47.CriticalGood v.duo.1 := by
    have hj : P467.Act (σ.length + 1) (s, false, σ) := by
      simp only [P467.Act, Bool.false_eq_true, if_false]
      exact ⟨hσ, Nat.lt_succ_self _⟩
    have hb : ∀ᵐ y ∂P467.LB (s, false, σ), P47.CriticalGood y.1 :=
      (Measure.quasiMeasurePreserving_fst (ν := (P467.St (s, false, σ)).law)).ae good_normalized
    have ht := (P467.levs c1 c2 (n := σ.length + 1) (Nat.succ_ne_zero _)).transfer hj hb
    filter_upwards [ht, P467.tree_ok c1 c2] with x hx hg v hv
    apply hx v.duo
    have hm := P467.cell_mc hg s hσ
    rw [hv] at hm
    simp only [P467.RR, P467.mv0, Bool.false_eq_true, if_false, ← hm, Option.map_some, P467.nd]
  refine (ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ?_)
  by_cases hσ : σ = []
  · subst σ
    exact ae_of_all _ fun x v hv => by simp [cell] at hv
  · exact hcell s σ hσ

theorem cells_regular (c1 : CriticalFK.S41.C1) (c2 : CriticalFK.S41.C2) :
    ∀ᵐ x ∂duoLaw, CellRegular x := by
  filter_upwards [cells_good c1 c2, P626.cells_fullBoundary c1 c2] with x h1 h2 s σ v hv
  exact ⟨h1 s σ v hv, h2 s σ v hv⟩

end CriticalFK.P732

#print axioms CriticalFK.P732.cells_regular

import CriticalFK.P626Normalize
import CriticalFK.P467Base
import CriticalFK.S49DefsTree

/-! P626: every cell, with its auxiliary field recentered, inherits any
dilation-invariant almost-sure property of the original disk pair. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P626
open P467 S41 S44 S49

theorem measurable_level (s : Side) (n : ℕ) : Measurable (Reader.level s n) :=
  measurable_fst.prodMk ((measurable_aff true (-cellValue s n)).comp measurable_snd)

theorem cell_level_law (s : Side) (σ : List ℕ) :
    (LB (s, false, σ)).map (Reader.level s σ.length) =
      (S41.D2.map nrm).prod (gffLaw hWin (fun _ => 0)) := by
  have hz : (heights (cellValue s σ.length) (cellValue s σ.length)).law.map
      (aff true (-cellValue s σ.length)) = (heights 0 0).law :=
    aff_law true (-cellValue s σ.length) _ _ 0 0 (by simp) (by simp)
  change (((S41.D2.map nrm).prod
    (heights (cellValue s σ.length) (cellValue s σ.length)).law).map
    (Prod.map id (aff true (-cellValue s σ.length)))) = _
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_aff _ _),
    Measure.map_id, hz, const_law]

theorem cells_inherit (c1 : S41.C1) (c2 : S41.C2) {P : Duo → Prop}
    (hP : ∀ x a, 0 < a → P x → P (dd a x))
    (hp : ∀ᵐ x ∂duoLaw, P x) :
    ∀ᵐ x ∂duoLaw, ∀ s σ v, cell s x σ = some v →
      P (Reader.level s σ.length v.duo) := by
  have hn := ae_normalized_disk hP hp
  have hcell (s : Side) (σ : List ℕ) (hσ : σ ≠ []) :
      ∀ᵐ x ∂duoLaw, ∀ v, cell s x σ = some v →
        P (Reader.level s σ.length v.duo) := by
    have hj : Act (σ.length + 1) (s, false, σ) := by
      simp only [Act, Bool.false_eq_true, if_false]
      exact ⟨hσ, Nat.lt_succ_self _⟩
    have hb : ∀ᵐ y ∂LB (s, false, σ), P (Reader.level s σ.length y) := by
      have H := hn
      rw [← cell_level_law s σ] at H
      exact ae_of_ae_map (measurable_level s σ.length).aemeasurable H
    have ht := (levs c1 c2 (n := σ.length + 1) (Nat.succ_ne_zero _)).transfer hj hb
    filter_upwards [ht, tree_ok c1 c2] with x hx hg v hv
    apply hx v.duo
    have hm := cell_mc hg s hσ
    rw [hv] at hm
    simp only [RR, mv0, Bool.false_eq_true, if_false, ← hm,
      Option.map_some, nd]
  refine (ae_all_iff.2 fun s => ae_all_iff.2 fun σ => ?_)
  by_cases hσ : σ = []
  · subst σ
    exact ae_of_all _ fun x v hv => by simp [cell] at hv
  · exact hcell s σ hσ

end CriticalFK.P626

#print axioms CriticalFK.P626.cells_inherit

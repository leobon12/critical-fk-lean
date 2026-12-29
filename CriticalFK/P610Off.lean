import CriticalFK.P467Base
import CriticalFK.S49Statements2

/-! P610: the off-path pieces as measurable functions of the unmarked surface. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S44

def off (s : Side) (σ : List ℕ) (i : ℕ × Side × ℕ) (x : Duo) :
    Option (ℝ × Option Duo) :=
  if σ.length < i.1 then none else
    (mb s (σ.drop (σ.length - i.1)) x).bind fun v =>
      (row i.2.1 (if i.1 = 0 then i.2.1.opp else s.opp)
        (v.2, nodeLine s i.1 v.2.2) i.2.2).map fun q =>
          (q.1, if S49.OnPath s σ i.1 i.2.1 i.2.2 then none else some q.2)

theorem measurable_off (s : Side) (σ : List ℕ) (i : ℕ × Side × ℕ) :
    Measurable (off s σ i) := by
  unfold off
  split
  · exact measurable_const
  · apply measurable_bind (measurable_mb _ _)
    refine (measurable_omap ?_).comp ((measurable_rowk _ _ _ _ _).comp measurable_snd)
    refine measurable_fst.prodMk ?_
    split_ifs
    · exact measurable_const
    · exact measurable_some.comp measurable_snd

theorem off_eq {x : Duo}
    (ht : ∀ s σ v, mb s σ x = some v → NodeOK s σ.length v.2)
    (hr : ∀ s, NodeOK s 0 x) (s : Side) (σ : List ℕ) (i : ℕ × Side × ℕ) :
    S49.offPath s σ x i = off s σ i x := by
  unfold S49.offPath off
  split
  · rfl
  · rename_i hn
    have hi : i.1 ≤ σ.length := Nat.le_of_not_gt hn
    have hl : (σ.drop (σ.length - i.1)).length = i.1 := by simp only [List.length_drop]; omega
    have eb := bead_mb ht s (σ.drop (σ.length - i.1))
    unfold S49.pathBead
    cases hb : bead s x (σ.drop (σ.length - i.1)) with
    | none => rw [hb] at eb; rw [← eb]; rfl
    | some v =>
      rw [hb] at eb
      have hv : NodeOK s i.1 v.duo := hl ▸ ht s _ (nd v) eb.symm
      have hc := hv.gc
      have hT : S41.Cut.side 2 i.2.1 (v.duo.1, nodeLine s i.1 v.duo.2) ∈
          T0 (if i.1 = 0 then i.2.1.opp else s.opp) := by
        by_cases h0 : i.1 = 0
        · have hd : σ.drop (σ.length - i.1) = [] := by simp [h0]
          rw [hd] at hb
          have ev : v = ⟨0, x, id⟩ := (Option.some.inj hb).symm
          subst ev
          simpa only [h0, ite_true, node_zero] using (hr i.2.1).side i.2.1
        · simpa only [h0, ite_false] using hv.side i.2.1
      have er := congrFun (cutList_row hc hT).2.2 i.2.2
      rw [← eb]
      simp only [Option.map_some, Option.bind_some, nd]
      rw [← er]
      change _ = ((duos _ v.duo.2 i.2.2).map _)
      unfold duos S49.nodeLists S49.pieceDuo
      cases he : (cutList i.2.1 (if i.1 = 0 then i.2.1.opp else s.opp)
        v.duo (nodeLine s i.1 v.duo.2)).out i.2.2 with
      | none => rfl
      | some p => simp only [Option.map_some, fieldAt, he, Option.elim_some, Option.getD_some]

theorem off_aemeasurable (c1 : S41.C1) (c2 : S41.C2)
    (s : Side) (σ : List ℕ) (i : ℕ × Side × ℕ) :
    AEMeasurable (fun x => S49.offPath s σ x i) duoLaw := by
  refine (measurable_off s σ i).aemeasurable.congr ?_
  filter_upwards [tree_ok c1 c2, ae_all_iff.2 (root_ok c1)] with x ht hr
  exact (off_eq ht hr s σ i).symm

end CriticalFK.P610

#print axioms CriticalFK.P610.off_aemeasurable

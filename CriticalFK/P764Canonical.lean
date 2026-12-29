import CriticalFK.P469CellEnds

/-! The nested lengths of a surface with good nodes are canonically numbered. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P764
open S41 S44 P469 MoT.S13V

/-- The list which defines the beads inside a good node. -/
theorem bead_list_spec {s : Side} {σ : List ℕ} {v : Node} (hG : GoodNode s σ.length v) :
    Numbered s.opp (cutList (if σ = [] then s else s.opp) s.opp v.duo (nodeLine s σ.length v.duo.2)) := by
  apply (cutList_spec _).2
  split_ifs with hσ
  · exact hG.old
  · exact hG.trunk (by simpa using hσ)

theorem canonical_of_good {s : Side} {x : Duo}
    (hG : ∀ σ v, bead s x σ = some v → GoodNode s σ.length v) :
    S42.Canonical (nestLens s x) := by
  refine ⟨⟨_, by simp only [nestLens, ite_true]; rfl⟩, ?_⟩
  intro σ k p hp
  cases hb : bead s x σ with
  | none => simp [nestLens, bead, hb] at hp
  | some v =>
    set d := cutList (if σ = [] then s else s.opp) s.opp v.duo (nodeLine s σ.length v.duo.2) with hd
    have hnum : Numbered s.opp d := bead_list_spec (hG σ v hb)
    have hbead : ∀ j, bead s x (j :: σ) = (d.out j).map fun p =>
        ⟨p.1, (p.2, psiIn (d.piece j) v.duo.2), v.chart ∘ (d.piece j).F⟩ := by
      intro j
      simp only [bead, hb, Option.bind_some]
      rfl
    have hrow : ∀ j, nestLens s x (j :: σ) = (d.out j).map fun p =>
        (p.1, ((len 2 s p.2).toReal, (len 2 s.opp p.2).toReal)) := by
      intro j
      simp only [nestLens, List.cons_ne_nil, ite_false, hbead, Option.map_map]
      rfl
    have hfin : ∀ j q, d.out j = some q → len 2 s.opp q.2 < ⊤ := by
      intro j q hq
      have h := hbead j
      rw [hq, Option.map_some] at h
      exact ((hG (j :: σ) _ h).lens s.opp).2
    have hlab : ∀ j, lab ((nestLens s x).row σ) j = lab d.out j := by
      intro j
      unfold lab S42.Nest.row
      rw [hrow]
      cases d.out j <;> rfl
    have hp0 := hp
    rw [hrow] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨-, h1, h2⟩ := hnum k (by simp [hq])
    constructor
    · have hl : lab d.out k = q.1 := by simp [lab, hq]
      rw [← hl, h1]
      unfold S42.trunkBefore S42.trunk chainStart
      refine congrArg ENNReal.toReal (tsum_congr fun j => ?_)
      simp only [hlab]
      cases hj : d.out j with
      | none =>
        have he : (nestLens s x).row σ j = none := by
          rw [S42.Nest.row, hrow, hj]; rfl
        split_ifs <;> simp_all
      | some r =>
        have he : (nestLens s x).row σ j =
            some (r.1, ((len 2 s r.2).toReal, (len 2 s.opp r.2).toReal)) := by
          rw [S42.Nest.row, hrow, hj]; rfl
        by_cases hlt : lab d.out j < lab d.out k
        · simp only [hlt, ite_true, he, Option.elim_some, Option.isSome_some, true_and, fieldAt_eq hj]
          exact (ENNReal.ofReal_toReal (hfin j r hj).ne).symm
        · simp only [hlt, ite_false, and_false, Option.elim_none]
    · intro j hj
      obtain ⟨h3, h4⟩ := h2 j hj
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h3
      refine ⟨_, by rw [hrow, hr]; rfl, ?_⟩
      rw [fieldAt_eq hq, fieldAt_eq hr] at h4
      exact (ENNReal.toReal_lt_toReal (hfin k q hq).ne (hfin j r hr).ne).2 h4

end CriticalFK.P764
#print axioms CriticalFK.P764.canonical_of_good

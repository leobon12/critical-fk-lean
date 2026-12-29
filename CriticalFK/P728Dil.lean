import CriticalFK.P728Shift
import CriticalFK.P467NodeB

/-! P728: good nodes of a pair stay good after a dilation of the half-plane for which the trunk is covariant. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P728
open S41 S44 MoT.S13M MoT.S13V P468 P469

/-- What is used of the surface and its trunk besides `NodesGood`. -/
structure RootOK (x : Duo) : Prop where
  mem : x.1 ∈ P467.G0
  fine : P291.Fine x.1
  dil : P282.Dil 2 x.1
  sides : ∀ s, Cut.side 2 s (x.1, line x.2) ∈ P291.allIn P467.G0

theorem fine_dil {h : HField} (H : P291.Fine h) {a : ℝ} (ha : 0 < a) : P291.Fine (chg 2 hWin (mulChart a) h) :=
  ⟨H.nice.dil ha, (P291.ag_dil ha).2 H.ag⟩

theorem root_cut_good {x : Duo} (hg : NodesGood x) : GoodCut 2 (x.1, line x.2) := by
  simpa [nodeLine] using (hg .left [] ⟨0, x, id⟩ rfl).cut

theorem root_cut_dil {x : Duo} {a : ℝ} (ha : 0 < a) (H : RootOK x) (hc : GoodCut 2 (x.1, line x.2))
    (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹))) :
    GoodCut 2 ((dilDuo a x).1, line (dilDuo a x).2) := by
  have hG := moveCut_chords ha hc.1 hc.2.1
  have hl' : line (dilDuo a x).2 = P467.mv a⁻¹ (line x.2) := by
    rw [hl, ← Complex.ofReal_inv]
  have hgood : Lib.N5_3Fin.Good (line (dilDuo a x).2) := by
    rw [hl]
    exact hG 0 0 _ _ (P291.raw_zero (moveCut a (x.1, line x.2)))
  have e : P467.mv a (line (dilDuo a x).2) = line x.2 := by rw [hl', P467.mv_mv ha]
  exact P467.good_dil ha hgood H.mem H.fine (fine_dil H.fine ha) (by rw [e]; exact hc)
    fun s => by rw [e]; exact H.sides s

/-- **All nodes stay good** after a dilation which moves the trunk in the right way. -/
theorem nodesGood_dil {x : Duo} {a : ℝ} (ha : 0 < a) (H : RootOK x) (hg : NodesGood x)
    (hl : line (dilDuo a x).2 = (line x.2).map (S16RB.mul ((a : ℂ)⁻¹))) : NodesGood (dilDuo a x) := by
  have h0 := fun s => hg s [] ⟨0, x, id⟩ rfl
  have hc := root_cut_good hg
  have hd : ∀ s k, ((initialList s x).out k).isSome → P282.Dil 2 (fieldAt (initialList s x).out k) :=
    fun s k hk => list_dil hc ((initialList_spec h0).1 s) hk
  intro s σ v hv
  by_cases hσ : σ = []
  · subst σ
    obtain rfl : (⟨0, dilDuo a x, id⟩ : Node) = v := Option.some.inj hv
    have hn : ∀ ψ, nodeLine s 0 ψ = line ψ := fun ψ => by simp [nodeLine]
    refine ⟨?_, ?_, fun h => absurd rfl h, fun h => absurd rfl h, ?_, ?_⟩
    · show GoodCut 2 (_, nodeLine s 0 _)
      rw [hn]; exact root_cut_dil ha H hc hl
    · show ∃ d : CutData, d.Of 2 half (walls (sideOf s)) (Cut.raw ((dilDuo a x).1, nodeLine s 0 (dilDuo a x).2)) ∧ _
      obtain ⟨τ, hτ⟩ := move_list ha s ((initialList_spec h0).1 s)
      rw [hn, hl]
      exact ⟨MoT.S15A51.moveList ((a : ℂ)⁻¹) τ (initialList s x), hτ, (initialList_spec h0).2 s⟩
    · have hm := (h0 s).many
      have e := (initialList_dil ha h0 hd hl s).1
      unfold initialList at e
      simp only [List.length_nil, ite_true, Node.piece, Option.isSome_map, hn] at hm ⊢
      rw [e]; exact hm
    · intro t
      show 0 < len 2 t (chg 2 hWin (mulChart a) x.1) ∧ len 2 t (chg 2 hWin (mulChart a) x.1) < ⊤
      rw [len_dil_of_cov H.dil ha t]
      exact (h0 s).lens t
  · have he := bead_data_eq (first_bead_data_dil ha h0 hd hl s) σ hσ
    rw [hv, Option.map_some] at he
    obtain ⟨w, hw, hdata⟩ := Option.map_eq_some_iff.1 he.symm
    exact goodNode_of_duo_eq (congrArg Prod.snd hdata) (hg s σ w hw)

end CriticalFK.P728
#print axioms CriticalFK.P728.nodesGood_dil

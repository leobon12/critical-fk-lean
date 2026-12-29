import CriticalFK.P468ComponentBirth
import CriticalFK.P468Offspring

/-! Birth data of each rational-probe record. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open S05 hiding D
open P211 P212

theorem raw_born {d : MarkedD} {g : Geometry} {γ : ℝ} {j : ℕ} {ch : PinchDisk S05.D}
    (hd : P112.Marks d) (hg : P106.Gen g) (hj : rawCut γ d g j = some ch) :
    Born d g (ch.chart '' D) (birthTime d g (rationalPoint j)).toNNReal ∧
      ch.positive = decide (isPositiveBirth g (birthTime d g (rationalPoint j)).toNNReal) := by
  obtain ⟨hc, hidx, rfl⟩ := P100.raw_iff.1 hj
  refine ⟨?_, rfl⟩
  rw [rawCut_image hd ⟨hg.tame, hg.full0⟩ hj]
  let C := bornRegion d g (rationalPoint j)
  let s := (birthTime d g (rationalPoint j)).toNNReal
  have hcomp : IsComp (D \ parentTrace d g '' Icc 0 s) C :=
    ⟨_, connectedComponentIn_subset _ _ hc.2.2.1, rfl⟩
  refine ⟨by rw [← hidx]; exact hc.2.1, by rw [← hidx],
    by rw [← hidx]; exact hc.2.2.1, by rw [← hidx], hcomp, ?_, ?_⟩
  · intro r hr
    refine target_grow hd hg.tame r (P112.comp_conn hcomp) (fun x hx => ?_)
      ⟨_, hc.2.2.1, mem_before hr⟩
    have h := P112.comp_sub hcomp hx
    exact ⟨h.1, fun k => h.2 (image_mono (Icc_subset_Icc_right hr.le) k)⟩
  · exact disjoint_left.2 fun x hx hx' =>
      hc.2.2.2 (P112.comp_eq hcomp (P112.target_spec hd hg.tame s).1 hx hx')

theorem ma_image_injective {d : MarkedD} (hd : P112.Marks d) {A B : Set ℂ}
    (hA : A ⊆ H) (hB : B ⊆ H) (he : P114.Ma d '' A = P114.Ma d '' B) : A = B := by
  have hs : ∀ {A B : Set ℂ}, A ⊆ H → B ⊆ H → P114.Ma d '' A ⊆ P114.Ma d '' B → A ⊆ B := by
    intro A B hA hB hi z hz
    obtain ⟨w, hw, he⟩ := hi (mem_image_of_mem (P114.Ma d) hz)
    exact P114.ma_inj hd (show 0 ≤ w.im from (hB hw).le)
      (show 0 ≤ z.im from (hA hz).le) he ▸ hw
  exact Subset.antisymm (hs hA hB he.subset) (hs hB hA he.symm.subset)

end CriticalFK.P468

#print axioms CriticalFK.P468.raw_born

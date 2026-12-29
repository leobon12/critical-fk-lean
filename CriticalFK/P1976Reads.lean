import CriticalFK.P209SideOk
import CriticalFK.P211Prop
import CriticalFK.P201Loops
import CriticalFK.P1864Det

/-! P1976: the labels of the full layer are read from the field (`full_reads`), by the fibre law as in `P209.fibre_reads`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1976
open S10 hiding rationalPoint

/-- The layer with the field, as a node: the cell number i with its label. -/
def cellNode (i : ℕ) (q : Layer × Fld dWin) : HalfNode :=
  ⟨cell dWin q.1 i, q.1.label i / heightGap, restrictField (cell dWin q.1 i) q.2, true, true⟩

theorem cellNode_mean (i : ℕ) (q : Layer × Fld dWin) : (cellNode i q).mean * heightGap = q.1.label i := div_mul_cancel₀ _ (P202.heightGap_pos').ne'

def BadRead : Set (Layer × Fld dWin) :=
  {q | ¬ ∀ i, CellIndex dWin q.1 i → P211.Reads (cellNode i q).domain ((cellNode i q).mean * heightGap) (cellNode i q).field}

theorem cellNode_meas (i : ℕ) : P212.MNode (fun q : Layer × Fld dWin => q.2) (cellNode i) :=
  ⟨P209.meas_cell (U := fun _ : Layer × Fld dWin => dWin) (A := Prod.fst) measurable_const measurable_fst i,
    ((P202.measurable_label_apply i).comp measurable_fst).div_const _, measurable_const, measurable_const, fun _ => P202.cell_le' _ _ _, fun _ => rfl⟩

theorem badRead_meas : MeasurableSet BadRead := by
  have e : BadRead = ⋃ i, {q : Layer × Fld dWin | CellIndex dWin q.1 i} ∩
      {q | P211.Reads (cellNode i q).domain ((cellNode i q).mean * heightGap) (cellNode i q).field}ᶜ := by
    ext q; simp only [BadRead, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff]; push Not; rfl
  rw [e]
  exact MeasurableSet.iUnion fun i => (P202.meas_index dWin i).inter (P211.meas_reads measurable_snd (cellNode_meas i)).compl

theorem fibre_read {b : ℝ} {Q : Measure (Fld dWin)} {A : Layer} (hx : P202.Good dWin b Q A) : Q (Prod.mk A ⁻¹' BadRead) = 0 := by
  have h2 : ∀ᵐ h ∂Q, ∀ i, CellIndex dWin A i →
      P211.Reads (cellNode i (A, h)).domain ((cellNode i (A, h)).mean * heightGap) (cellNode i (A, h)).field := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : CellIndex dWin A i
    · have h3 : Q.map (restrictField (cell dWin A i)) = gffLaw (cell dWin A i) fun _ => A.label i := hx.2.2 i hi
      have h4 := P211.ae_reads (P202.admissible_of_dirichlet (hx.2.1 i hi)) (A.label i)
      rw [← h3] at h4
      refine (ae_of_ae_map (Lib.N2_3R.measurable_restrictField (P202.cell_le' _ _ _)).aemeasurable h4).mono fun h k _ => ?_
      rw [cellNode_mean]; exact k
    · exact ae_of_all _ fun _ h => absurd h hi
  exact ae_iff.1 h2

/-- **The label of every cell of the full layer is read from the field.** -/
theorem full_reads (c : ℝ) : ∀ᵐ h ∂gffLaw dWin fun _ => c * heightGap, ∀ i, CellIndex dWin (fullLayer dWin c h) i →
    P211.Reads (cell dWin (fullLayer dWin c h) i) ((fullLayer dWin c h).label i) (restrictField (cell dWin (fullLayer dWin c h) i) h) := by
  have ha := P201.U6_1a_new
  have hV := P1864.disk_dir
  have := P202.prob_pair ha hV (c * heightGap)
  have key : (gffLaw dWin fun _ => c * heightGap) {h | (P202.tv dWin (c * heightGap) h, h) ∈ BadRead} = 0 := by
    refine (P202.joint_apply ha hV (c * heightGap) badRead_meas).trans ?_
    refine (lintegral_eq_zero_iff ((Kernel.measurable_kernel_prodMk_left badRead_meas).comp measurable_snd)).2 ?_
    exact (P202.ae_good ha hV (c * heightGap)).mono fun x hx => fibre_read hx
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 key] with h hh i hi
  have h6 := not_not.1 hh i hi
  rw [cellNode_mean] at h6
  exact h6

end CriticalFK.P1976

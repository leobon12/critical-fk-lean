import CriticalFK.P38RecursiveLaw
import CriticalFK.P38LargeCell

/-! A fixed interior point belongs almost surely to a cell at every depth.
The one-layer statement is transferred from the terminal cells of the
level-line construction. Recursive transfer handles the random domains. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open S10

theorem ae_point_off_rootLayer (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), z ∉ (rootLayer U c k).trace := by
  obtain ⟨φ, hφ⟩ := P25.exists_chart hU
  obtain ⟨w, hw, hwz⟩ := hφ.2.surjOn hz
  let T := P25.T0 P201.q22
  let N := P25.Typed.Nf P201.q22 (P25.ty0 P201.q22)
  have hP := (P25.T0_ok P201.q22).prob
  have hR : P25.Rgn T.P (2 * P25.lm4) (2 * P25.lm4) (T.rg N) (T.vf N) :=
    P25.T0_rgn P201.q22
  have hl := P25.lm4_pos
  refine P25.Rgn.transfer hφ hU hR (by linarith) (by linarith)
    (by rw [P25.gap_eq]; linarith)
    c (by simpa only [P25.gap_eq] using rootLayer_map hF hU c)
    (p := fun A => z ∉ A.trace)
    (fun A A' he _ hn => he ▸ hn) ?_
  filter_upwards [(P25.T0_typed P201.q22).ae_rg (P25.T0_ok P201.q22) hw] with ω hω
  rw [P25.mkL_trace hφ (hR.op ω) (hR.sub ω)]
  exact fun hn => hn.2 ⟨w, hω, hwz⟩

def HasPointChild (z : ℂ) (U : Window) (c : ℝ) (h : Fld U) : Prop :=
  z ∈ points U → ∃ i, z ∈ points (cell U (rootLayer U c h) i)

theorem measurable_hasPointChild (hF : TwoValuedFamilySpec twoValuedFamily) (z : ℂ) :
    MeasurableLocalProperty (HasPointChild z) := by
  intro V
  have hle : MeasurableSet {p : Window × ℝ × Fld V | p.1 ≤ V} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window V)
  have hz : MeasurableSet {p : Window × ℝ × Fld V | z ∈ points p.1} :=
    (measurable_fst.prodMk measurable_const) MoT.S05M2.meas_mem
  have hm : Measurable (fun p : Window × ℝ × Fld V =>
      ((p.1, P202.firstLayer V p), z)) :=
    (measurable_fst.prodMk (P202.measurable_firstLayer hF V)).prodMk measurable_const
  have hi := MeasurableSet.iUnion fun i => hm (P202.measurableSet_mem_cell i)
  convert hle.inter (hz.compl.union hi) using 1
  ext p
  by_cases hp : p.1 ≤ V
  · simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_ofPred_eq, hp,
      true_and, mem_iUnion, mem_preimage, P202.firstLayer_of_le hp,
      HasPointChild, rootLayer, imp_iff_not_or]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

theorem ae_hasPointChild (hF : TwoValuedFamilySpec twoValuedFamily) (z : ℂ)
    (U : Window) (hU : P25.BoundedDisk U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), HasPointChild z U c k := by
  by_cases hz : z ∈ points U
  · filter_upwards [ae_point_off_rootLayer hF hU c hz] with k hk _
    exact P202.exists_cell ⟨hz, hk⟩
  · exact ae_of_all _ fun _ hz' => False.elim (hz hz')

theorem ae_point_child_at_every_node (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) (z : ℂ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ s, ActiveNode U c k s →
      z ∈ points (nodeState U c k s).1 →
      ∃ i, ActiveNode U c k (i :: s) ∧ z ∈ points (nodeState U c k (i :: s)).1 := by
  filter_upwards [ae_all_node_properties hF (measurable_hasPointChild hF z)
    (ae_hasPointChild hF z) hU c] with k hk s hs hz
  obtain ⟨i, hi⟩ := hk s hs hz
  exact ⟨i, ⟨hs, P202.index_of_mem hi⟩, hi⟩

theorem point_node_exists_at_depth {U : Window} {c : ℝ} {k : Fld U} {z : ℂ}
    (hz : z ∈ points U)
    (hc : ∀ s, ActiveNode U c k s → z ∈ points (nodeState U c k s).1 →
      ∃ i, ActiveNode U c k (i :: s) ∧ z ∈ points (nodeState U c k (i :: s)).1) :
    ∀ n : ℕ, ∃ s : List ℕ, s.length = n ∧ ActiveNode U c k s ∧
      z ∈ points (nodeState U c k s).1 := by
  intro n
  induction n with
  | zero => exact ⟨[], rfl, trivial, hz⟩
  | succ n ih =>
    obtain ⟨s, hlen, hs, hzs⟩ := ih
    obtain ⟨i, hi, hzi⟩ := hc s hs hzs
    exact ⟨i :: s, by simp only [List.length_cons, hlen], hi, hzi⟩

theorem ae_point_node_at_depth (hF : TwoValuedFamilySpec twoValuedFamily)
    {U : Window} (hU : P25.BoundedDisk U) (c : ℝ) {z : ℂ} (hz : z ∈ points U) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∀ n : ℕ, ∃ s : List ℕ,
      s.length = n ∧ ActiveNode U c k s ∧ z ∈ points (nodeState U c k s).1 := by
  filter_upwards [ae_point_child_at_every_node hF hU c z] with k hk
  exact point_node_exists_at_depth hz hk

#print axioms ae_point_off_rootLayer
#print axioms ae_point_node_at_depth

end CriticalFK.P38

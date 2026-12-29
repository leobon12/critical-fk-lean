import CriticalFK.P214Cov
import CriticalFK.P214Survive
import CriticalFK.S10StatementsEnergy

/-! E6.2 read in a Jordan window: the half-layer of the window is the image of the half-layer of the disk (covariance and
the uniqueness of U6.1a), so a large cell of the window is a large cell of the chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P214
open S10

variable {f : ℂ → ℂ} {U : Window}

theorem cell_trace {U : Window} {A B : Layer} (h : A.trace = B.trace) (i : ℕ) :
    cell U A i = cell U B i ∧ (CellIndex U A i ↔ CellIndex U B i) := by
  have h1 : rawCell U A i = rawCell U B i := by unfold rawCell; rw [h]
  have h2 : CellIndex U A i ↔ CellIndex U B i := by unfold CellIndex; rw [h1, h]
  refine ⟨?_, h2⟩
  unfold cell
  rw [h1]
  by_cases h3 : CellIndex U A i
  · rw [ite_eq_left h3, ite_eq_left (h2.1 h3)]
  · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h2.2 h4)]

/-- The half-layer of the window has the trace of the pushed half-layer. -/
theorem half_push (h1 : U6_1a) (hf : JordanConformalMap f U) (m : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => m * heightGap), Neat (halfLayer dWin m (back hf k)) ∧
      (push f (halfLayer dWin m (back hf k))).trace = (halfLayer U m k).trace := by
  have hD : IsDirichletDomain dWin := round_isDirichletDomain
  have hUD : IsDirichletDomain U := (dirichlet_of_jordan hf.1).1
  have hF : TwoValuedMap dWin (m * heightGap) heightGap heightGap (halfLayer dWin m) :=
    h1.1.1 dWin hD _ _ _ heightGap_pos heightGap_pos (by linarith)
  have hG := push_map hf hF
  have h2 := (h1.2.1 U hUD (m * heightGap) heightGap heightGap heightGap_pos heightGap_pos (by linarith)).2 _ hG.2
  have h3 := ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable h2
  have h4 := ae_of_ae_map (measurable_id.prodMk hF.1).aemeasurable hF.2.2.2.1
  rw [← back_law hf (m * heightGap)] at h4
  have h5 := ae_of_ae_map (measurable_back hf).aemeasurable h4
  filter_upwards [h3, h5] with k h6 h7
  exact ⟨neat_of h7.1, h6.1⟩

/-- A large cell of the image is the image of a large cell. -/
theorem large_of_push (hf : JordanConformalMap f U) {A : Layer} (hA : Neat A) {i : ℕ} (hi : CellIndex U (push f A) i)
    {r : ℝ} (hr : r < Metric.diam (closure (points (cell U (push f A) i)))) :
    ∃ j, CellIndex dWin A j ∧ r < Metric.diam (f '' closure (points (cell dWin A j))) := by
  have hz : Function.invFunOn f D (rationalPoint i) ∈ points dWin \ A.trace :=
    image_off hf hA ▸ mem_image_of_mem _ hi.1
  obtain ⟨j, hj⟩ := P202.exists_cell hz
  have hJ := P202.index_of_mem hj
  refine ⟨j, hJ, ?_⟩
  have e1 : points (cell U (push f A) i) = f '' points (cell dWin A j) := by
    rw [P202.points_cell hi, ← image_comp hf hA hi.1, P202.points_cell hJ]
    rw [P202.points_cell hJ] at hj
    rw [connectedComponentIn_eq hj]
  have hsub : points (cell dWin A j) ⊆ cD := fun z hz' => by
    have h1 := P202.cell_le' dWin A j hz'
    have h2 : z ∈ points dWin := h1
    rw [points_dWin] at h2; exact Metric.ball_subset_closedBall h2
  have hcl : closure (points (cell dWin A j)) ⊆ cD := closure_minimal hsub Metric.isClosed_closedBall
  have hK : IsCompact (closure (points (cell dWin A j))) :=
    (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hcl
  have e2 : closure (f '' points (cell dWin A j)) ⊆ f '' closure (points (cell dWin A j)) :=
    closure_minimal (image_mono subset_closure) (hK.image_of_continuousOn ((contc hf).mono hcl)).isClosed
  rw [e1] at hr
  exact hr.trans_le (Metric.diam_mono e2 (hK.image_of_continuousOn ((contc hf).mono hcl)).isBounded)

/-- **E6.2 in every Jordan window.** -/
theorem window_bound (h1 : U6_1a) (h2 : E6_2) : ∃ A : ℝ, 0 < A ∧ ∀ U : Window, IsJordanWindow U → ∀ m r : ℝ, 0 < r →
    (gffLaw U fun _ => m * heightGap) {k | ∃ i, CellIndex U (halfLayer U m k) i ∧
      r < Metric.diam (closure (points (cell U (halfLayer U m k) i)))} ≤
        ENNReal.ofReal A / ENNReal.ofReal (r ^ 2) * volume (points U) := by
  obtain ⟨A, hA, h3⟩ := h2
  refine ⟨A, hA, fun U hU m r hr => ?_⟩
  obtain ⟨f, hf⟩ := exists_jordanMap hU
  have h4 : (gffLaw U fun _ => m * heightGap) {k | ∃ i, CellIndex U (halfLayer U m k) i ∧
      r < Metric.diam (closure (points (cell U (halfLayer U m k) i)))} ≤
      (gffLaw U fun _ => m * heightGap) (back hf ⁻¹' {h | LargeCell f r m h}) := by
    refine measure_mono_ae ?_
    filter_upwards [half_push h1 hf m] with k hk
    rintro ⟨i, hi, hd⟩
    obtain ⟨e1, e2⟩ := cell_trace (U := U) hk.2 i
    rw [← e1] at hd
    exact large_of_push hf hk.1 (e2.2 hi) hd
  refine h4.trans ((Measure.le_map_apply (measurable_back hf).aemeasurable _).trans ?_)
  rw [back_law hf]
  refine (((h3 U f hf).2 m r hr).trans (min_le_right _ _)).trans (le_of_eq ?_)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]

end CriticalFK.P214

#print axioms CriticalFK.P214.window_bound

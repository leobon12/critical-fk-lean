import CriticalFK.P212Choice
import CriticalFK.P212Invariance
import CriticalFK.P214Push
import CriticalFK.S10Checks

/-! P212: the boundary avoidance of the full layer (`RimAvoidance`), without a literature theorem.
Every cell of the full layer of one return touches its rim only in a proper closed part; by conformal
invariance the same part, rotated, holds for the disk; finitely many rotations leave nothing. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P212
open S10

/-- Almost surely the cells of the full layer touch the rim only in `E`. -/
def Touch (U : Window) (c : ℝ) (E : Set ℂ) : Prop :=
  ∀ᵐ k ∂gffLaw U (fun _ => c * heightGap), ∀ n, CellIndex U (fullLayer U c k) n →
    closure (points (cell U (fullLayer U c k) n)) ∩ frontier (points U) ⊆ E

theorem index_congr {U : Window} {A B : Layer} (h : A.trace = B.trace) (n : ℕ) :
    CellIndex U A n ↔ CellIndex U B n := by unfold CellIndex rawCell; rw [h]

theorem cell_congr {U : Window} {A B : Layer} (h : A.trace = B.trace) (n : ℕ) :
    cell U A n = cell U B n := by unfold cell CellIndex rawCell; rw [h]

theorem dir_disk : IsDirichletDomain dWin := isDirichlet_of_jordan round_isJordanWindow

theorem trace_full (h1 : U6_1a) {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c * heightGap), Inside (fullLayer dWin c (pull (conf hf) k)) ∧
      (fullLayer U c k).trace = (pushL f (fullLayer dWin c (pull (conf hf) k))).trace := by
  have h0 := P202.heightGap_pos'
  exact trace_push h1 hf dir_disk (isDirichlet_of_jordan hf.1) (by linarith) (by linarith) (by linarith)

theorem fr_disk : frontier (points dWin) = Metric.sphere (0 : ℂ) 1 := by rw [pD, frontier_D]

theorem cell_in_disk (A : Layer) (m : ℕ) : closure (points (cell dWin A m)) ⊆ closure D := by
  have h := P202.cell_le' dWin A m
  have h2 : points (cell dWin A m) ⊆ points dWin := h
  rw [pD] at h2
  exact closure_mono h2

/-- From a Jordan domain to the disk. -/
theorem touch_down (h1 : U6_1a) {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U) {c : ℝ} {E : Set ℂ}
    (h : Touch U c E) : Touch dWin c (f ⁻¹' E) := by
  have h2 := ae_pull (conf_back hf) (P202.admissible_of_dirichlet dir_disk) (h.and (trace_full h1 hf c))
  filter_upwards [h2] with T hT m hm ζ hζ
  obtain ⟨ha, hA, ht⟩ := hT
  rw [pull_pull (conf hf) (conf_back hf) (back_left hf)] at hA ht
  obtain ⟨n, hn, he⟩ := push_cell hf hA hm
  have := ha n ((index_congr ht n).2 hn)
  rw [cell_congr ht, he] at this
  refine this ⟨?_, ?_⟩
  · exact (hf.2.2.2.2.1.mono (cell_in_disk _ _)).image_closure ⟨ζ, hζ.1, rfl⟩
  · rw [← image_circle hf]; exact ⟨ζ, fr_disk ▸ hζ.2, rfl⟩

/-- From the disk to a Jordan domain. -/
theorem touch_up (h1 : U6_1a) {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U) {c : ℝ} {E : Set ℂ}
    (h : Touch dWin c E) : Touch U c (f '' E) := by
  have h2 := ae_pull (conf hf) (P202.admissible_of_dirichlet (isDirichlet_of_jordan hf.1)) h
  filter_upwards [h2, trace_full h1 hf c] with k ha hk n hn w hw
  obtain ⟨hA, ht⟩ := hk
  obtain ⟨m, hm, he, -⟩ := cell_push hf hA ((index_congr ht n).1 hn)
  rw [cell_congr ht, he] at hw
  have hsub := cell_in_disk (fullLayer dWin c (pull (conf hf) k)) m
  have hcl : IsClosed (f '' closure (points (cell dWin (fullLayer dWin c (pull (conf hf) k)) m))) := by
    refine (IsCompact.image_of_continuousOn ?_ (hf.2.2.2.2.1.mono hsub)).isClosed
    refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure ?_
    rw [← closure_D]; exact hsub
  obtain ⟨ζ, hζ, rfl⟩ := closure_minimal (image_mono subset_closure) hcl hw.1
  have h3 := hw.2
  rw [← image_circle hf] at h3
  obtain ⟨ξ, hξ, e⟩ := h3
  have : ξ = ζ := hf.2.2.2.2.2 (closure_D ▸ Metric.sphere_subset_closedBall hξ) (hsub hζ) e
  subst this
  exact ⟨ξ, ha m hm ⟨hζ, by rw [fr_disk]; exact hξ⟩, rfl⟩

/-- The rotations of the disk. -/
theorem rot (u : ℂ) (hu : ‖u‖ = 1) : JordanConformalMap (fun z => u * z) dWin := by
  have h0 : u ≠ 0 := fun h => by simp [h] at hu
  have hb : BijOn (fun z => u * z) D D := by
    refine ⟨fun z hz => ?_, (mul_right_injective₀ h0).injOn, fun z hz => ⟨u⁻¹ * z, ?_, ?_⟩⟩
    · exact mem_ball_zero_iff.2 (by rw [norm_mul, hu, one_mul]; exact mem_ball_zero_iff.1 hz)
    · exact mem_ball_zero_iff.2 (by rw [norm_mul, norm_inv, hu, inv_one, one_mul]; exact mem_ball_zero_iff.1 hz)
    · show u * (u⁻¹ * z) = z
      rw [mul_inv_cancel_left₀ h0]
  refine ⟨round_isJordanWindow, (differentiable_id.const_mul u).differentiableOn, fun z _ => ?_, ?_,
    (continuous_const.mul continuous_id).continuousOn, (mul_right_injective₀ h0).injOn⟩
  · have : deriv (fun z => u * z) z = u := by
      simp
    rw [this]; exact h0
  · rw [pD]; exact hb

/-- A proper closed set of contacts is no set of contacts. -/
theorem touch_none (h1 : U6_1a) {c : ℝ} {E : Set ℂ} (hE : IsClosed E) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) 1) (hn : ζ ∉ E) (h : Touch dWin c E) : Touch dWin c ∅ := by
  have hz1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
  let O : Metric.sphere (0 : ℂ) 1 → Set ℂ := fun u => (fun z => (u : ℂ) * z) ⁻¹' Eᶜ
  have hO : ∀ u, IsOpen (O u) := fun u => hE.isOpen_compl.preimage (continuous_const.mul continuous_id)
  have hcov : Metric.sphere (0 : ℂ) 1 ⊆ ⋃ u, O u := fun z hz => by
    have hz2 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz2
    refine mem_iUnion.2 ⟨⟨ζ * z⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_mul, norm_inv, hz1, hz2]; norm_num)⟩, ?_⟩
    show ζ * z⁻¹ * z ∉ E
    rwa [inv_mul_cancel_right₀ hz0]
  obtain ⟨t, ht⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover O hO hcov
  have ha : ∀ᵐ k ∂gffLaw dWin (fun _ => c * heightGap), ∀ u : t, ∀ n, CellIndex dWin (fullLayer dWin c k) n →
      closure (points (cell dWin (fullLayer dWin c k) n)) ∩ frontier (points dWin) ⊆
        (fun z => (u.1.1 : ℂ) * z) ⁻¹' E :=
    ae_all_iff.2 fun u => touch_down h1 (rot u.1.1 (mem_sphere_zero_iff_norm.1 u.1.2)) h
  filter_upwards [ha] with k hk n hn z hz
  have hz2 : z ∈ Metric.sphere (0 : ℂ) 1 := fr_disk ▸ hz.2
  obtain ⟨u, hut, hu⟩ := mem_iUnion₂.1 (ht hz2)
  exact hu (hk ⟨u, hut⟩ n hn hz)

/-- What has to be shown for one Jordan domain only. -/
theorem rim_of_one (h1 : U6_1a) {c : ℝ} {C : Window} {E : Set ℂ} (hC : IsJordanWindow C) (hE : IsClosed E)
    {ζ : ℂ} (hζ : ζ ∈ frontier (points C)) (hn : ζ ∉ E) (h : Touch C c E) {U : Window}
    (hU : IsJordanWindow U) : ∀ᵐ k ∂gffLaw U (fun _ => c * heightGap), ∀ n,
      CellIndex U (fullLayer U c k) n → closure (points (cell U (fullLayer U c k) n)) ⊆ points U := by
  obtain ⟨f, hf⟩ := P214.exists_jordanMap hC
  obtain ⟨g, hg⟩ := P214.exists_jordanMap hU
  rw [← image_circle hf] at hζ
  obtain ⟨ξ, hξ, rfl⟩ := hζ
  have h2 : Touch dWin c (Metric.sphere (0 : ℂ) 1 ∩ f ⁻¹' E) :=
    (touch_down h1 hf h).mono fun k hk n hn z hz => ⟨fr_disk ▸ hz.2, hk n hn hz⟩
  have hcl : IsClosed (Metric.sphere (0 : ℂ) 1 ∩ f ⁻¹' E) :=
    (hf.2.2.2.2.1.mono (closure_D ▸ Metric.sphere_subset_closedBall)).preimage_isClosed_of_isClosed
      Metric.isClosed_sphere hE
  have h3 := touch_up h1 hg (touch_none h1 hcl hξ (fun h => hn h.2) h2)
  rw [image_empty] at h3
  filter_upwards [h3] with k hk n hn z hz
  by_contra hzU
  exact hk n hn ⟨hz, mem_fr.2 ⟨closure_mono (P202.cell_le' _ _ _) hz, hzU⟩⟩

end CriticalFK.P212

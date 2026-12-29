import CriticalFK.P212Rim
import CriticalFK.P201Main

/-! P460: the rotation argument of `P212Rim`, from the clauses of `S43.U6_1a` on two-valued sets only (`P201.TV`). The proofs of
`P212.trace_push`, `trace_full`, `touch_down`, `touch_none` are copied: they are stated there for `S10.U6_1a`, which says more. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P460
open S10 P212

/-- **Conformal invariance.** For almost every field on `U` the trace on `U` is the image of the
trace on the disk. -/
theorem trace_push (h1 : P201.TV) {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U) (hDd : IsDirichletDomain dWin)
    (hUd : IsDirichletDomain U) {m a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ k ∂gffLaw U (fun _ => m), Inside (twoValued dWin m a b (pull (conf hf) k)) ∧
      (twoValued U m a b k).trace = (pushL f (twoValued dWin m a b (pull (conf hf) k))).trace := by
  have hF := (h1.2 dWin hDd m a b ha hb hab).1
  have hU := P202.admissible_of_dirichlet hUd
  have hG := push_map hf (P202.admissible_of_dirichlet hDd) hU hF
  have h := ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable
    ((h1.2 U hUd m a b ha hb hab).2 _ hG.2)
  filter_upwards [h, ae_pull (conf hf) hU (map_spec hF).1] with k hk hi
  exact ⟨inside_of_valid hi.1, hk.1.symm⟩

theorem trace_full (h1 : P201.TV) {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c * heightGap), Inside (fullLayer dWin c (pull (conf hf) k)) ∧
      (fullLayer U c k).trace = (pushL f (fullLayer dWin c (pull (conf hf) k))).trace := by
  have h0 := P202.heightGap_pos'
  exact trace_push h1 hf dir_disk (isDirichlet_of_jordan hf.1) (by linarith) (by linarith) (by linarith)

/-- From a Jordan domain to the disk. -/
theorem touch_down (h1 : P201.TV) {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U) {c : ℝ} {E : Set ℂ}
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

/-- A proper closed set of contacts is no set of contacts. -/
theorem touch_none (h1 : P201.TV) {c : ℝ} {E : Set ℂ} (hE : IsClosed E) {ζ : ℂ}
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

end CriticalFK.P460

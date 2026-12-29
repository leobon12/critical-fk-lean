import CriticalFK.P461Arc
import CriticalFK.P461Lift
import CriticalFK.P461Own

/-! P461, part 16: the loop in the chart of its piece; earlier loops do not meet the arc. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal
open QuantumZipper (H Hbar)
namespace CriticalFK.P461
open S05 S44

namespace Good
variable {h : IGBlueprint.HField} (G : Good h) {A : Set ℂ} {Q : ℂ → ℂ} {u : ℝ → ℝ≥0} {τ : ℝ} (C : Chrt h A Q u τ)
include G C

/-- The parameter of a trunk point in the open half-plane. -/
theorem real_param {y : ℂ} (hy : y ∈ Hbar) {v : ℝ≥0} (he : Q y = trunkAt h v) (hH : trunkAt h v ∈ H) :
    ∃ x : ℝ, y = x ∧ 0 < τ * x ∧ u x = v := by
  have h0 : y.im = 0 := by
    by_contra hne
    have h1 : y ∈ H := lt_of_le_of_ne hy (Ne.symm hne)
    exact C.free v (he ▸ C.img ▸ mem_image_of_mem Q h1)
  have h1 : y = (y.re : ℂ) := Complex.ext (by simp) (by simpa using h0)
  have h2 : 0 < τ * y.re := by
    by_contra hle
    have h3 := C.other y.re (not_lt.1 hle)
    rw [← h1, he] at h3
    exact (ne_of_gt (show 0 < (trunkAt h v).im from hH)) h3
  refine ⟨y.re, h1, h2, G.inj ?_⟩
  rw [← C.ray _ h2, ← h1, he]

theorem base {n : ℕ} (hn : Met h n) (hA : filling h n ⊆ A) : ∃ (ψ : ℂ → ℂ) (x0 : ℝ), MapsTo ψ (closedBall 0 1) Hbar ∧
    (∀ ζ ∈ closedBall (0 : ℂ) 1, Q (ψ ζ) = loopChart h n ζ) ∧ 0 < τ * x0 ∧ u x0 = contact h n ∧ Hang (hung τ x0 ψ (startPt h n)) := by
  have J := G.jor n hn
  obtain ⟨ψ, h1, h2, h3, h4⟩ := C.lift J hA (G.pos n hn)
  have ha := G.startPt_norm hn
  have hacb : startPt h n ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 ha.le
  have he : Q (ψ (startPt h n)) = trunkAt h (contact h n) := (h3 _ hacb).trans (G.startPt_eq hn)
  obtain ⟨x0, hx0, hx1, hx2⟩ := G.real_param C (h2 hacb) he (G.ring_H hn (G.contact_mem hn))
  refine ⟨ψ, x0, h2, h3, hx1, hx2, hang_hung C.sgn ha h1 (fun ζ hζ ξ hξ hh => J.inj hζ hξ ?_) h4 (fun ζ hζ => ?_) hx0⟩
  · rw [← h3 ζ hζ, ← h3 ξ hξ, hh]
  · refine C.mem_H (h2 (ball_subset_closedBall hζ)) ?_
    rw [h3 ζ (ball_subset_closedBall hζ)]
    exact hA (J.img ▸ mem_image_of_mem _ hζ)

/-- **An earlier small loop does not meet a set at the right of the contact.** -/
theorem off_old {n m : ℕ} (hn : Met h n) (hm : Met h m) (hlt : contact h m < contact h n) {ψ : ℂ → ℂ} {x0 : ℝ}
    (hψ : ∀ ζ ∈ closedBall (0 : ℂ) 1, Q (ψ ζ) = loopChart h n ζ) (hx0 : 0 < τ * x0) (hux : u x0 = contact h n) {ρ0 δ3 : ℝ} {z0 : ℂ}
    (hpl : ∀ N : Set ℂ, IsPreconnected N → N ⊆ Hbar → (∀ r ∈ Icc (1 / 2 : ℝ) 1, hung τ x0 ψ (startPt h n) r ∉ N) → N ⊆ ball 0 ρ0 →
      (∃ x : ℝ, 0 < x ∧ (x : ℂ) ∈ N) → ∀ x : ℝ, x < 0 → (x : ℂ) ∉ N)
    (hland : ∀ N ⊆ Hbar, IsPreconnected N → (∀ w ∈ N, dist (Q w) z0 < δ3) → ∀ a ∈ N, ∀ b ∈ N, dist a b ≤ ρ0 / 2)
    {N0 : Set ℂ} (hNc : IsPreconnected N0) (hNH : N0 ⊆ Hbar) (hNb : N0 ⊆ ball 0 (ρ0 / 2))
    (hNs : ∀ r ∈ Icc (1 / 2 : ℝ) 1, hung τ x0 ψ (startPt h n) r ∉ N0) (hNx : ∃ x : ℝ, 0 < x ∧ (x : ℂ) ∈ N0)
    {z : ℂ} (hz : z ∈ N0) (hzH : z ∈ H) (hzm : Q (bk τ x0 z) ∈ ring h m) (hsm : ∀ w ∈ closure (filling h m), dist w z0 < δ3) : False := by
  have hτ := C.sgn
  have hbH : bk τ x0 z ∈ H := hzH
  have hwA : Q (bk τ x0 z) ∈ A := C.img ▸ mem_image_of_mem Q hbH
  have J := G.jor m hm
  have hsub : filling h m ⊆ A := by
    refine C.comp _ J.isConnected.isPreconnected (subset_closure.trans (G.pos m hm)) (fun v => G.off m hm v) ?_
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 (ring_sub hzm) A C.openA hwA
    exact ⟨w, hw', hw⟩
  obtain ⟨ψm, m1, m2, m3, -⟩ := C.lift J hsub (G.pos m hm)
  have hsph : ∀ w ∈ ring h m, ∃ ζ ∈ closedBall (0 : ℂ) 1, loopChart h m ζ = w := fun w hw => by
    unfold ring at hw; rw [J.frontier_eq] at hw
    obtain ⟨ζ, hζ, he⟩ := hw
    exact ⟨ζ, sphere_subset_closedBall hζ, he⟩
  set M := ψm '' closedBall 0 1 with hM
  have hMc : IsPreconnected M := (convex_closedBall _ _).isPreconnected.image _ m1
  have hMd := hland M (by rintro _ ⟨ζ, hζ, rfl⟩; exact m2 hζ) hMc (by
    rintro _ ⟨ζ, hζ, rfl⟩; rw [m3 ζ hζ]; exact hsm _ (J.closure_eq ▸ mem_image_of_mem _ hζ))
  have hbM : bk τ x0 z ∈ M := by
    obtain ⟨ζ1, hζ1, he1⟩ := hsph _ hzm
    have h1 : Q (ψm ζ1) = Q (bk τ x0 z) := (m3 ζ1 hζ1).trans he1
    have h2 : ψm ζ1 ∈ H := C.mem_H (m2 hζ1) (h1 ▸ hwA)
    exact ⟨ζ1, hζ1, C.inj h2 hbH h1⟩
  have hzM : z ∈ fw τ x0 '' M := ⟨_, hbM, fw_bk hτ z⟩
  obtain ⟨ζ2, hζ2, he2⟩ := hsph _ (G.contact_mem hm)
  obtain ⟨x, hx, hx1, hx2⟩ := G.real_param C (m2 hζ2) ((m3 ζ2 hζ2).trans he2) (G.ring_H hm (G.contact_mem hm))
  have hxlt : τ * x < τ * x0 := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.1 hle) with h1 | h1
    · have h3 : x0 = x := by
        have := congrArg (fun y => τ * y) h1
        simpa [← mul_assoc, sq_sgn hτ] using this
      rw [← hx2, ← hux, h3] at hlt; exact lt_irrefl _ hlt
    · have h3 := C.mono x0 x hx0 hx1 h1
      rw [hx2, hux] at h3; exact lt_asymm hlt h3
  refine hpl (N0 ∪ fw τ x0 '' M) (IsPreconnected.union z hz hzM hNc (hMc.image _ continuous_fw.continuousOn)) (union_subset hNH ?_)
    (fun r hr hmem => ?_) (union_subset (hNb.trans (ball_subset_ball ?_)) ?_) ?_ (τ * x - τ * x0) (by linarith)
    (Or.inr ⟨ψm ζ2, mem_image_of_mem _ hζ2, by rw [hx, fw_real]⟩)
  · rintro _ ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩; exact m2 hζ
  · rcases hmem with h1 | ⟨_, ⟨ζ, hζ, rfl⟩, h1⟩
    · exact hNs r hr h1
    · have hrcb : (r : ℂ) ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2]
      have hp := param_mem hτ (G.startPt_norm hn) hrcb
      have h2 : ψm ζ = ψ (startPt h n * cj τ r) := by
        rw [← bk_fw hτ (x0 := x0) (ψm ζ), h1, hung, bk_fw hτ]
      have h3 : loopChart h m ζ = loopChart h n (startPt h n * cj τ r) := by rw [← m3 ζ hζ, h2, hψ _ hp]
      have hne : m ≠ n := fun he => by rw [he] at hlt; exact lt_irrefl _ hlt
      refine disjoint_left.1 (G.disj m n hm hn hne) (J.closure_eq ▸ mem_image_of_mem _ hζ) ?_
      rw [h3, (G.jor n hn).closure_eq]
      exact mem_image_of_mem _ hp
  · have := (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 (hNb hz)); linarith
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff]
    have h1 := hMd y hy _ hbM
    rw [← dist_fw hτ (x0 := x0), fw_bk hτ, dist_eq_norm] at h1
    have h2 := mem_ball_zero_iff.1 (hNb hz)
    calc ‖fw τ x0 y‖ = ‖(fw τ x0 y - z) + z‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < ρ0 := by linarith
  · obtain ⟨x, h1, h2⟩ := hNx; exact ⟨x, h1, Or.inl h2⟩

end Good
end CriticalFK.P461

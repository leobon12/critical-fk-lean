import MoT.S13KA
import Mathlib.Analysis.Complex.Schwarz

/-! P290, 6: holomorphic maps `H → H` which carry an open ray into itself and converge on `H`, converge at each point of the ray. By reflection
the maps extend to a disk about the point with values off the opposite closed ray; the square root makes them bounded, and Schwarz's lemma
makes them equicontinuous. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology Complex Function
open QuantumZipper QuantumZipper.CA QuantumZipper.CA.Kernel

namespace CriticalFK.P290

/-- `σ = 1` or `σ = -1`: the ray `σ x > 0`. -/
structure RayMap (σ : ℝ) (g : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ g H
  maps : MapsTo g H H
  cont : ContinuousOn g (H ∪ {z : ℂ | z.im = 0 ∧ 0 < σ * z.re})
  ray : ∀ z : ℂ, z.im = 0 → 0 < σ * z.re → (g z).im = 0 ∧ 0 < σ * (g z).re

/-- Square root and Cayley map. -/
def disc (σ : ℝ) (w : ℂ) : ℂ := (((σ : ℂ) * w) ^ (1 / 2 : ℂ) - 1) / (((σ : ℂ) * w) ^ (1 / 2 : ℂ) + 1)

theorem sqrt_re {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (1 / 2 : ℂ)).re := by
  have h0 : w ≠ 0 := slitPlane_ne_zero hw
  rw [cpow_def_of_ne_zero h0, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (log w * (1 / 2)).im = w.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, im_mul_ofReal, log_im]; ring
  rw [e]
  have h1 := neg_pi_lt_arg w
  have h2 := lt_of_le_of_ne (arg_le_pi w) (mem_slitPlane_iff_arg.1 hw).1
  constructor <;> linarith

theorem disc_lt {σ : ℝ} {w : ℂ} (hw : (σ : ℂ) * w ∈ slitPlane) : ‖disc σ w‖ < 1 := by
  have h := sqrt_re hw
  set u := ((σ : ℂ) * w) ^ (1 / 2 : ℂ)
  have hn : u + 1 ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith
  unfold disc
  rw [norm_div, div_lt_one (norm_pos_iff.2 hn), ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, add_re, one_re, sub_im, add_im, one_im]
  nlinarith

theorem disc_diff {σ : ℝ} {g : ℂ → ℂ} {s : Set ℂ} (hg : DifferentiableOn ℂ g s) (h : ∀ z ∈ s, (σ : ℂ) * g z ∈ slitPlane) :
    DifferentiableOn ℂ (fun z => disc σ (g z)) s := by
  have h1 : DifferentiableOn ℂ (fun z => ((σ : ℂ) * g z) ^ (1 / 2 : ℂ)) s := fun z hz =>
    ((hg z hz).const_mul _).cpow_const (h z hz)
  refine (h1.sub_const _).div (h1.add_const _) fun z hz h0 => ?_
  have := congrArg re h0
  have h2 := sqrt_re (h z hz)
  simp only [add_re, one_re, zero_re] at this
  linarith

theorem disc_cont {σ : ℝ} {w : ℂ} (h : (σ : ℂ) * w ∈ slitPlane) : ContinuousAt (disc σ) w := by
  have := (disc_diff (σ := σ) (g := id) (s := {z | (σ : ℂ) * z ∈ slitPlane}) differentiableOn_id fun z hz => hz) w h
  exact (this.differentiableAt ((isOpen_slitPlane.preimage (continuous_const.mul continuous_id)).mem_nhds h)).continuousAt

/-- The inverse. -/
theorem disc_inv {σ : ℝ} (hσ : σ * σ = 1) {w : ℂ} (hw : (σ : ℂ) * w ∈ slitPlane) : disc σ w ≠ 1 ∧
    w = (σ : ℂ) * ((1 + disc σ w) / (1 - disc σ w)) ^ 2 := by
  have h := sqrt_re hw
  have hsq : (((σ : ℂ) * w) ^ (1 / 2 : ℂ)) ^ 2 = (σ : ℂ) * w := by
    rw [← cpow_nat_mul]; norm_num
  set u := ((σ : ℂ) * w) ^ (1 / 2 : ℂ) with hu
  have hn : u + 1 ≠ 0 := fun h0 => by have := congrArg re h0; simp at this; linarith
  have e : 1 - disc σ w = 2 / (u + 1) := by unfold disc; rw [← hu]; field_simp; ring
  have e' : 1 + disc σ w = 2 * u / (u + 1) := by unfold disc; rw [← hu]; field_simp; ring
  have hne : (2 : ℂ) / (u + 1) ≠ 0 := div_ne_zero two_ne_zero hn
  refine ⟨fun h1 => hne (by rw [← e, h1, sub_self]), ?_⟩
  rw [e, e', show 2 * u / (u + 1) / (2 / (u + 1)) = u by field_simp, hsq, ← mul_assoc, ← ofReal_mul, hσ, ofReal_one, one_mul]

variable {σ : ℝ}

/-- The reflected map in the disk of radius `|x|` about `x`. -/
theorem RayMap.ext (hσ : σ * σ = 1) {g : ℂ → ℂ} (h : RayMap σ g) {x : ℝ} (hx : 0 < σ * x) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x : ℂ) |x|) ∧ (∀ z ∈ ball (x : ℂ) |x|, 0 ≤ z.im → G z = g z) ∧
      ∀ z ∈ ball (x : ℂ) |x|, (σ : ℂ) * G z ∈ slitPlane := by
  have h1 : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.1 hσ
  have hb : ∀ w ∈ ball (x : ℂ) |x|, 0 < σ * w.re := fun w hw => by
    have h2 : |(w - x).re| < |x| := (abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hw)
    rw [sub_re, ofReal_re] at h2
    have h3 := abs_lt.1 h2
    rcases h1 with rfl | rfl
    · rw [one_mul] at hx ⊢; rw [abs_of_pos hx] at h3; linarith
    · rw [abs_of_neg (by linarith)] at h3; linarith
  obtain ⟨G, hG, hGe, hGc⟩ := exists_reflection_extension (g := g) (x := x) (r := |x|) (h.diff.mono inter_subset_left)
    (h.cont.mono fun w hw => by
      rcases (show (0:ℝ) ≤ w.im from hw.1).lt_or_eq with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1.symm, hb w hw.2⟩)
    fun w hw hw0 => (h.ray w hw0 (hb w hw)).1
  refine ⟨G, hG, fun z hz h0 => hGe ⟨h0, hz⟩, fun z hz => ?_⟩
  have im_slit : ∀ w : ℂ, w.im ≠ 0 → (σ : ℂ) * w ∈ slitPlane := fun w hw => mem_slitPlane_iff.2 (Or.inr (by
    rw [im_ofReal_mul]; exact mul_ne_zero (by rintro rfl; simp at hσ) hw))
  rcases lt_trichotomy z.im 0 with h0 | h0 | h0
  · have h2 := hGc _ (conj_mem_ball_ofReal hz)
    rw [conj_conj] at h2
    have hc : (starRingEnd ℂ) z ∈ H := by show 0 < ((starRingEnd ℂ) z).im; rw [conj_im]; linarith
    refine im_slit _ ?_
    rw [h2, hGe ⟨H_subset_Hbar hc, conj_mem_ball_ofReal hz⟩, conj_im]
    exact (neg_neg_iff_pos.2 (h.maps hc)).ne
  · obtain ⟨-, h3⟩ := h.ray z h0 (hb z hz)
    rw [hGe ⟨h0.ge, hz⟩]
    exact mem_slitPlane_iff.2 (Or.inl (by rw [re_ofReal_mul]; exact h3))
  · rw [hGe ⟨h0.le, hz⟩]
    exact im_slit _ (h.maps h0).ne'

/-- Equicontinuity at the point `x` of the ray, seen from the half-plane. -/
theorem RayMap.near (hσ : σ * σ = 1) {g : ℂ → ℂ} (h : RayMap σ g) {x : ℝ} (hx : 0 < σ * x) {η : ℝ} (h0 : 0 < η) (h1 : η < |x|) :
    ‖disc σ (g (x + η * I)) - disc σ (g x)‖ ≤ 2 / |x| * η := by
  obtain ⟨G, hG, hGe, hGs⟩ := h.ext hσ hx
  have hr : 0 < |x| := h0.trans h1
  have hd := disc_diff hG hGs
  have hm : (x : ℂ) + η * I ∈ ball (x : ℂ) |x| := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have key := dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2) hd (fun z hz => by
    rw [mem_closedBall]
    refine (dist_le_norm_add_norm _ _).trans ?_
    linarith [disc_lt (hGs z hz), disc_lt (hGs _ (mem_ball_self hr))]) hm
  rw [hGe _ hm (by simp [h0.le]), hGe _ (mem_ball_self hr) (by simp), dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one,
    norm_real, Real.norm_of_nonneg h0.le] at key
  exact key

/-- **Convergence on the ray.** -/
theorem ray_tendsto (hσ : σ * σ = 1) {g : ℕ → ℂ → ℂ} {g₀ : ℂ → ℂ} (h : ∀ᶠ n in atTop, RayMap σ (g n)) (h₀ : RayMap σ g₀)
    (hc : ∀ z ∈ H, Tendsto (fun n => g n z) atTop (𝓝 (g₀ z))) {x : ℝ} (hx : 0 < σ * x) :
    Tendsto (fun n => g n x) atTop (𝓝 (g₀ x)) := by
  have hr : 0 < |x| := abs_pos.2 (by rintro rfl; simp at hx)
  have slit : ∀ {g : ℂ → ℂ}, RayMap σ g → (σ : ℂ) * g x ∈ slitPlane := fun hg => by
    obtain ⟨-, h3⟩ := hg.ray x (by simp) (by simpa using hx)
    exact mem_slitPlane_iff.2 (Or.inl (by rw [re_ofReal_mul]; exact h3))
  have slitH : ∀ z ∈ H, (σ : ℂ) * g₀ z ∈ slitPlane := fun z hz => mem_slitPlane_iff.2 (Or.inr (by
    rw [im_ofReal_mul]; exact mul_ne_zero (by rintro rfl; simp at hσ) (h₀.maps hz).ne'))
  have key : Tendsto (fun n => disc σ (g n x)) atTop (𝓝 (disc σ (g₀ x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η := min (|x| / 2) (ε * |x| / 8) with hη
    have h1 : 0 < η := lt_min (by linarith) (by positivity)
    have h2 : η < |x| := (min_le_left _ _).trans_lt (by linarith)
    have h3 : 2 / |x| * η ≤ ε / 4 := by
      calc 2 / |x| * η ≤ 2 / |x| * (ε * |x| / 8) := by gcongr; exact min_le_right _ _
        _ = ε / 4 := by field_simp; ring
    have hm : (x : ℂ) + η * I ∈ H := by show 0 < ((x : ℂ) + η * I).im; simp [h1]
    have h4 := ((disc_cont (slitH _ hm)).tendsto.comp (hc _ hm))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h4 (ε / 4) (by linarith))
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    refine ⟨max N M, fun n hn => ?_⟩
    have a1 := (hM n (le_of_max_le_right hn)).near hσ hx h1 h2
    have a2 := h₀.near hσ hx h1 h2
    have a3 := hN n (le_of_max_le_left hn)
    rw [dist_eq_norm] at a3 ⊢
    simp only [Function.comp_apply] at a3
    have e : disc σ (g n x) - disc σ (g₀ x) = -(disc σ (g n (x + η * I)) - disc σ (g n x)) + (disc σ (g n (x + η * I)) - disc σ (g₀ (x + η * I))) +
      (disc σ (g₀ (x + η * I)) - disc σ (g₀ x)) := by ring
    rw [e]
    have b1 := norm_add_le (-(disc σ (g n (x + η * I)) - disc σ (g n x)) + (disc σ (g n (x + η * I)) - disc σ (g₀ (x + η * I))))
      (disc σ (g₀ (x + η * I)) - disc σ (g₀ x))
    have b2 := norm_add_le (-(disc σ (g n (x + η * I)) - disc σ (g n x))) (disc σ (g n (x + η * I)) - disc σ (g₀ (x + η * I)))
    rw [norm_neg] at b2
    linarith
  obtain ⟨n1, e0⟩ := disc_inv hσ (slit h₀)
  have h5 : Tendsto (fun n => (σ : ℂ) * ((1 + disc σ (g n x)) / (1 - disc σ (g n x))) ^ 2) atTop (𝓝 (g₀ x)) := by
    have := (((key.const_add 1).div (key.const_sub 1) (sub_ne_zero.2 (Ne.symm n1))).pow 2).const_mul (σ : ℂ)
    rwa [← e0] at this
  refine h5.congr' ?_
  filter_upwards [h] with n hn using (disc_inv hσ (slit hn)).2.symm

end CriticalFK.P290

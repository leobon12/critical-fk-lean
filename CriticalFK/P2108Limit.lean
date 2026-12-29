import CriticalFK.P2064Limit
import CriticalFK.P489Aper

/-! P2108: frontier states which are near to the state before a negative jump, in time and side length, carry its labels up to a small error (`near_aperture`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2108
open S07 S09 P489

variable {β : CriticalBranch} {c : S05.PinchDisk S05.D} {a : Side}

/-- **Labels near a negative jump.** -/
theorem near_aperture (hb : LabelInput β) (h : IsJ β c a) (hc : c.positive = false) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (t : ℝ≥0) (post : Bool) (k x : ℝ), (t : ℝ≥0∞) < (branchPath β).1 → (post = false → 0 < t) → 0 ≤ k →
      k ≤ stateHeight (branchPath β) a t post → |(t : ℝ) - c.time| < δ → |stateHeight (branchPath β) a t post - sideLeft (branchPath β) a c.time| < δ →
      0 ≤ x → x ≤ c.perimeter → |k - (sidePath (branchPath β) a c.time + x)| < δ → dist (Bstate β a t post k) (c.image x) < ε := by
  obtain ⟨n1, n2⟩ := h.neg hc
  set v := branchPath β with hv
  have hp0 := P183.sidePath_nonneg hb.1 a c.time
  by_contra hcon
  push Not at hcon
  choose t post k x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) U (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have lim : ∀ {f : ℕ → ℝ} {b : ℝ}, (∀ n, |f n - b| < 1 / ((n : ℝ) + 1)) → Tendsto f U (𝓝 b) := fun hf =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hf n).le) hz)
  obtain ⟨x₀, hx₀, hx⟩ : ∃ x₀ ∈ Icc 0 c.perimeter, Tendsto x U (𝓝 x₀) :=
    isCompact_Icc.ultrafilter_le_nhds' (U.map x) (show ∀ᶠ n in (U : Filter ℕ), x n ∈ Icc 0 c.perimeter from Eventually.of_forall fun n => ⟨h7 n, h8 n⟩)
  have hy := (tendsto_const_nhds (x := sidePath v a c.time)).add hx
  have hk : Tendsto k U (𝓝 (sidePath v a c.time + x₀)) := by
    have h11 : Tendsto (fun n => k n - (sidePath v a c.time + x n)) U (𝓝 0) := lim (b := 0) fun n => by rw [sub_zero]; exact h9 n
    have := h11.add hy
    rw [zero_add] at this
    exact this.congr fun n => by ring
  have hS : stateHeight v a c.time false = sideLeft v a c.time := rfl
  have key := fun {s : ℕ → ℝ≥0} {p : ℕ → Bool} {k : ℕ → ℝ} hs h1 h2 h3 =>
    P2064.label_lim hb (l := (U : Filter ℕ)) (a := a) (t := c.time) (post := false) (h := sidePath v a c.time + x₀) h.jump.2.1 (fun _ => h.jump.1)
      (by linarith [hx₀.1]) (by rw [← hv, hS]; linarith [hx₀.2]) (s := s) (p := p) (k := k) hs h1 h2 h3
  have k1 := key (Eventually.of_forall fun n => ⟨h1 n, h2 n, h3 n, h4 n⟩) (lim h5) (lim h6) hk
  have k2 := key (s := fun _ => c.time) (p := fun _ => false) (k := fun n => sidePath v a c.time + x n)
    (Eventually.of_forall fun n => ⟨h.jump.2.1, fun _ => h.jump.1, by linarith [h7 n], by rw [← hv, hS]; linarith [h8 n]⟩)
    tendsto_const_nhds tendsto_const_nhds hy
  have k3 := k1.dist k2
  rw [dist_self] at k3
  obtain ⟨n, hn⟩ := (k3.eventually (gt_mem_nhds hε)).exists
  rw [state_neg hb h hc (by linarith [h7 n]) (by linarith [h8 n]), add_sub_cancel_left] at hn
  exact absurd hn (not_lt.2 (h10 n))

end CriticalFK.P2108

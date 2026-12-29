import CriticalFK.P209NoArc
import CriticalFK.P208ArcGerms
import IGBlueprint.Lib.N22_1FinLocalB

noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall Frame
namespace CriticalFK.P208
open S10 P209

/-- A unit-mass field character is determined by the local quotient field. -/
theorem character_eq_of_localField {J J' : AuxiliaryField} {U : Window}
    (hJ : localField U J = localField U J') {φ : PlaneTest}
    (hm : mass φ = 1) (hs : tsupport φ ⊆ points U) :
    J.character φ = J'.character φ := by
  obtain ⟨φ', -, he⟩ := Lib.N22_1Fin.character_part commonPeriod_pos (resonant_one hm) hs
  rw [he J, he J']
  exact congrArg (fun j : LocalAuxiliaryField U => j.character φ') hJ

/-- Shared local traces give the same low-variance test sequence on a
specified pair of sides. The quotient field is used only inside the frame. -/
theorem local_data_eq_at_frame {J J' : AuxiliaryField} {U : Window}
    (hJ : localField U J = localField U J') {W V : Wall}
    (hW : W.Valid) (LW : Limit J W) (LV : Limit J' V)
    {f : Frame} (hfU : f.B ⊆ points U)
    (he : P39.planeTrace W.loop ∩ f.B = P39.planeTrace V.loop ∩ f.B)
    {s t : Side} (hqW : pt f.q ∈ W.side s) (hqV : pt f.q ∈ V.side t)
    {z : ℂ} (hz : z ∈ P39.planeTrace W.loop) (hzB : z ∈ f.B)
    (hr : 0 < dist f.q z)
    (hball : ball f.q (dist f.q z) ⊆ (P39.planeTrace W.loop)ᶜ ∩ f.B) :
    cis (W.datum s) = cis (V.datum t) := by
  choose i hi using fun n => exists_first (exists_good n
    (simple_trace_nontrivial hW.1) hz hzB hr hball)
  have hchar : ∀ n, J.character (en (i n)).φ = J'.character (en (i n)).φ := by
    intro n
    exact character_eq_of_localField hJ (hi n).1.1.2.2.1
      ((hi n).1.2.2.1.trans ((nook_sub f W.loop).trans inter_subset_right |>.trans hfU))
  exact tendsto_nhds_unique ((LW f s hqW i hi).congr hchar)
    (LV f t hqV i (fun n => (first_congr he).mp (hi n)))

/-- At a fixed level the two side characters are distinct. This is used
only to recover the physical side, not to identify actual real lifts. -/
theorem side_eq_of_level_character {W V : Wall} (hl : W.level = V.level)
    {s t : Side} (h : cis (W.datum s) = cis (V.datum t)) : s = t := by
  obtain ⟨n, hn⟩ := cis_eq_iff h
  cases s <;> cases t
  · rfl
  · have he : ((2 : ℝ) * n + 1) * Real.pi = 0 := by
      simp only [Wall.datum, sideHeight, integerHeight, heightGap, Side.sign, hl] at hn
      linear_combination -hn
    have he' : (2 : ℤ) * n + 1 = 0 := by
      exact_mod_cast (mul_eq_zero.mp he).resolve_right Real.pi_ne_zero
    omega
  · have he : ((2 : ℝ) * n - 1) * Real.pi = 0 := by
      simp only [Wall.datum, sideHeight, integerHeight, heightGap, Side.sign, hl] at hn
      linear_combination -hn
    have he' : (2 : ℤ) * n - 1 = 0 := by
      exact_mod_cast (mul_eq_zero.mp he).resolve_right Real.pi_ne_zero
    omega
  · rfl

/-- A rational frame around a nearby point contains its nearest-boundary
ball and stays in the prescribed local window. -/
theorem boundary_frame {T : Set ℂ} (hT : IsClosed T) {z : ℂ} (hz : z ∈ T)
    {ε : ℝ} (hε : 0 < ε) (q : ℚ × ℚ) (hqT : rc q ∉ T)
    (hqz : dist (rc q) z < ε / 16) :
    ∃ f : Frame, f.q = rc q ∧ f.B ⊆ ball z ε ∧ ∃ z₁ ∈ T,
      z₁ ∈ f.B ∧ 0 < dist f.q z₁ ∧ ball f.q (dist f.q z₁) ⊆ Tᶜ ∩ f.B := by
  obtain ⟨c, hc⟩ := exists_rat_near z (show 0 < ε / 8 by positivity)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
  have hcz : dist (rc c) z < ε / 8 := by rw [dist_eq_norm]; exact hc
  have hBsub : ball (rc c) r ⊆ ball z ε := ball_subset_ball' (by linarith)
  have hsubB : ball z (ε / 8) ⊆ ball (rc c) r :=
    ball_subset_ball' (by rw [dist_comm] at hcz; linarith)
  let f : Frame := ((c, r), q)
  obtain ⟨z₁, hz₁, hz₁d⟩ := hT.exists_infDist_eq_dist ⟨z, hz⟩ (rc q)
  have hR : dist (rc q) z₁ ≤ dist (rc q) z := by
    rw [← hz₁d]; exact infDist_le_dist_of_mem hz
  have hR0 : 0 < dist (rc q) z₁ := dist_pos.mpr fun e => hqT (e ▸ hz₁)
  have hz₁B : z₁ ∈ f.B := hsubB (by
    have := dist_triangle z₁ (rc q) z
    rw [dist_comm z₁ (rc q)] at this
    rw [mem_ball]; linarith)
  refine ⟨f, rfl, hBsub, z₁, hz₁, hz₁B, hR0, ?_⟩
  intro u hu
  refine ⟨fun hu' => ?_, hsubB ?_⟩
  · have h1 := infDist_le_dist_of_mem (x := rc q) hu'
    rw [hz₁d, dist_comm (rc q) u] at h1
    exact absurd (mem_ball.mp hu) (not_lt.mpr h1)
  · have h1 : dist u (rc q) < dist (rc q) z₁ := mem_ball.mp hu
    have := dist_triangle u (rc q) z
    rw [mem_ball]; linarith

/-- A point close to a shared boundary cannot carry opposite side labels
when the local field and the wall level agree. Rational frames let both
Palm limits use exactly the same sequence of tests. -/
theorem local_side_labels {J J' : AuxiliaryField} {U : Window}
    (hJ : localField U J = localField U J') {W V : Wall}
    (hW : W.Valid) (hV : V.Valid) (LW : Limit J W) (LV : Limit J' V)
    (hl : W.level = V.level) {z : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : z ∈ P39.planeTrace W.loop) (hU : ball z ε ⊆ points U)
    (he : P39.planeTrace W.loop ∩ ball z ε = P39.planeTrace V.loop ∩ ball z ε) :
    ∀ x ∈ ball z (ε / 16), ∀ s t,
      pt x ∈ W.side s → pt x ∈ V.side t → s = t := by
  intro x hx s t hxW hxV
  let O : Set ℂ := pt ⁻¹' W.side s ∩ pt ⁻¹' V.side t ∩ ball z (ε / 16)
  have hO : IsOpen O := ((side_open hW s).preimage hcoe.continuous).inter
    ((side_open hV t).preimage hcoe.continuous) |>.inter isOpen_ball
  have hxO : x ∈ O := ⟨⟨hxW, hxV⟩, hx⟩
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hO x hxO
  obtain ⟨q, hq⟩ := exists_rat_near x hδ
  have hqO : rc q ∈ O := hδO (by rw [mem_ball, dist_eq_norm]; exact hq)
  have hqT : rc q ∉ P39.planeTrace W.loop := side_sub W s hqO.1.1
  have hT : IsClosed (P39.planeTrace W.loop) := (isClosed_trace _).preimage hcoe.continuous
  obtain ⟨f, hfq, hfB, z₁, hz₁, hz₁B, hR0, hball⟩ :=
    boundary_frame hT hz hε q hqT hqO.2
  have hBeq : P39.planeTrace W.loop ∩ f.B = P39.planeTrace V.loop ∩ f.B := by
    rw [← inter_eq_self_of_subset_right hfB, ← inter_assoc, ← inter_assoc, he]
  have hqW : pt f.q ∈ W.side s := hfq ▸ hqO.1.1
  have hqV : pt f.q ∈ V.side t := hfq ▸ hqO.1.2
  exact side_eq_of_level_character hl
    (local_data_eq_at_frame hJ hW LW LV (hfB.trans hU) hBeq hqW hqV hz₁ hz₁B hR0 hball)

/-- The side matching is an equality of actual open sets near the
boundary point. No choice of enumeration or side root enters it. -/
theorem local_left_eq {J J' : AuxiliaryField} {U : Window}
    (hJ : localField U J = localField U J') {W V : Wall}
    (hW : W.Valid) (hV : V.Valid) (LW : Limit J W) (LV : Limit J' V)
    (hl : W.level = V.level) {z : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : z ∈ P39.planeTrace W.loop) (hU : ball z ε ⊆ points U)
    (he : P39.planeTrace W.loop ∩ ball z ε = P39.planeTrace V.loop ∩ ball z ε) :
    W.left ∩ pt '' ball z (ε / 16) = V.left ∩ pt '' ball z (ε / 16) := by
  have H := local_side_labels hJ hW hV LW LV hl hε hz hU he
  have hsub : ball z (ε / 16) ⊆ ball z ε := ball_subset_ball (by linarith)
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    have hxt : pt x ∉ V.loop.trace := by
      intro ht
      have ht' : x ∈ P39.planeTrace W.loop ∩ ball z ε := he ▸ ⟨ht, hsub hx⟩
      exact side_sub W .left hy ht'.1
    obtain ⟨t, ht⟩ := exists_side hxt
    have ht' : Side.left = t := H x hx .left t hy ht
    exact ⟨by simpa [← ht', Wall.side, Side.select] using ht, x, hx, rfl⟩
  · rintro ⟨hy, x, hx, rfl⟩
    have hxt : pt x ∉ W.loop.trace := by
      intro ht
      have ht' : x ∈ P39.planeTrace V.loop ∩ ball z ε := he ▸ ⟨ht, hsub hx⟩
      exact side_sub V .left hy ht'.1
    obtain ⟨s, hs⟩ := exists_side hxt
    have hs' : s = Side.left := H x hx s .left hs hy
    exact ⟨by simpa [hs', Wall.side, Side.select] using hs, x, hx, rfl⟩

end CriticalFK.P208

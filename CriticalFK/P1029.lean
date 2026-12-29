import CriticalFK.P981Plan
import CriticalFK.P982Samples
import CriticalFK.P474EndpointLaw

/-! The redirected count clock at the separation equals the original jump time.
The two explorations share all positive cuts strictly before the separation, and
there is no positive cut at the separation itself, because that cut is negative. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1029
open S05 S07 P933

/-- Clocks agree at the endpoint of a common path when all strict prefixes are
clock prefixes and no positive cut occurs at the endpoint. -/
theorem clock_of_strict {d e : MarkedD} {g h : Geometry} {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s)) (h0 : φ 0 = 0)
    (H : ∀ r < s, P474.ClockPrefix d e g h r φ)
    (hg : ¬ isPositiveBirth g s) (hh : ¬ isPositiveBirth h (φ s)) (γ : ℝ) :
    quantumClock γ e h (φ s) = quantumClock γ d g s := by
  unfold quantumClock recoveredClock
  congr 1
  funext n
  congr 1
  unfold S05.positiveCount
  congr 2
  ext k
  constructor
  · rintro ⟨x, hk, hp, ht, hl⟩
    have hne : x.time ≠ φ s := by
      intro he
      obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hk
      exact hh (he ▸ of_decide_eq_true hp)
    have hx : x.time ∈ φ '' Icc 0 s := by
      rw [P474.prefix_image hc hm h0 le_rfl]
      exact ⟨zero_le, ht.2⟩
    obtain ⟨r, hr, her⟩ := hx
    have hrs : r < s := lt_of_le_of_ne hr.2 fun he => hne (by rw [← her, he])
    obtain ⟨y, hy, hyp, hyt, hyl⟩ := ((H r hrs).window_iff _).2
      ⟨x, hk, hp, ⟨ht.1, her.ge⟩, hl⟩
    exact ⟨y, hy, hyp, ⟨hyt.1, hyt.2.trans hrs.le⟩, hyl⟩
  · rintro ⟨x, hk, hp, ht, hl⟩
    have hne : x.time ≠ s := by
      intro he
      obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hk
      exact hg (he ▸ of_decide_eq_true hp)
    have hrs : x.time < s := lt_of_le_of_ne ht.2 hne
    obtain ⟨y, hy, hyp, hyt, hyl⟩ := ((H x.time hrs).window_iff _).1
      ⟨x, hk, hp, ⟨ht.1, le_rfl⟩, hl⟩
    exact ⟨y, hy, hyp, ⟨hyt.1, hyt.2.trans
      (hm.monotoneOn ⟨zero_le, hrs.le⟩ ⟨zero_le, le_rfl⟩ hrs.le)⟩, hyl⟩

/-- The deterministic offset at a strict crossing. -/
theorem fork_start {z : Split} {c : ℝ} {a : S07.Side} {u : ℝ}
    {w : P474.FieldInput} {t : ℝ≥0} (D : ForkData z c a u w t) (ht : 0 < t)
    (hd : P112.Marks w.1) (hg : P100.Fair (inputGeometry c w))
    (hr : P474.EndpointRegular (inputGeometry c w))
    (he : P112.Marks (redirectDisk z a u w))
    (hh : P103.Tame (redirectGeometry z c a u w))
    (hr' : P474.EndpointRegular (redirectGeometry z c a u w)) :
    quantumClock 2 (redirectDisk z a u w) (redirectGeometry z c a u w) D.start = t := by
  obtain ⟨φ, hc, hm, h0, hs, hp⟩ := D.before
  have hneg : ¬ isPositiveBirth (inputGeometry c w) D.raw.time := by
    have hf : D.raw.positive = false := by
      have := D.negative
      rwa [D.pinched] at this
    obtain ⟨-, -, er⟩ := P100.raw_iff.1 D.raw_eq
    rw [er] at hf ⊢
    exact of_decide_eq_false hf
  have hneg' : ¬ isPositiveBirth (redirectGeometry z c a u w) (φ D.raw.time) :=
    fun hb => hneg ((P474.positiveBirth_prefix hr hr' hc hm h0
      (fun r hr => (hp r hr).2) le_rfl).2 hb)
  have H : ∀ r < D.raw.time, P474.ClockPrefix w.1 (redirectDisk z a u w)
      (inputGeometry c w) (redirectGeometry z c a u w) r φ := by
    intro r hrs
    have hc' := hc.mono (Icc_subset_Icc_right hrs.le)
    have hm' := hm.mono (Icc_subset_Icc_right hrs.le)
    have htr : ∀ v ≤ r, parentTrace (redirectDisk z a u w)
        (redirectGeometry z c a u w) (φ v) = parentTrace w.1 (inputGeometry c w) v :=
      fun v hv => (hp v (hv.trans hrs.le)).1
    exact ⟨hd, he, hg.1, hh, hr, hr', rfl, hc', hm', h0, htr,
      fun v hv => P474.targets_prefix hd hg.1 he hh hc' hm' h0 htr
        (P982.fork_collar D hd hg he hh hrs) hv,
      fun v hv => (hp v (hv.trans hrs.le)).2⟩
  have et : (quantumClock 2 w.1 (inputGeometry c w) D.raw.time).toNNReal = t :=
    (congrArg (fun ch : PinchDisk S05.D => ch.time) D.pinched).symm.trans D.time_eq
  have hq : 0 < quantumClock 2 w.1 (inputGeometry c w) D.raw.time :=
    Real.toNNReal_pos.1 (et.symm ▸ ht)
  rw [← hs, clock_of_strict hc hm h0 H hneg hneg' 2]
  exact (Real.coe_toNNReal _ hq.le).symm.trans (congrArg NNReal.toReal et)

/-- All regularity of an input sample which the offset needs. -/
theorem input_regular (htr : S44.Q13_transport) (h : S44.P5_3)
    {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, P112.Marks w.1 ∧ P100.Fair (inputGeometry c w) ∧
      P474.EndpointRegular (inputGeometry c w) := by
  filter_upwards [P474.signed_good htr h hz c, P474.signed_endpoints htr hz c]
    with w hw he
  exact ⟨hw.1, hw.2.1, he⟩

theorem redirect_regular (htr : S44.Q13_transport) (h : S44.P5_3)
    {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (a : S07.Side) {u : ℝ} (hu : 0 < u) (huz : u < coordinate a z) :
    ∀ᵐ w ∂signedInputLaw z c, P112.Marks (redirectDisk z a u w) ∧
      P100.Fair (redirectGeometry z c a u w) ∧
      P474.EndpointRegular (redirectGeometry z c a u w) := by
  let v := S44.sideLabel z a u
  have hv : v ∈ Ioo (0 : ℝ) 1 := sideLabel_mem hz hu huz
  have hs := add_pos hz.1 hz.2
  have hz' : ((z.1 + z.2) * v, (z.1 + z.2) * (1 - v)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hv.1, mul_pos hs (sub_pos.2 hv.2)⟩
  have H := input_regular htr h hz' c
  rw [← P474.remark_split hz c v] at H
  exact ae_of_ae_map (P474.measurable_remark v).aemeasurable H

/-- The offset at the separation. No named earlier statement is assumed beyond
the two which stand inside the proposition itself. -/
theorem Gap1_of : CriticalFK.P981.Gap1 := by
  intro htr h z hz c a u hu huz
  filter_upwards [input_regular htr h hz c, redirect_regular htr h hz c a hu huz]
    with w hw he
  intro t hc D
  exact fork_start D hc.1.1 hw.1 hw.2.1 hw.2.2 he.1 he.2.1.1 he.2.2

end CriticalFK.P1029

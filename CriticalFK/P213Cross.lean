import CriticalFK.P213Disc
import CriticalFK.P213Barrier
import IGBlueprint.Lib.N9_3FinBetween
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N13_1FinUniq
import IGBlueprint.Lib.N4_1PhysicalRecordTrace

/-! P213: a connected set of the disc which goes from near `ζ` to far from `ζ` is hit by a chord
which avoids the two half-disks; and points of a branch inside the disc lie in the fan. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib

theorem chart_inj {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) {f : SphereMap}
    (hf : ChordChart f (onSphere dWin) (pt x) (pt y)) : InjOn f (closure half) := by
  have hx' : x ∈ S04.boundaryCircle := by simpa [S04.boundaryCircle] using hx
  have hy' : y ∈ S04.boundaryCircle := by simpa [S04.boundaryCircle] using hy
  have hm1 := P101.mid_norm x y
  have hm := P101.mid_im hx' hy' h
  set m := P101.mid x y
  have hg := P110.moS_chart (x := x) hx hm1 hm
  rw [P101.mid_sq hx' hy'] at hg
  rw [S10.onSphere_dWin] at hf
  have hinj : InjOn (P110.MoS x m) (closure half) := by
    intro p hp q hq h
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => rfl
      | coe w =>
        exact absurd (OnePoint.coe_injective h).symm (P110.mo_ne hx hm1 hm (N11_4Tfc.pt_cl.1 hq))
    | coe z =>
      have hz := N11_4Tfc.pt_cl.1 hp
      induction q using OnePoint.rec with
      | infty => exact absurd (OnePoint.coe_injective h) (P110.mo_ne hx hm1 hm hz)
      | coe w =>
        exact congrArg _ (P110.mo_inj hx hm1 hm hz (N11_4Tfc.pt_cl.1 hq) (OnePoint.coe_injective h))
  have h0 : pt 0 ∈ closure half := by
    simpa [realPt] using (N11_4Tfc.pt_cl.2 (by simp) : pt ((0 : ℝ) : ℂ) ∈ closure half)
  have hU : pole ∉ disc := by rintro ⟨v, -, h⟩; exact OnePoint.coe_ne_infty v h
  have hpole : pole ∈ closure half := N17_2Chart.pole_mem
  obtain ⟨a, ha, hfa⟩ := N13_1Fin.chord_unique hU hf hg
    (fun p hp h => hinj hp h0 (h.trans hg.2.1.symm))
    (fun p hp h => hinj hp hpole (h.trans hg.2.2.symm))
  have hmc : MapsTo (N17_2Chart.aff a 0) (closure half) (closure half) :=
    (N17_2Chart.mapsTo_aff_half ha 0).closure (N17_2Chart.continuous_aff ha 0)
  intro p hp q hq e
  rw [hfa hp, hfa hq] at e
  have e2 := hinj (hmc hp) (hmc hq) e
  rw [← N17_2Chart.dilation_eq] at e2
  exact N61_1.dilation_injective ha.ne' e2

/-- **A connected set across the ring is hit by the chord.** -/
theorem crossing {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ r a : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (ha : 0 < a) {ψ : SphereMap}
    {x y : Sph} (h : ChordChart ψ (onSphere dWin) x y)
    (hform : ∀ z ∈ H, ca ζ (localCoord ψ z) = ρ * (z - a) / (z + a)) {p : Curve} (hp : N4_5I.Good p)
    (h1 : a ∉ p.realTrace) (h2 : -a ∉ p.realTrace) (hd : Disjoint p.finiteTrace (ears a (a * r)))
    {S : Set ℂ} (hS : IsPreconnected S) (hSD : S ⊆ D) {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S)
    (hu' : ‖ca ζ u‖ * (2 + r) < ρ * r) (hv' : ρ * (2 + r) < ‖ca ζ v‖ * r) :
    ∃ z ∈ S, pt z ∈ (p.map ψ).trace := by
  have hbij := chart_bij h
  have hD : ∀ z ∈ D, z ∈ points dWin := fun z hz => by rw [S10.points_dWin]; exact hz
  let G : ℂ → ℂ := fun w => a * (ρ + ca ζ w) / (ρ - ca ζ w)
  have him : ∀ w ∈ D, 0 < (ca ζ w).im := fun w hw => (ca_bij hζ).2.mapsTo (hD w hw)
  have hden : ∀ w ∈ D, (ρ : ℂ) - ca ζ w ≠ 0 := fun w hw h0 => by
    have := him w hw
    rw [← sub_eq_zero.1 h0] at this; simp at this
  have hza : ∀ z ∈ H, z + (a : ℂ) ≠ 0 := fun z hz h0 => by
    have hi : 0 < z.im := hz
    rw [eq_neg_of_add_eq_zero_left h0] at hi; simp at hi
  have hG : ∀ w ∈ D, G w ∈ H ∧ localCoord ψ (G w) = w := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hbij.2.surjOn (hD w hw)
    have hz' : z ∈ H := hz
    have : G (localCoord ψ z) = z := by
      have hd1 := hden _ hw
      have hd2 := hza z hz'
      show (a : ℂ) * (ρ + ca ζ (localCoord ψ z)) / (ρ - ca ζ (localCoord ψ z)) = z
      rw [div_eq_iff hd1, hform z hz']
      field_simp; ring
    rw [this]; exact ⟨hz', rfl⟩
  have hGc : ContinuousOn G D := by
    have hc : ContinuousOn (ca ζ) D := by
      have := (ca_bij hζ).1.continuousOn
      rwa [S10.points_dWin] at this
    exact (continuousOn_const.mul (continuousOn_const.add hc)).div (continuousOn_const.sub hc) hden
  have hSp : IsPreconnected (G '' S) := hS.image G (hGc.mono hSD)
  have eqn : ∀ w ∈ D, ρ * ‖G w - a‖ = ‖ca ζ w‖ * ‖G w + a‖ := by
    intro w hw
    obtain ⟨g1, g2⟩ := hG w hw
    have := hform _ g1
    rw [g2] at this
    rw [this, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hza _ g1))]
  have tri1 : ∀ z : ℂ, ‖z + a‖ ≤ ‖z - a‖ + 2 * a := fun z => by
    have e : z + a = (z - a) + ((2 * a : ℝ) : ℂ) := by push_cast; ring
    rw [e]; refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have tri2 : ∀ z : ℂ, ‖z - a‖ ≤ ‖z + a‖ + 2 * a := fun z => by
    have e : z - a = (z + a) - ((2 * a : ℝ) : ℂ) := by push_cast; ring
    rw [e]; refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  by_contra hno
  push Not at hno
  refine barrier hp ha (mul_pos ha hr) h1 h2 hd hSp ?_ ⟨G u, ⟨u, hu, rfl⟩, ?_⟩ ⟨G v, ⟨v, hv, rfl⟩, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨g1, g2⟩ := hG w (hSD hw)
    refine ⟨g1, fun ht => hno w hw ?_⟩
    rw [N4_1.trace_map_compact (isClosed_closure.isCompact) hp.2.2.2.1 h.1.2]
    exact ⟨pt (G w), ht, by rw [chart_pt h g1, g2]⟩
  · have e := eqn u (hSD hu)
    have t := tri1 (G u)
    have hpos : 0 < ‖G u + a‖ := norm_pos_iff.2 (hza _ (hG u (hSD hu)).1)
    rw [mem_ball, dist_eq_norm]
    have k1 : ρ * ‖G u - a‖ * (2 + r) < ρ * r * ‖G u + a‖ := by
      rw [e]; nlinarith
    have k2 : ‖G u - a‖ * (2 + r) < r * ‖G u + a‖ := by
      by_contra hc
      push Not at hc
      nlinarith
    nlinarith
  · have e := eqn v (hSD hv)
    have t := tri2 (G v)
    have hpos : 0 < ‖G v + a‖ := norm_pos_iff.2 (hza _ (hG v (hSD hv)).1)
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add]
    have k1 : ρ * (2 + r) * ‖G v + a‖ < r * (ρ * ‖G v - a‖) := by
      rw [e]; nlinarith
    have k2 : (2 + r) * ‖G v + a‖ < r * ‖G v - a‖ := by
      by_contra hc
      push Not at hc
      nlinarith
    nlinarith

/-- A point of a crosscutting curve inside the window lies in one of its interior excursions. -/
theorem exists_excursion {U : Window} (hU : IsOpen (onSphere U)) {q : Curve} (hq : q.Simple)
    (h0 : q.run 0 ∈ frontier (onSphere U)) (h1 : q.run 1 ∈ frontier (onSphere U))
    (hin : q.trace ⊆ closure (onSphere U)) {z : Sph} (hz : z ∈ q.trace) (hzU : z ∈ onSphere U) :
    ∃ e, S10.InteriorExcursion U q e ∧ z ∈ e.trace := by
  obtain ⟨t, ht, rfl⟩ := hz
  have hc : ContinuousOn q.run (Icc 0 1) := N1_2.continuousOn_run q
  have hnot : ∀ {w : Sph}, w ∈ onSphere U → w ∉ frontier (onSphere U) := fun hw hf => by
    rw [hU.frontier_eq] at hf; exact hf.2 hw
  have cA : IsCompact (Icc 0 t ∩ q.run ⁻¹' frontier (onSphere U)) :=
    isCompact_Icc.of_isClosed_subset

        ((hc.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left
  have cB : IsCompact (Icc t 1 ∩ q.run ⁻¹' frontier (onSphere U)) :=
    isCompact_Icc.of_isClosed_subset
        ((hc.mono (Icc_subset_Icc ht.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left
  obtain ⟨s, ⟨hs, hsF⟩, hsm⟩ := cA.exists_isGreatest ⟨0, ⟨le_rfl, ht.1⟩, h0⟩
  obtain ⟨v, ⟨hv, hvF⟩, hvm⟩ := cB.exists_isLeast ⟨1, ⟨ht.2, le_rfl⟩, h1⟩
  have hst : s < t := lt_of_le_of_ne hs.2 fun e => hnot hzU (by rw [← e]; exact hsF)
  have htv : t < v := lt_of_le_of_ne hv.1 fun e => hnot hzU (by rw [e]; exact hvF)
  refine ⟨q.part s v, ⟨s, v, hs.1, hst.trans htv, hv.2, rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [N31_6.start_part]; exact hsF
  · rw [N31_6.finish_part]; exact hvF
  · rw [N15_1.openTrace_part' hq hs.1 (hst.trans htv) hv.2]
    rintro _ ⟨w, hw, rfl⟩
    have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨hs.1.trans hw.1.le, hw.2.le.trans hv.2⟩
    by_contra hn
    have hf : q.run w ∈ frontier (onSphere U) := by
      rw [hU.frontier_eq]; exact ⟨hin ⟨w, hw01, rfl⟩, hn⟩
    rcases le_total w t with hwt | hwt
    · exact absurd (hsm ⟨⟨hw01.1, hwt⟩, hf⟩) (not_le.2 hw.1)
    · exact absurd (hvm ⟨⟨hwt, hw01.2⟩, hf⟩) (not_le.2 hw.2)
  · rw [N15_1.trace_part q hs.1 (hst.trans htv).le hv.2]
    exact ⟨t, ⟨hst.le, htv.le⟩, rfl⟩

/-- **Points of a branch in the disc lie in the fan.** -/
theorem mem_fanTrace {c : ℝ} {x : ℂ} {y : ℕ → Sph} {h : Fld dWin} {n : ℕ} {y₀ : ℂ}
    (hx1 : ‖x‖ = 1) (hy1 : ‖y₀‖ = 1) (hxy : x ≠ y₀) {p : Curve} (hp : N4_5I.Good p)
    (hb : S10.branch dWin c (pt x) (y n) h = p.map (S10.chordChart dWin (pt x) (pt y₀))) {z : ℂ} (hz : z ∈ D)
    (hzb : pt z ∈ (p.map (S10.chordChart dWin (pt x) (pt y₀))).trace) :
    pt z ∈ S10.fanTrace dWin (S10.fan dWin c (pt x) y h) := by
  have hψ := chordChart_spec hx1 hy1 hxy
  set ψ := S10.chordChart dWin (pt x) (pt y₀)
  have hinj := chart_inj hx1 hy1 hxy hψ
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have htr := hp.2.2.2.1
  have hrun : ∀ t, (p.map ψ).run t ∈ (p.map ψ).trace := fun t => N9_8.run_mem_trace _ t
  have hU : IsOpen (onSphere dWin) := by
    rw [S10.onSphere_dWin]; exact P103.pt_emb.isOpenMap _ isOpen_ball
  have hst : (p.map ψ).start = pt x := by
    rw [N62_6Fin.start_map' (hψ.1.2.mono htr)]
    show ψ (p.run 0) = _
    rw [hp.2.1]; exact hψ.2.1
  have hfi : (p.map ψ).finish = pt y₀ := by
    rw [N62_6Fin.finish_map' (hψ.1.2.mono htr)]
    show ψ (p.run 1) = _
    rw [hp.2.2.1]; exact hψ.2.2
  have hcl : (p.map ψ).trace ⊆ closure (onSphere dWin) := by
    rw [N4_1.trace_map_compact hK htr hψ.1.2]
    refine (image_mono htr).trans ?_
    refine hψ.1.2.image_closure.trans (closure_mono ?_)
    exact hψ.1.1.2.2.1.mapsTo.image_subset
  obtain ⟨e, he, hze⟩ := exists_excursion hU (N9_3Fin.simple_map' hK hp.1 htr hψ.1.2 hinj)
    (by change (p.map ψ).start ∈ _; rw [hst, frontier_dWin]; exact ⟨x, by simpa using hx1, rfl⟩)
    (by change (p.map ψ).finish ∈ _; rw [hfi, frontier_dWin]; exact ⟨y₀, by simpa using hy1, rfl⟩)
    hcl hzb (by rw [S10.onSphere_dWin]; exact ⟨z, hz, rfl⟩)
  refine subset_closure (Or.inr (mem_iUnion₂.2 ⟨e, ⟨n, ?_⟩, hze⟩))
  show S10.InteriorExcursion dWin (S10.branch dWin c (pt x) (y n) h) e
  rwa [hb]

end CriticalFK.P213

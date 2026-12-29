import CriticalFK.P230Valid
import CriticalFK.P231Unique
import CriticalFK.P639Trans
import CriticalFK.P637DiskView

/-! P1967, part 3: **a cut disk is a chart in the sense of S11**: `S08.InteriorCut` with an injective closure map gives the uniformization and the field
clause off the pole. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1967
open ST2 S11 S08

variable {x : PalmPoint} {s : Bool} {d : S04.DiskState} {e : SphereClosureMap} {q : QuantumChart}

theorem embed_ext (hq : q.chart = e) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : q.embed z = closureExtension e z := by
  have h1 : closureExtension e z = e ⟨z,hz⟩ := dite_eq_left hz
  rw [h1, ← hq]
  exact congrArg q.chart (closedRetraction_of_mem ⟨z,hz⟩)

/-- The chart is a uniformization of the side. -/
theorem cut_fits (h : InteriorCut 2 x s d e) (he : Function.Injective e) (hq : q.chart = e) {D : Window}
    (hD : points D = pt ⁻¹' (closureExtension e '' Metric.ball 0 1)) : P223.Fits q D := by
  have hE : ∀ z ∈ Metric.ball (0 : ℂ) 1, q.embed z = closureExtension e z := fun z hz => embed_ext hq (Metric.ball_subset_closedBall hz)
  have inj : InjOn q.embed (Metric.closedBall 0 1) := fun z hz w hw hzw => by
    rw [embed_ext hq hz, embed_ext hq hw] at hzw
    exact P635.closure_inj he hz hw hzw
  have im : closureExtension e '' Metric.ball 0 1 = q.embed '' Metric.ball 0 1 := (image_congr hE).symm
  have cB : IsConnected (Metric.ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩
  refine ⟨⟨closureExtension e '' Metric.ball 0 1, hD.symm, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  · exact cB.image _ OnePoint.continuous_coe.continuousOn
  · rw [P635.cut_image h]; exact P635.cut_open h
  · rw [im]; exact cB.image _ q.continuous_embed.continuousOn
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (hE z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw
    exact congrArg pt (inj (Metric.ball_subset_closedBall hz) (Metric.ball_subset_closedBall hw) hzw)
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨pt z, ⟨z, hz, rfl⟩, hE z hz⟩
  · refine (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).continuousOn_iff.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact OnePoint.continuousAt_coe.2 (q.continuous_embed.continuousAt (x := z))
  · rintro z ⟨z', hz, h1⟩ hp
    obtain rfl : z' = z := OnePoint.coe_injective h1
    obtain ⟨M, φ, hM, hd, -, -, he', -⟩ := h
    have hz1 : z' ∈ Metric.ball (0 : ℂ) 1 := hz
    have hp' : M (pt (φ z')) ≠ pole := by rw [show M (pt (φ z')) = q.embed z' from ((hE z' hz1).trans (he' z' hz1)).symm]; exact hp
    have h2 : DifferentiableAt ℂ (value ∘ M ∘ pt) (φ z') := P637.mobius_holo hM hp'
    refine (h2.comp z' (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz1))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz1] with w hw
    change value (q.embed w) = value (M (pt (φ w)))
    rw [hE w hw, he' w hw]; rfl
  · rwa [P223.cB_eq]

/-- The unit field of the cut disk is the field of the sphere in one planar chart. -/
theorem cut_unit (h : InteriorCut 2 x s d e) : ∃ (M : ST2.Sphere ≃ₜ ST2.Sphere) (φ : ℂ → ℂ), Conf φ dWin ⊤ ∧
    S05.unitField 2 d = chg 2 dWin φ (P639.LF x.1.1 M) := by
  obtain ⟨M, φ, hM, hd, hi, -, -, hf, -⟩ := h
  have cφ : Conf φ dWin ⊤ := ⟨by rwa [P189.points_disk], by rwa [P189.points_disk], fun _ _ => trivial⟩
  refine ⟨M, φ, cφ, ?_⟩
  change S09.unitChart d.1 = _
  rw [hf, P189.unitChart_chg cφ]
  rfl

/-- The field of the sphere in a chart with values in the side is a chart of the field of the disk (the proof is that of `P639.cut_chart`). -/
theorem chart_of_cut (h : InteriorCut 2 x s d e) {N : ST2.Sphere ≃ₜ ST2.Sphere} (hN : ST2.IsMobius N) {ρ : ℂ → ℂ} {V : Window} (cρ : Conf ρ V ⊤)
    (hV : ∀ z ∈ points V, N (pt (ρ z)) ∈ sideDomain x.2.1 s) : ∃ κ, Conf κ V dWin ∧
      (∀ z ∈ points V, closureExtension e (κ z) = N (pt (ρ z))) ∧ chg 2 V ρ (P639.LF x.1.1 N) = chg 2 V κ (S05.unitField 2 d) := by
  obtain ⟨M, φ, hM, hd, hi, him, he, hf, -⟩ := h
  have cφ : Conf φ dWin ⊤ := ⟨by rwa [P189.points_disk], by rwa [P189.points_disk], fun _ _ => trivial⟩
  obtain ⟨κ, h1, h2, h3⟩ := P639.chart_trans x.1.1 hM hN cφ cρ fun z hz => by
    have h4 := hV z hz
    rw [← him] at h4
    obtain ⟨w, hw, e1⟩ := h4
    exact ⟨w, hw, e1.symm⟩
  refine ⟨κ, h1, fun z hz => ?_, ?_⟩
  · have h5 := h1.maps hz
    rw [P189.points_disk] at h5
    rw [he _ h5]; exact h2 z hz
  · change _ = chg 2 V κ (S09.unitChart d.1)
    rw [hf, P189.unitChart_chg cφ]; exact h3

/-- **The field clause**, as soon as there is no part at the pole. -/
theorem cut_pulls (h : InteriorCut 2 x s d e) (hq : q.chart = e) {D : Window} (f : P223.Fits q D)
    (hP : ∀ z ∈ q.poles, NoPointPart (S05.unitField 2 d) z) : q.Pulls 2 (localField 2 x.1.1) (S05.unitField 2 d) := by
  refine ⟨?_, hP⟩
  change PullAdd q.coord _ _ (restrictField (P223.offPole q) _)
  have co := f.coord_conf
  have hle : P223.offPole q ≤ dWin := by
    intro z hz
    have hz' : z ∈ IGBlueprint.D \ q.poles := by rw [← P223.points_offPole]; exact hz
    exact interior_maximal Subset.rfl (Metric.isOpen_ball : IsOpen IGBlueprint.D) hz'.1
  have hb : ∀ z ∈ points (P223.offPole q), z ∈ Metric.ball (0 : ℂ) 1 ∧ pt (q.coord z) = closureExtension e z := fun z hz => by
    rw [P223.points_offPole, P223.poles_closed] at hz
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 (show q.embed z ≠ OnePoint.infty from hz.2)
    refine ⟨hz.1, ?_⟩
    rw [← embed_ext hq (Metric.ball_subset_closedBall hz.1)]
    unfold QuantumChart.coord; rw [← hu]; rfl
  obtain ⟨κ, k1, k2, k3⟩ := chart_of_cut h (N := Homeomorph.refl _) P46.isMobius_id co fun z hz => by
    rw [← P635.cut_image h]
    exact ⟨z, (hb z hz).1, (hb z hz).2.symm⟩
  have inj : InjOn (closureExtension e) (Metric.ball 0 1) := fun z hz w hw hzw => by
    rw [← embed_ext hq (Metric.ball_subset_closedBall hz), ← embed_ext hq (Metric.ball_subset_closedBall hw)] at hzw
    exact f.2 (P223.D_cB hz) (P223.D_cB hw) hzw
  have hκ : ∀ z ∈ points (P223.offPole q), κ z = id z := fun z hz => by
    have h1 := k1.maps hz
    rw [P189.points_disk] at h1
    exact inj h1 (hb z hz).1 ((k2 z hz).trans (hb z hz).2)
  have hQ : ST2.QGamma 2 = 2 := by norm_num [ST2.QGamma]
  have e0 : P639.LF x.1.1 (Homeomorph.refl _) = localField 2 x.1.1 := by
    unfold P639.LF; rw [P65.recoordinate_id, hQ]
  have e1 : restrictField (P223.offPole q) (S05.unitField 2 d) = chg 2 (P223.offPole q) q.coord (localField 2 x.1.1) := by
    rw [← e0, k3, S03S2.chg_congr' 2 hκ, S06P1B.chg_id_restrict 2 hle]
  rw [e1]
  have hQ' : MoT.corr 2 q.coord = fun z => 2 * Real.log ‖deriv q.coord z‖ := by
    funext z; unfold MoT.corr MoT.Q QuantumZipper.Qc; norm_num
  unfold chg
  rw [← hQ']
  intro ψ
  obtain ⟨Ψ, hΨ, sΨ⟩ := Lib.N21_2Fin.exists_push co.diff co.inj co.maps ψ
  exact ⟨Ψ, sΨ.trans (image_mono ψ.tsupport_subset), hΨ.val, hΨ.apply co.diff co.inj co.maps (co.corr_cont 2) _⟩

/-- The field clause for the disk in other units. -/
theorem pulls_resc {L : PlaneField} {k : Fld dWin} {D : Window} (f : P223.Fits q D) (h : q.Pulls 2 L k) (c : ℝ) : q.Pulls 2 (shift L c) (shift k c) := by
  have hc := f.coord_conf
  have hle : P223.offPole q ≤ dWin := by
    intro z hz
    have hz' : z ∈ IGBlueprint.D \ q.poles := by rw [← P223.points_offPole]; exact hz
    exact interior_maximal Subset.rfl (Metric.isOpen_ball : IsOpen IGBlueprint.D) hz'.1
  refine ⟨?_, fun z hz => P230.noPointPart_shift (h.2 z hz) c⟩
  exact (P54.restrict_shift hle k c).symm ▸ P230.pullAdd_shift hc.diff hc.inj hc.maps h.1 c

end CriticalFK.P1967

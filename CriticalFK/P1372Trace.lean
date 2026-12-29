import CriticalFK.P1252Det
import CriticalFK.P205Vanish
import CriticalFK.P1246Geo

/-! P1372: the bounded harmonic mean in the annulus tends to the height of the other side,
uniformly at the whole boundary of that side (which may pass through the pole). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric InnerProductSpace IGBlueprint
open scoped Classical
namespace CriticalFK.P1372
open S10 P205 P801 P1188

/-- Off a compact subset of the other side the mean is close to its height. -/
theorem near_boundary {W W₂ : S10.Wall} {s s₂ : Side} (hW : W.Valid) (hW₂ : W₂.Valid)
    (hc : closure (W₂.side s₂.opp) ⊆ W.side s) {g : PlaneField} {v : ℂ → ℝ} {e K : ℝ}
    (hv : Harmonic (points (sideWindow W s ⊓ sideWindow W₂ s₂)) v)
    (hK : ∀ z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂), |v z| ≤ K)
    (hg : ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W s ⊓ sideWindow W₂ s₂) →
      g φ = ∫ z, v z * φ z)
    (ht : P1081.PhysicalBoundaryTrace ⊤ g (W₂.side s₂) (W.side s) e) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Set Sph, IsCompact L ∧ L ⊆ W₂.side s₂ ∧
      ∀ z ∈ points (sideWindow W s ⊓ sideWindow W₂ s₂), pt z ∉ L → |v z - e| < ε := by
  set O := points (sideWindow W s ⊓ sideWindow W₂ s₂) with hO
  have hOo : IsOpen O := TopologicalSpace.Opens.isOpen _
  have hQ : IsOpen (W.side s) := (P209.sides hW s).openA
  have hcover : ∀ x, x ∉ W₂.side s₂ → x ∈ W.side s := fun x hx =>
    hc (by rw [P1246.closure_opp hW₂]; exact hx)
  have hmem : ∀ z, z ∈ O ↔ pt z ∈ W.side s ∧ pt z ∈ W₂.side s₂ := fun z => by
    show z ∈ points (sideWindow W s) ∧ z ∈ points (sideWindow W₂ s₂) ↔ _
    rw [P206.points_side, P206.points_side]; rfl
  obtain ⟨hf, hi⟩ := P205.sideChart_spec hW₂ s₂
  set f := sideChart W₂ s₂ with hfd
  obtain ⟨ρ, h0, h1, h2⟩ := outer_collar hf hQ.isClosed_compl
    (fun x hx => by_contra fun k => hx (hcover x k))
  have hcol : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → w ∈ finDisc f ∧ localCoord f w ∈ O := fun w a b =>
    ⟨(h2 w a b).1, (hmem _).2 ⟨not_not.1 (h2 w a b).2.2, (h2 w a b).2.1⟩⟩
  set F : ℂ → ℝ := fun w => v (localCoord f w) - e with hF
  have hFh : HarmonicOnNhd F {w | ρ < ‖w‖ ∧ ‖w‖ < 1} := fun w hw =>
    (Lib.N80GreenDisk.harmonicAt_comp (u := v) (T := localCoord f) (hv _ (hcol w hw.1 hw.2).2)
      ((local_diff hf).analyticAt ((finDisc_open hf).mem_nhds (hcol w hw.1 hw.2).1))).sub
      (harmonicAt_const e)
  have hFK : ∀ w, ρ < ‖w‖ → ‖w‖ < 1 → |F w| ≤ K + |e| := fun w a b =>
    (abs_sub _ _).trans (add_le_add_left (hK _ (hcol w a b).2) _)
  have hFt : ∀ θ : ℝ, ∀ ψ : ℝ → ℝ, AngularTest ψ →
      Tendsto (fun n => ∫ w, sleeveDensity n ψ w * F (cis θ * w)) atTop (𝓝 0) := by
    intro θ ψ hψ
    have hs : ∀ t ∈ tsupport ψ, f (cis (θ + t)) ∈ W.side s := fun t _ =>
      hcover _ (disc_out hf (cis_norm _))
    have h3 := (ht f hf hi θ ψ hψ hs).sub_const (e * ∫ t, ψ t)
    rw [sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [P1252.sleeve_read (e := e) hf hQ hOo (fun z a b => (hmem z).2 ⟨a, b⟩) hv hK hg
      θ hψ hs, width_eventually h1] with n h4 hn
    rw [h4]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    by_cases hw : w ∈ sleeve n
    · have hb : w ∈ ball (0:ℂ) 1 := sleeve_sub n hw
      have h5 : localCoord f (cis θ * w) ∈ O := (hcol _ (by
        rw [norm_cis_mul]; have := hw.1; linarith) (by
        rw [norm_cis_mul]; exact mem_ball_zero_iff.1 hb)).2
      rw [disked, indicator_of_mem hb, P1252.rot, indicator_of_mem h5]
    · rw [density_off hw, zero_mul, zero_mul]
  obtain ⟨r, hr, hsm⟩ := vanish h0 h1 hFh hFK hFt hε
  refine ⟨(fun w => f (pt w)) '' closedBall 0 r, ?_, ?_, fun z hz hzL => ?_⟩
  · exact (isCompact_closedBall _ _).image_of_continuousOn
      ((chart_cont hf).mono (closedBall_subset_closedBall hr.le))
  · rintro _ ⟨w, hw, rfl⟩
    exact disc_in hf ((mem_closedBall_zero_iff.1 hw).trans_lt hr)
  · have hz2 := ((hmem z).1 hz).2
    obtain ⟨a, b⟩ := coord_spec hf hz2
    have h5 := hsm (coord f z) (not_le.1 fun k => hzL ⟨_, mem_closedBall_zero_iff.2 k, b⟩) a
    simp only [hF, local_coord hf hz2] at h5
    exact h5

end CriticalFK.P1372

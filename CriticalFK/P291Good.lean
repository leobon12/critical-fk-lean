import CriticalFK.P62BoundaryClassLimit
import CriticalFK.P87Critical
import CriticalFK.P149BoundaryLaw
import MoT.S03A9AD
import MoT.S03A2M

/-! P291, part 1: fields with a critical boundary length along the fixed sequence of parameters. The property passes to every
chart and to every continuous addition, and the length changes by the exact rule, for all charts and additions at once. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open MoT.S03A2 MoT.Sk03 P62.Boundary

/-- The fixed sequence of parameters. -/
def sq (n : ℕ) : ℝ := S01.nearParameter (S04.boundarySubsequence n)

theorem sub_mono : StrictMono S04.boundarySubsequence ∧ ∀ᵐ h ∂S01.wholePlaneLaw, ∃ μ,
    P62.Boundary.Limit univ sq (S03F1.evenFld hWin h) μ := by
  have hex := P62.Boundary.reference_exists P59.S32_E1_Existence_of
  have hR : S04.BoundaryReferenceSubsequence S04.boundarySubsequence := by
    simpa only [S04.boundarySubsequence, dite_eq_left hex] using hex.choose_spec
  exact hR

theorem sq_mem (n : ℕ) : sq n ∈ Ioo (0 : ℝ) 2 := P62.nearParameter_mem _

theorem sq_tendsto : Tendsto sq atTop (𝓝 2) :=
  (tendsto_nhdsWithin_iff.1 (P62.nearParameter_tendsto.comp sub_mono.1.tendsto_atTop)).1

/-- A field with a critical length on the edge `I`. -/
structure CG {U : Window} (I : Set ℝ) (h : Fld U) : Prop where
  good : ∀ n, Sk03.EdgeGood (sq n) I h
  lim : ∃ μ, P62.Boundary.Limit I sq h μ

theorem CG.event {U : Window} {I : Set ℝ} {h : Fld U} (H : CG I h) (n : ℕ) : S03A1B.EdgeEvent (sq n) I h :=
  ⟨(H.good n).lim, (H.good n).bands⟩

theorem crit_eq {U : Window} {I : Set ℝ} (hI : IsOpen I) {h : Fld U} {μ : Measure ℝ} (H : P62.Boundary.Limit I sq h μ) :
    S04.boundaryCritical U I h = μ := P62.Boundary.selected_eq hI H

theorem CG.spec {U : Window} {I : Set ℝ} (hI : IsOpen I) {h : Fld U} (H : CG I h) :
    P62.Boundary.Limit I sq h (S04.boundaryCritical U I h) := P62.Boundary.selected_spec hI H.lim

theorem cg_ae {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {P : Measure (Fld U)} (hP : LocGFFEdge U I P) :
    ∀ᵐ h ∂P, CG I h := by
  filter_upwards [P62.Boundary.good_class sq_mem sq_tendsto sub_mono.2 hI hP,
    ae_all_iff.2 fun n => S03A9A.edge_good (sq_mem n) hI hP] with h h1 h2
  exact ⟨h2, _, h1.1⟩

theorem cg_add {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {h : Fld U} (H : CG I h) {w : ℂ → ℝ}
    (hw : ContinuousOn w (points U ∪ onLine I)) : CG I (h + regular U w) ∧
      S04.boundaryCritical U I (h + regular U w) =
        (S04.boundaryCritical U I h).withDensity fun x => ENNReal.ofReal (Real.exp (w x)) := by
  have hl := limit_add hI (fun n => (sq_mem n).2) sq_tendsto (H.spec hI.1) H.event hw
  refine ⟨⟨fun n => ?_, _, hl⟩, crit_eq hI.1 hl⟩
  have e := (edge_weyl hI (H.event n) hw).1
  exact ⟨e.lim, e.bands, S03A2M.edgeTest_add hI hw (H.good n).test⟩

theorem reg_zero (U : Window) : regular U (fun _ => (0 : ℝ)) = 0 := by
  have h := S03S2.reg_add (W := U) (S03S2.loc_cont (continuousOn_const (c := (0 : ℝ)))) (S03S2.loc_cont (continuousOn_const (c := (0 : ℝ))))
  simpa using h

/-! ## Charts -/

variable {U V : Window} {I J : Set ℝ} {ψ : ℂ → ℂ} {g : ℝ → ℝ}

/-- `log |ψ'|`, with its values on the edge. -/
theorem exists_log (hJ : FlatEdge U J) (hψ : EdgeChart ψ V U I J g) :
    ∃ L : ℂ → ℝ, ContinuousOn L (points V ∪ onLine I) ∧ ∀ z ∈ points V, L z = Real.log ‖deriv ψ z‖ := by
  set L : ℂ → ℝ := fun z => if z ∈ points V then Real.log ‖deriv ψ z‖ else Real.log (deriv g z.re) with hL
  refine ⟨L, fun z hz => ?_, fun z hz => by simp [hL, hz]⟩
  by_cases hzV : z ∈ points V
  · refine ContinuousAt.continuousWithinAt (ContinuousAt.congr
      ((P87.conf_log_cont hψ.1).continuousAt (V.isOpen.mem_nhds hzV)) ?_)
    filter_upwards [V.isOpen.mem_nhds hzV] with w hw
    have hw' : w ∈ points V := hw
    simp only [hL, hw', ite_true]
  · obtain hz | ⟨x, hx, rfl⟩ := hz
    · exact absurd hz hzV
    obtain ⟨Ψ, ρ, r, -, R⟩ := S03A4.exists_refl hJ hψ hx
    have hin := S03A4.edge_inj hJ hψ
    have hB : Metric.ball (x : ℂ) ρ ∈ 𝓝 (x : ℂ) := Metric.isOpen_ball.mem_nhds R.center
    have hd := R.edge_deriv hin hψ.1.inj R.center
    have hne : deriv Ψ x ≠ 0 := by
      intro h0
      have := hd.2.2
      rw [h0] at this
      exact hd.2.1.ne' (by exact_mod_cast this.symm)
    have hc : ContinuousAt (fun w => Real.log ‖deriv Ψ w‖) x :=
      ContinuousAt.log ((R.diff.analyticAt hB).deriv.continuousAt.norm) (norm_ne_zero_iff.2 hne)
    have hv : ∀ w ∈ Metric.ball (x : ℂ) ρ, w ∈ points V ∪ onLine I → L w = Real.log ‖deriv Ψ w‖ := by
      intro w hw hwm
      by_cases hwV : w ∈ points V
      · have : Ψ =ᶠ[𝓝 w] ψ := by
          filter_upwards [(V.isOpen.inter Metric.isOpen_ball).mem_nhds ⟨hwV, hw⟩] with v hv
          exact R.eqOn v hv.2 ((R.dom v hv.2).1 hv.1)
        simp only [hL, hwV, ite_true, this.deriv_eq]
      · obtain h | ⟨y, hy, rfl⟩ := hwm
        · exact absurd h hwV
        have h2 := R.edge_deriv hin hψ.1.inj hw
        simp only [hL, hwV, ite_false, Complex.ofReal_re]
        rw [h2.2.2, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
    refine (hc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_)
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with w h1 h2
      exact hv w h1 h2
    · exact hv _ R.center (Or.inr ⟨x, hx, rfl⟩)

/-- The chart with the charge at 2 is the chart at `γ` with a continuous addition. -/
theorem chg_two (γ : ℝ) (hψ : EdgeChart ψ V U I J g) {L : ℂ → ℝ} (_hL : ContinuousOn L (points V ∪ onLine I))
    (hLe : ∀ z ∈ points V, L z = Real.log ‖deriv ψ z‖) (h : Fld U) :
    chg 2 V ψ h = chg γ V ψ h + regular V (fun z => (2 - Q γ) * L z) := by
  have e := P87.charged_eq hψ.1 γ 2 (u := fun _ => 0) continuousOn_const h
  have e2 := P87.charged_eq hψ.1 2 2 (u := fun _ => 0) continuousOn_const h
  have q2 : Q 2 = 2 := by unfold Q QuantumZipper.Qc; norm_num
  rw [e] at e2
  have h0 : regular V (fun z => (2 - Q 2) * Real.log ‖deriv ψ z‖ + 0) = 0 := by
    rw [q2]; simp only [sub_self, zero_mul, add_zero]
    exact reg_zero V
  rw [h0, add_zero] at e2
  rw [← e2]
  congr 1
  exact S03S2.reg_congr fun z hz => by rw [hLe z hz, add_zero]

/-- **The rule of the critical length for a chart.** -/
theorem cg_chart (hJ : FlatEdge U J) {h : Fld U} (H : CG J h) (hψ : EdgeChart ψ V U I J g) :
    CG I (chg 2 V ψ h) ∧ ∀ B ⊆ I, MeasurableSet B →
      S04.boundaryCritical V I (chg 2 V ψ h) B = S04.boundaryCritical U J h (g '' B) := by
  obtain ⟨L, hL, hLe⟩ := exists_log hJ hψ
  have hI := hψ.2.1
  have hch := S03A4.edge_isChart hJ hψ
  have hin := S03A4.edge_inj hJ hψ
  set G : ℝ → ℝ := Function.invFunOn g I
  have hi : P87.Inj I J g G := P87.Inj.of_open hch.openV hch.maps hch.cont hch.opn fun x hx => hin.leftInvOn_invFunOn hx
  have hu n : ContinuousOn (fun z => (2 - Q (sq n)) * L z) (points V ∪ onLine I) := continuousOn_const.mul hL
  have k n := S03A4.edge_chart (sq_mem n) hJ (H.good n) hψ
  have hb n : S04.boundaryBelow (sq n) I (chg 2 V ψ h) =
      (P87.pull I g G (S04.boundaryBelow (sq n) J h)).withDensity
        (fun x => ENNReal.ofReal (Real.exp (sq n * (2 - Q (sq n)) * (L x / 2)))) := by
    rw [chg_two (sq n) hψ hL hLe]
    unfold S04.boundaryBelow
    rw [S03A9A.edge_add hI (k n).2.2.1 (hu n), hi.pull_smul, withDensity_smul_measure,
      hi.eq_pull (P87.edgeLen_local _ _).1 (k n).2.2.2]
    congr 3
    funext x
    congr 2
    ring
  have hloc n K (hK : IsCompact K) (hKJ : K ⊆ J) := (P62.Boundary.below_local (sq_mem n).2 J h).2 K hK hKJ
  have hLR : ContinuousOn (fun x : ℝ => L x / 2) I :=
    (hL.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr ⟨x, hx, rfl⟩).div_const 2
  have hV := P87.vague_weight hi.openV (fun n => P87.pull_off hi.openV _) (fun n K hK hKI => hi.pull_finite (hloc n) hK hKI)
    (hi.vg (H.spec hJ.1)) (P87.residual_tendsto sq_tendsto) hLR
  simp only [← hb] at hV
  refine ⟨⟨fun n => ?_, _, hV⟩, fun B hB hBm => ?_⟩
  · rw [chg_two (sq n) hψ hL hLe]
    have e := (edge_weyl hI (γ := sq n) (h := chg (sq n) V ψ h) ⟨(k n).2.2.1.lim, (k n).2.2.1.bands⟩ (hu n)).1
    exact ⟨e.lim, e.bands, S03A2M.edgeTest_add hI (hu n) (k n).2.2.1.test⟩
  · rw [crit_eq hI.1 hV, hi.pull_apply _ hBm hB]

end CriticalFK.P291

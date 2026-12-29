import CriticalFK.P462Slow
import CriticalFK.P214Push
import CriticalFK.P103Topology
import CriticalFK.P112Basic
import MoT.S05M2
import InteractingSLE.Foundations.Complex.RiemannMap
import IGBlueprint.Lib.N28_2AccessBoundary

/-! P462, 6: the chart of a loop is the normalized Riemann map, and it is continuous on the closed disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44

variable {h : HField} {n : ℕ}

theorem toHalf_diff : DifferentiableOn ℂ toHalf IGBlueprint.D := by
  unfold toHalf
  exact DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw => ne_one hw

/-- The chart of the cell, moved to the half-plane. -/
theorem exists_map (H : Ok h) (hn : S10.CellIndex dWin (loopLayer h) n) : ∃ F : ℂ → ℂ,
    ContinuousOn F (Metric.closedBall 0 1) ∧ IsConformalBijection F (Metric.ball 0 1) (filling h n) := by
  obtain ⟨hJ, hD⟩ := H.jordan n hn
  obtain ⟨f, -, h1, -, h3, h4, -⟩ := P214.exists_jordanMap hJ
  have hs : points (S10.cell dWin (loopLayer h) n) ⊆ IGBlueprint.D := subset_closure.trans hD
  rw [P214.closure_D] at h4
  have hm : MapsTo f (Metric.closedBall 0 1) (closure (points (S10.cell dWin (loopLayer h) n))) := by
    have h5 : ContinuousOn f (closure IGBlueprint.D) := by rw [P214.closure_D]; exact h4
    have := h5.image_closure
    rw [P214.closure_D, h3.image_eq] at this
    exact fun z hz => this (mem_image_of_mem f hz)
  refine ⟨toHalf ∘ f, toHalf_cont.comp h4 fun z hz => hD (hm hz), toHalf_diff.comp h1 fun z hz => hs (h3.mapsTo hz), ?_⟩
  exact (toHalf_inj.mono hs).bijOn_image.comp h3

theorem filling_open (H : Ok h) (hn : S10.CellIndex dWin (loopLayer h) n) : IsOpen (filling h n) := by
  obtain ⟨F, -, hF, hb⟩ := exists_map H hn
  rw [← hb.image_eq]
  exact QuantumZipper.CA.isOpen_image_of_injOn' Metric.isOpen_ball hF hb.injOn

theorem filling_ne_univ : filling h n ≠ univ := by
  intro e
  have hx : (-(2 * Complex.I) : ℂ) ∈ filling h n := e ▸ mem_univ _
  obtain ⟨w, hw, k⟩ := hx
  have hw' : w ∈ IGBlueprint.D := by
    have h2 : w ∈ points dWin := P202.cell_le' dWin (loopLayer h) n hw
    rwa [show points dWin = IGBlueprint.D from Metric.isOpen_ball.interior_eq] at h2
  have h1 := ne_one hw'
  unfold toHalf at k
  rw [div_eq_iff h1] at k
  have : (4 : ℂ) * Complex.I = 0 := by linear_combination k
  simp at this

theorem cpt_filling (H : Ok h) (hn : S10.CellIndex dWin (loopLayer h) n) {p : ℂ} (hp : p ∈ filling h n) :
    points (MoT.S05M2.cpt (win (filling h n)) p) = filling h n := by
  obtain ⟨F, -, hF, hb⟩ := exists_map H hn
  have e : points (win (filling h n)) = filling h n := (filling_open H hn).interior_eq
  show connectedComponentIn (points (win (filling h n))) p = _
  rw [e]
  refine IsPreconnected.connectedComponentIn ?_ hp
  rw [← hb.image_eq]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image _ hF.continuousOn

theorem filling_disky (H : Ok h) (hn : S10.CellIndex dWin (loopLayer h) n) {p : ℂ} (hp : p ∈ filling h n) :
    MoT.S05M2.Disky (win (filling h n)) p := by
  obtain ⟨F, -, hF⟩ := exists_map H hn
  refine ⟨?_, ?_, ?_⟩
  · have e : points (win (filling h n)) = filling h n := (filling_open H hn).interior_eq
    rw [e]; exact hp
  · rw [cpt_filling H hn hp]
    exact InteractingSLE.isSimplyConnected_of_isConformalBijection Metric.isOpen_ball hF
      (InteractingSLE.isSimplyConnected_ball 0 one_pos)
  · rw [cpt_filling H hn hp]; exact filling_ne_univ

/-- The base point of the chart. -/
def base (h : HField) (n : ℕ) : ℂ := S05.rationalPoint (S05.firstProbe (filling h n))

theorem base_mem (H : Ok h) (hn : S10.CellIndex dWin (loopLayer h) n) : base h n ∈ filling h n := by
  have hne : (filling h n).Nonempty := ⟨_, mem_image_of_mem _ (index_mem hn)⟩
  have hx : ∃ m, S05.rationalPoint m ∈ filling h n := by
    obtain ⟨z, hz, ⟨m, rfl⟩⟩ := P202.denseRange_rationalPoint.inter_open_nonempty _ (filling_open H hn) hne
    exact ⟨m, hz⟩
  unfold base S05.firstProbe
  rw [dite_eq_left hx]
  exact Nat.find_spec hx

/-- Any chart of a filling extends to the closed disk. -/
theorem chart_extends (H : Ok h) (hn : S10.CellIndex dWin (loopLayer h) n) {f : ℂ → ℂ}
    (hf : S05.IsComponentChart (filling h n) f) : ∃ G, ContinuousOn G (Metric.closedBall 0 1) ∧ EqOn G f IGBlueprint.D := by
  obtain ⟨F, hFc, hF⟩ := exists_map H hn
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ∈ F '' Metric.ball 0 1 := fun z hz => hF.2.image_eq ▸ hf.2.mapsTo hz
  let φ : ℂ → ℂ := Function.invFunOn F (Metric.ball 0 1) ∘ f
  have h1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ∈ Metric.ball (0 : ℂ) 1 ∧ F (φ z) = f z := fun z hz =>
    ⟨Function.invFunOn_mem (hmem z hz), Function.invFunOn_eq (hmem z hz)⟩
  have hφ : IsConformalBijection φ (Metric.ball 0 1) (Metric.ball 0 1) := by
    refine ⟨(Lib.N28_2.differentiableOn_invFunOn_ball hF.1 hF.2.injOn).comp hf.1 hmem, fun z hz => (h1 z hz).1,
      fun z hz w hw e => hf.2.injOn hz hw ?_, fun w hw => ?_⟩
    · rw [← (h1 z hz).2, ← (h1 w hw).2, e]
    · obtain ⟨z, hz, e⟩ := hf.2.surjOn (hF.2.mapsTo hw)
      exact ⟨z, hz, hF.2.injOn (h1 z hz).1 hw ((h1 z hz).2.trans e)⟩
  obtain ⟨u, a, hu, ha, e⟩ := InteractingSLE.exists_eqOn_mul_diskMobius_of_isConformalBijection hφ
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have hc : ContinuousOn (fun z => u * QuantumZipper.CA.diskMobius a z) (Metric.closedBall 0 1) :=
    continuousOn_const.mul (QuantumZipper.CA.differentiableOn_diskMobius ha').continuousOn
  have hcl : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  have hm : MapsTo (fun z => u * QuantumZipper.CA.diskMobius a z) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    have h2 : MapsTo (fun z => u * QuantumZipper.CA.diskMobius a z) (Metric.ball 0 1) (Metric.ball 0 1) :=
      fun z hz => e hz ▸ hφ.2.mapsTo hz
    have := h2.closure_of_continuousOn (hcl ▸ hc)
    rwa [hcl] at this
  refine ⟨F ∘ fun z => u * QuantumZipper.CA.diskMobius a z, hFc.comp hc hm, fun z hz => ?_⟩
  show F (u * QuantumZipper.CA.diskMobius a z) = f z
  have e' : φ z = u * QuantumZipper.CA.diskMobius a z := e hz
  rw [← e', (h1 z hz).2]

/-- **The chart of a loop.** -/
theorem chart_spec (H : Ok h) (hn : S10.CellIndex dWin (loopLayer h) n) :
    ContinuousOn (loopChart h n) (Metric.closedBall 0 1) ∧
    EqOn (loopChart h n) (MoT.S05M2.rmap (win (filling h n)) (base h n)) (Metric.ball 0 1) := by
  have hb := base_mem H hn
  have hD := filling_disky H hn hb
  have hc := cpt_filling H hn hb
  have hN := MoT.S05M2.rmap_isNorm hD
  have hx : ∃ f : ℂ → ℂ, S05.IsComponentChart (filling h n) f ∧ f 0 = S05.rationalPoint (S05.firstProbe (filling h n)) ∧
      (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re := by
    have hp := Complex.pos_iff.1 hN.2.2
    have hb' := hN.1.2
    rw [hc] at hb'
    exact ⟨_, ⟨hN.1.1, hb'⟩, hN.2.1, hp.2.symm, hp.1⟩
  have e1 : loopChart h n = S05.radialExtension hx.choose := dite_eq_left hx
  obtain ⟨h1, h2, h3, h4⟩ := hx.choose_spec
  obtain ⟨G, hG, hGe⟩ := chart_extends H hn h1
  rw [e1]
  constructor
  · exact hG.congr (P103.radial_eq hG hGe)
  · refine (P112.radial_ball _).trans ?_
    exact MoT.S05M2.rmap_unique hD ⟨⟨h1.1, hc.symm ▸ h1.2⟩, h2, Complex.pos_iff.2 ⟨h4, h3.symm⟩⟩

end CriticalFK.P462

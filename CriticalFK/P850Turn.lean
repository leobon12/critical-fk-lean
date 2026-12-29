import CriticalFK.P601Density
import CriticalFK.P603Free

/-! P850, 3: the disk of S04 read in the chart with the mark `z` at 0, turned by the angle `θ`: measurability, the chart, and the total area. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P850
open S04 S49 P88
attribute [local irreducible] chg P607.centered P607.pointField

theorem measurable_turn (γ : ℝ) : Measurable fun q : ℝ × PField => turnBy γ q.1 q.2 := by
  have h := S05M6.measurable_chg_family (U := pWin) (V := pWin) γ (F := fun (θ : ℝ) u => Complex.exp (θ * Complex.I) * u)
    (fun θ => P603.conf_rot (Complex.norm_exp_ofReal_mul_I θ)) fun z _ => by
      have : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I) * z := by fun_prop
      exact this.measurable
  exact h.comp measurable_swap

theorem marked_sfin {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) (l : ℝ) : SFinite (markedDisk γ l) := by
  let κ : Kernel DiskState (DiskState × ℂ) := ⟨fun d => (d.2.1 : Measure ℂ).map (Prod.mk d), P607.measurable_finite_graph measurable_snd.fst⟩
  have : IsSFiniteKernel κ := P430.sFinite_kernel κ fun d => by
    change IsFiniteMeasure ((d.2.1 : Measure ℂ).map (Prod.mk d))
    infer_instance
  have := P101.disk_prob hγ l
  exact inferInstanceAs (SFinite (κ ∘ₘ diskLaw γ l))

/-- The field `h` of the strip in the chart with the mark `z` at 0, turned by `θ`. -/
def seen (γ θ : ℝ) (h : StripField) (z : ℂ) : PField :=
  turnBy γ θ (P607.centered γ (S05.unitField γ (h, 0, 0)) z (-1))

theorem measurable_seen (γ : ℝ) : Measurable fun p : (ℝ × DiskState) × ℂ => seen γ p.1.1 p.1.2.1 p.2 := by
  have h1 : Measurable fun p : (ℝ × DiskState) × ℂ => S05.unitField γ (p.1.2.1, 0, 0) :=
    (P104.measurable_unitField γ).comp (measurable_fst.snd.fst.prodMk measurable_const)
  have h2 : Measurable fun p : (ℝ × DiskState) × ℂ => P607.centered γ (S05.unitField γ (p.1.2.1, 0, 0)) p.2 (-1) :=
    (P607.measurable_centered γ).comp (h1.prodMk (measurable_snd.prodMk measurable_const))
  exact (measurable_turn γ).comp (measurable_fst.fst.prodMk h2)

theorem seen_disc (γ θ : ℝ) (d : DiskState) {z : ℂ} (hz : ‖z‖ < 1) : seen γ θ d.1 z = turnBy γ θ (discOf γ (d, z)) := by
  unfold seen
  exact congrArg (turnBy γ θ) (P607.centered_discOf γ (d, z) hz)

/-- The chart. -/
def seenChart (θ : ℝ) (z u : ℂ) : ℂ := Complex.log (uncayley (rootMap z (Complex.exp (θ * Complex.I) * u)))

theorem conf_seenChart (θ : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : Conf (seenChart θ z) pWin quantumStrip :=
  (P104.conf_strip.comp (P607.conf_rootMap hz)).comp (P603.conf_rot (Complex.norm_exp_ofReal_mul_I θ))

theorem seen_chart (γ θ : ℝ) (h : StripField) {z : ℂ} (hz : ‖z‖ < 1) : seen γ θ h z = chg γ pWin (seenChart θ z) h := by
  rw [seen_disc γ θ (h, 0, 0) hz]
  unfold turnBy discOf
  exact chg_comp γ (P104.conf_strip.comp (P607.conf_rootMap hz)) (P603.conf_rot (Complex.norm_exp_ofReal_mul_I θ)) h

/-! ## The total area does not change -/

def rot (θ : ℝ) : DiskAut := ⟨(0, Complex.exp (θ * Complex.I)), by simp [Complex.norm_exp_ofReal_mul_I]⟩

theorem rot_map (θ : ℝ) (z : ℂ) : autMap (rot θ) z = Complex.exp (θ * Complex.I) * z := by
  simp [autMap, rot]

theorem turn_half (γ θ : ℝ) (k : HField) :
    turnBy γ θ (chg γ pWin uncayley k) = chg γ pWin uncayley (moved γ (rot θ) k) := by
  unfold turnBy moved
  rw [chg_comp γ P625.conf_unc_p (P603.conf_rot (Complex.norm_exp_ofReal_mul_I θ)), chg_comp γ (conf_act _) P625.conf_unc_p]
  apply S03S2.chg_congr'
  intro z hz
  show uncayley (Complex.exp (θ * Complex.I) * z) = uncayley (autMap (rot θ) (S04.cayley (uncayley z)))
  rw [cayley_uncayley (ne_one_of (mem_disk.1 (P603.p_le_d hz))), rot_map]

theorem mass_critical {d : DiskState} (H : P601.CriticalReady d) {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    mass 2 (seen 2 θ d.1 z) = (d.2.1 : Measure ℂ) univ := by
  have hf := H.2.1.moved (P607.fromPoint z hz)
  have hu : ∀ {k : HField}, P470.Fine k → ∀ g, P470.AM (moved 2 g k) univ = P470.AM k univ := fun {k} hk g => by
    rw [← P470.AM_cov hk g, Measure.map_apply (measurable_autMap g) MeasurableSet.univ, preimage_univ]
  have he := P470.state_area H.2.1
  rw [← H.1] at he
  rw [seen_disc 2 θ d hz, P625.discOf_halfDisk (d, z) hz, turn_half]
  simp only [S49.mass, S41.area, ite_true]
  rw [P601.critical_punctured_half (hf.moved (rot θ)), hu hf, hu H.2.1, he]
  rfl

theorem mass_below {γ : ℝ} (hγ : Subcritical γ) {d : DiskState} (H : P601.BelowReady γ d) {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    mass γ (seen γ θ d.1 z) = (d.2.1 : Measure ℂ) univ := by
  have hm := P90.sub_mem hγ
  have hf := H.2.1.onto hm (P104.act_onto (P607.fromPoint z hz))
  have hn := P601.qarea_noatoms_chg hm H.2.1.area H.2.2 (conf_act (P607.fromPoint z hz))
  have hf' := hf.onto hm (P104.act_onto (rot θ))
  have hn' := P601.qarea_noatoms_chg hm hf.area hn (conf_act (rot θ))
  have hu : ∀ {k : HField}, P104.Fine γ k → ∀ g, P104.AM γ (moved γ g k) univ = P104.AM γ k univ := fun {k} hk g => by
    rw [← P104.AM_cov hγ hk g, Measure.map_apply (measurable_autMap g) MeasurableSet.univ, preimage_univ]
  have he := P104.state_area hγ H.2.1
  rw [← H.1] at he
  rw [seen_disc γ θ d hz, P601.discOf_halfOf γ (d, z) hz, turn_half]
  unfold S49.mass
  refine (congrArg (fun μ : Measure ℂ => μ univ) (P601.below_punctured_half hγ hf'.area hn')).trans ?_
  exact (hu hf (rot θ)).trans ((hu H.2.1 _).trans (congrArg (fun μ : Measure ℂ => μ univ) he.symm))

/-- **The total area of the turned disk**, for all marks and angles at once. -/
theorem mass_seen {γ l : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hl : 0 < l) :
    ∀ᵐ d ∂diskLaw γ l, ∀ z : ℂ, ‖z‖ < 1 → ∀ θ, mass γ (seen γ θ d.1 z) = (d.2.1 : Measure ℂ) univ := by
  rcases hγ with hγ | rfl
  · exact (P601.below_ready hγ l).mono fun d hd z hz θ => mass_below hγ hd hz θ
  · exact (P601.critical_ready hl).mono fun d hd z hz θ => mass_critical hd hz θ

theorem marked_inside {γ l : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hl : 0 < l) : ∀ᵐ d ∂markedDisk γ l, ‖d.2‖ < 1 := by
  rcases hγ with hγ | rfl
  exacts [P601.below_mark_inside hγ, P607.markedDisk_inside hl]

theorem area_inside {γ l : ℝ} (hγ : Subcritical γ ∨ γ = 2) (hl : 0 < l) :
    ∀ᵐ d ∂diskLaw γ l, ∀ᵐ z ∂(d.2.1 : Measure ℂ), ‖z‖ < 1 := by
  rcases hγ with hγ | rfl
  · filter_upwards [P601.below_ready hγ l] with d hd
    have he := P104.state_area hγ hd.2.1
    rw [← hd.1] at he
    rw [he, ae_iff]
    simpa only [Metric.ball, dist_zero_right, Set.compl_setOf] using P104.AM_ball γ (MoT.Anc6.ofStrip γ d.1)
  · exact P607.disk_area_inside hl

end CriticalFK.P850

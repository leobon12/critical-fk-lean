import CriticalFK.P460Trans
import CriticalFK.S44StatementsMap
import CriticalFK.P289Geom
import IGBlueprint.Lib.N34_4OfChordMeas
import IGBlueprint.Lib.N10_9MsFin
import IGBlueprint.Lib.N6_3FinFront
import IGBlueprint.Lib.N80_5FinGrwRay
import IGBlueprint.Lib.N5_4GraphLaw

/-! P460: the trunk; `S44.Q13_trunk`, without hypotheses. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P460
open CriticalFK.P25

/-! ### A path does not follow a null set of real points -/

theorem realPt_cont : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

/-- A path without double points does not stay in the image of a null set of real points. -/
theorem no_arc₀ {g : SphereMap} (gc : ContinuousOn g (closure half)) (gi : InjOn g (closure half)) {R : Set ℝ}
    (h0 : volume R = 0) {γ : ℝ≥0 → Sph} (hγ : Continuous γ) (hi : Function.Injective γ) {a b : ℝ≥0} (hab : a < b)
    (h : ∀ u ∈ Ioo a b, ∃ x ∈ R, γ u = g (realPt x)) : False := by
  choose! X hX hXg using h
  have hK : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have he : IsClosedEmbedding fun z : closure half => g z :=
    (continuousOn_iff_continuous_domRestrict.1 gc).isClosedEmbedding fun x y e => Subtype.ext (gi x.2 y.2 e)
  have h1 : Continuous fun u : Ioo a b => (⟨realPt (X u), Lib.N9_8.realPt_mem_closure_half _⟩ : closure half) := by
    rw [he.isEmbedding.continuous_iff]
    exact (hγ.comp continuous_subtype_val).congr fun u => hXg u u.2
  have h2 : ContinuousOn X (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h3 : Continuous fun u : Ioo a b => IGBlueprint.pt ((X u : ℝ) : ℂ) := continuous_subtype_val.comp h1
    have h4 : Continuous fun u : Ioo a b => ((X u : ℝ) : ℂ) :=
      OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2 h3
    exact (Complex.continuous_re.comp h4).congr fun u => Complex.ofReal_re _
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  have hc : c ∈ Ioo a b := ⟨hac, hcb⟩
  have hd : d ∈ Ioo a b := ⟨hac.trans hcd, hdb⟩
  have hne : X c ≠ X d := fun e => hcd.ne (hi (by rw [hXg c hc, hXg d hd, e]))
  have hs : uIcc (X c) (X d) ⊆ R :=
    ((isPreconnected_Ioo.image X h2).ordConnected.uIcc_subset ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩).trans
      (image_subset_iff.2 hX)
  have h5 := measure_mono_null hs h0
  rw [uIcc, Real.volume_Icc, max_sub_min_eq_abs, ENNReal.ofReal_eq_zero] at h5
  exact absurd h5 (not_le.2 (abs_pos.2 (sub_ne_zero.2 hne.symm)))

/-- The same when the path may also be at the image of the pole. -/
theorem no_arc {g : SphereMap} (gc : ContinuousOn g (closure half)) (gi : InjOn g (closure half)) {R : Set ℝ}
    (h0 : volume R = 0) {γ : ℝ≥0 → Sph} (hγ : Continuous γ) (hi : Function.Injective γ) {a b : ℝ≥0} (hab : a < b)
    (h : ∀ u ∈ Ioo a b, γ u = g pole ∨ ∃ x ∈ R, γ u = g (realPt x)) : False := by
  by_cases hp : ∃ u ∈ Ioo a b, γ u = g pole
  · obtain ⟨u, hu, e⟩ := hp
    refine no_arc₀ gc gi h0 hγ hi hu.1 fun v hv => (h v ⟨hv.1, hv.2.trans hu.2⟩).resolve_left fun e' => ?_
    exact hv.2.ne (hi (e'.trans e.symm))
  · push Not at hp
    exact no_arc₀ gc gi h0 hγ hi hab fun u hu => (h u hu).resolve_left (hp u hu)

/-! ### The trunk of a chord -/

/-- The clock. -/
def tk (u : ℝ≥0) : ℝ := (u : ℝ) / (1 + u)

theorem tk_mem (u : ℝ≥0) : tk u ∈ Ico (0 : ℝ) 1 := by
  have h : (0 : ℝ) ≤ u := u.2
  exact ⟨by unfold tk; positivity, by unfold tk; rw [div_lt_one (by positivity)]; linarith⟩

theorem tk_cont : Continuous tk :=
  NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe) fun u => by
    have h : (0 : ℝ) ≤ u := u.2
    positivity

theorem tk_inj : Function.Injective tk := fun u v e => by
  have h : (0 : ℝ) ≤ u := u.2
  have h' : (0 : ℝ) ≤ v := v.2
  unfold tk at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  exact NNReal.coe_injective (by linarith)

theorem tk_lim : Tendsto tk atTop (𝓝 1) := by
  have h1 : Tendsto (fun u : ℝ≥0 => 1 - (1 + (u : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)))
  rw [sub_zero] at h1
  refine h1.congr fun u => ?_
  have h : (0 : ℝ) ≤ u := u.2
  unfold tk; field_simp; ring

section
variable {h : HField} (hs : (S44.line h).Simple) (hc : halfChord (S44.line h))
include hs hc

theorem trunk_pt (u : ℝ≥0) : IGBlueprint.pt (S44.trunkAt h u) = (S44.line h).run (tk u) := by
  refine QMeas.pt_value fun e => ?_
  have h1 := hs ⟨(tk_mem u).1, (tk_mem u).2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans hc.2.1.symm)
  exact (tk_mem u).2.ne h1

theorem trunk_cont : Continuous (S44.trunkAt h) :=
  OnePoint.isOpenEmbedding_coe.isEmbedding.continuous_iff.2
    (((Lib.N17_2Window.continuous_run _).comp tk_cont).congr fun u => (trunk_pt hs hc u).symm)

theorem trunk_inj : Function.Injective (S44.trunkAt h) := fun u v e =>
  tk_inj (hs ⟨(tk_mem u).1, (tk_mem u).2.le⟩ ⟨(tk_mem v).1, (tk_mem v).2.le⟩
    (by rw [← trunk_pt hs hc, ← trunk_pt hs hc, e]))

theorem trunk_trace (u : ℝ≥0) : IGBlueprint.pt (S44.trunkAt h u) ∈ (S44.line h).trace := by
  rw [trunk_pt hs hc]; exact Lib.N9_8.run_mem_trace _ _

theorem trunk_im (u : ℝ≥0) : 0 ≤ (S44.trunkAt h u).im :=
  Lib.N6_3Fin.closure_half_coe (hc.2.2 (trunk_trace hs hc u))

theorem trunk_zero : S44.trunkAt h 0 = 0 := by
  refine OnePoint.coe_injective ?_
  show IGBlueprint.pt _ = IGBlueprint.pt _
  rw [trunk_pt hs hc, show tk 0 = 0 by simp [tk]]
  exact hc.1

theorem trunk_lim : Tendsto (fun u => IGBlueprint.pt (S44.trunkAt h u)) atTop (𝓝 pole) := by
  have h1 := ((Lib.N17_2Window.continuous_run (S44.line h)).tendsto 1).comp tk_lim
  rw [show (S44.line h).run 1 = pole from hc.2.1] at h1
  exact h1.congr fun u => (trunk_pt hs hc u).symm

theorem trunk_real (h0 : volume (S44.line h).realTrace = 0) : interior {u | (S44.trunkAt h u).im = 0} = ∅ := by
  by_contra hne
  obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨b, hub, hb⟩ := exists_Ico_subset_of_mem_nhds (mem_interior_iff_mem_nhds.1 hu) ⟨u + 1, by simp⟩
  refine no_arc₀ (g := id) continuousOn_id (injOn_id _) h0 (OnePoint.continuous_coe.comp (trunk_cont hs hc))
    (OnePoint.coe_injective.comp (trunk_inj hs hc)) hub fun v hv => ⟨(S44.trunkAt h v).re, ?_, ?_⟩
  all_goals
    have h1 : (S44.trunkAt h v).im = 0 := hb ⟨hv.1.le, hv.2⟩
    have h2 : (((S44.trunkAt h v).re : ℝ) : ℂ) = S44.trunkAt h v := Complex.ext rfl h1.symm
  · show IGBlueprint.pt _ ∈ (S44.line h).trace
    rw [h2]; exact trunk_trace hs hc v
  · show IGBlueprint.pt _ = IGBlueprint.pt _
    rw [h2]

end

theorem trunk_meas : Measurable S44.trunkAt :=
  Measurable.of_eval fun u =>
    Lib.N34_4.OfChordMeas.measurable_value.comp ((Lib.N10_9Fin.measurable_run (tk u)).comp line_meas)

theorem line_law : zeroLaw.map S44.line = S41.trunkLaw 2 := by
  have hw : (Word.adjacent (-1) (-1)).ordered := Lib.N3_2.ordered_adj (-1) (-1)
  rw [S41.trunkLaw_two, ← field0]
  exact (Lib.N5_4.hasLawOn_graphPath (show (0 : ℝ) < 4 by norm_num) hw).2

/-- **`S44.Q13_trunk`**, without hypotheses. -/
theorem Q13_trunk_of : CriticalFK.S44.Q13_trunk := by
  refine ⟨line_meas, trunk_meas, line_law, ?_⟩
  have h1 := P289.goodShape (Lib.N7_1.legal_adj (show (-2 : ℝ) < -1 by norm_num) (show (-2 : ℝ) < -1 by norm_num))
  have h2 := P289.chord_geometry ord4 (show (-2 : ℝ) < -1 by norm_num) (show (-2 : ℝ) < -1 by norm_num)
  have e : S41.trunkLaw 2 = chordal 4 (Word.adjacent (-1) (-1)) := S41.trunkLaw_two
  have h3 := h1.and h2
  change ∀ᵐ c ∂chordal 4 (Word.adjacent (-1) (-1)), _ at h3
  rw [← e, ← line_law] at h3
  filter_upwards [ae_of_ae_map line_meas.aemeasurable h3] with h hh
  have hs := hh.1.1
  have hc := hh.1.2.1
  refine ⟨hh.1, ?_, trunk_cont hs hc, trunk_inj hs hc, trunk_zero hs hc, trunk_im hs hc, trunk_lim hs hc,
    trunk_real hs hc hh.1.2.2.2.1⟩
  have e2 : (fun s : Side => s.select (-1 : ℝ) (-1)) = fun _ => -1 := funext fun s => by cases s <;> rfl
  exact e2 ▸ hh.2

end CriticalFK.P460

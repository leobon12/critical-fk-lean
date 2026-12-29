import CriticalFK.P1877Plan
import CriticalFK.P1746Shell
import CriticalFK.P1464Metric
import CriticalFK.P46FixedComparison

/-! P1952: the event of the fields with moduli of the metric (`P1877.Gap2`). The metric of the read field in the ring is tested by
`P1464.tested` (closed conditions with both moduli); the chart metric in a safe shell is the weight times this metric. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1952
open I01 P567 P1877 P1464

variable {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric}

theorem mem_window {w : ℂ} : w ∈ (shellWindow : Set ℂ) ↔ 3/4 < ‖w‖ ∧ ‖w‖ < 4 := by
  change shellGeometry.inner - shellGeometry.clearance < ‖w‖ ∧ ‖w‖ < shellGeometry.enlargement ↔ _
  norm_num [shellGeometry]

/-- The ring of a safe shell lies in the chart. -/
theorem placed_sub {c : S15.GridCode} (hc : Safe c) : (P1746.placed c shellWindow : Set ℂ) ⊆ prototypeChart.1 := by
  intro z hz
  obtain ⟨hr, h⟩ := full_of_safe hc
  obtain ⟨w, rfl⟩ : ∃ w, P1746.chart c w = z := ⟨_, P1746.chart_back c z⟩
  obtain ⟨y, hy⟩ := h w (mem_window.1 (P1746.mem_placed.1 hz)).2.le
  have h1 : P1746.chart c w = y.1 := by rw [← hy]; exact P1746.chart_back c y.1
  rw [h1]; exact y.2

/-- The read field is the field in the coordinates of the shell, with the height of the label. -/
theorem zoom_field (c : S15.GridCode) {V : Window} (hV : MoT.Conf (P1746.chart c) shellWindow V) (F : FieldPair) :
    (zoom c F).1 = shift (MoT.chg 2 shellWindow (P1746.chart c) (restrictField V F.1)) ((actualShell c).label * Real.log 2) := by
  have h1 : (zoom c F).1 = shift (MoT.S03F1.comp shellWindow (P1746.chart c) F.1)
      (2 * Real.log (actualShell c).radius + (actualShell c).label * Real.log 2) := rfl
  have hI := P1746.chart_onto c shellWindow
  have hT : P1746.placed c shellWindow ≤ V := fun z hz => by
    obtain ⟨w, rfl⟩ : ∃ w, P1746.chart c w = z := ⟨_, P1746.chart_back c z⟩
    exact hV.maps (P1746.mem_placed.1 hz)
  rw [h1, ← MoT.S03S2.chg_rest 2 (MoT.ConfOnto.conf hI) hT, P02.restrictField_restrict hT le_top, P1746.chg_chart,
    MoT.S03S2.comp_rest (MoT.ConfOnto.conf hI) le_top, P1746.shift_shift']

theorem chart_into {c : S15.GridCode} (hc : Safe c) : MoT.Conf (P1746.chart c) shellWindow prototypeChart.1 :=
  P1746.chart_conf c _ _ fun _ hw => placed_sub hc (P1746.mem_placed.2 hw)

/-- The metric of the field in a safe shell is the weight times the metric of the read field. -/
theorem read_ae (hD : ST2.IsCriticalDG ξ D) (hx : IsOrdinaryExtraction x) {c : S15.GridCode} (hc : Safe c) :
    ∀ᵐ F ∂fieldLaw x, ∀ u v : shellWindow,
      P02.internalDistance (P569.fieldMetric ξ D F.1) {z | z.1 ∈ (P1746.placed c shellWindow : Set ℂ)}
          ⟨P1746.chart c u, placed_sub hc (P1746.mem_placed.2 u.2)⟩ ⟨P1746.chart c v, placed_sub hc (P1746.mem_placed.2 v.2)⟩ =
        ENNReal.ofReal (S18.weight ξ.val (actualShell c).label) * S02.localMetric ξ D shellWindow (zoom c F).1 (u, v) := by
  refine of_prob hx fun _ => ?_
  have hL := P02.L2_10_of.2 ξ D hD
  have hO := placed_sub hc
  have hcov := P02.proposition_2_14 ξ D hD _ hL.1 shellWindow (P1746.placed c shellWindow) (P1746.chart c)
    (P1746.chart_onto c shellWindow) (fieldLaw x) _ (P02.locallyAC_restrict _ _ (fieldLaw_ac hx) hO)
  filter_upwards [hcov, hL.1.restriction (fieldLaw x) prototypeChart.1 (P1746.placed c shellWindow) hO _ (fieldLaw_ac hx)]
    with F h1 h2 u v
  have h3 := h1 u v
  rw [P02.confPullbackField_eq_chg, MoT.S03S2.chg_rest 2 (MoT.ConfOnto.conf (P1746.chart_onto c shellWindow)) hO] at h3
  refine (h2 ⟨P1746.chart c u, P1746.mem_placed.2 u.2⟩ ⟨P1746.chart c v, P1746.mem_placed.2 v.2⟩).trans ?_
  rw [zoom_field c (chart_into hc), hL.1.homogeneous, h3, ← mul_assoc, ← ENNReal.ofReal_mul (P1746.weight_pos _ _).le,
    P1746.weight_eq, ENNReal.ofReal_one, one_mul]

/-- The metric of the read field is a length metric. -/
theorem zoom_length (hD : ST2.IsCriticalDG ξ D) (hx : IsOrdinaryExtraction x) {c : S15.GridCode} (hc : Safe c)
    (h0 : (actualShell c).label = 0) :
    ∀ᵐ F ∂fieldLaw x, P02.IsLocalLengthMetric (S02.localMetric ξ D shellWindow (zoom c F).1) := by
  refine of_prob hx fun _ => ?_
  filter_upwards [(P02.L2_10_of.2 ξ D hD).1.local_length (fieldLaw x) shellWindow _
    (P46.locallyAC_chg_into _ (chart_into hc) _ (fieldLaw_ac hx))] with F h
  have e : ∀ f : Fld shellWindow, shift f (((0:ℤ):ℝ) * Real.log 2) = f := fun f => by
    apply DFunLike.ext
    intro φ
    simp [P02.shift_apply]
  rw [zoom_field c (chart_into hc), h0, e]
  exact h

/-! ### The prototype -/

def proto : S15.GridCode := (0, 1000, 0, 0)

theorem proto_shell : (actualShell proto).center = 10 ∧ (actualShell proto).radius = 1 ∧ (actualShell proto).label = 0 := by
  refine ⟨?_, ?_, rfl⟩ <;> norm_num [actualShell, S15.gridShell, shellGeometry, proto]

theorem proto_zoom (F : FieldPair) : zoom proto F = S15.zoomPair shellWindow 10 1 0 F.1 F.2 := by
  unfold zoom
  rw [proto_shell.1, proto_shell.2.1, proto_shell.2.2]
  simp

theorem proto_safe : Safe proto := by
  unfold Safe
  rw [proto_shell.1, proto_shell.2.1]
  refine ⟨isCompact_closedBall _ _, ?_, ?_⟩ <;> rw [Metric.mem_closedBall, dist_eq_norm] <;> norm_num [shellGeometry]

/-! ### The moduli -/

def ring : Set shellWindow := Subtype.val ⁻¹' zone

theorem ring_compact : IsCompact ring := by
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 ?_
  · rw [Subtype.range_coe]
    exact fun w hw => mem_window.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
  · refine (isCompact_closedBall (0:ℂ) 3).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => ?_
    rw [mem_closedBall_zero_iff]; exact hw.2

def bar (n : ℕ) : ℝ≥0 := ⟨rad n, (rad_pos n).le⟩

theorem bar_pos (n : ℕ) : 0 < bar n := rad_pos n

/-- The test at the scale n. -/
def good (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (n k : ℕ) : Set (S15.LocalPair shellWindow) :=
  {P | S02.localMetric ξ D shellWindow P.1 ∈ tested ring (rad n) (bar n) k}

theorem good_measurable (hD : ST2.IsCriticalDG ξ D) (n k : ℕ) : MeasurableSet (good ξ D n k) :=
  (((P02.L2_10_of.2 ξ D hD).1.measurable shellWindow).comp measurable_fst) (measurable_tested _ _ _ _)

theorem step_anti (e : ℝ≥0) {m n : ℕ} (h : m ≤ n) : step e n ≤ step e m := by
  unfold step
  gcongr

/-- The tests give the moduli in the shell. -/
theorem fits_of {c : S15.GridCode} (hc : Safe c) {d : P02.Distance Chart} (hd : P02.IsLocalLengthMetric d)
    {m : P02.Distance shellWindow} {w : ℝ} (hw : 0 < w)
    (hr : ∀ u v : shellWindow, P02.internalDistance d {z | z.1 ∈ (P1746.placed c shellWindow : Set ℂ)}
        ⟨P1746.chart c u, placed_sub hc (P1746.mem_placed.2 u.2)⟩ ⟨P1746.chart c v, placed_sub hc (P1746.mem_placed.2 v.2)⟩ =
      ENNReal.ofReal w * m (u, v)) {k : ℕ → ℕ} (hk : ∀ n, m ∈ tested ring (rad n) (bar n) (k n)) :
    Fits (fun n => step (bar n) (k n)) (fun n => min (1 / ((k n : ℝ) + 1)) (rad n)) (actualShell c) w d := by
  have hR := P1450.radius_pos c
  intro n y hy z
  have hdist (a b : Chart) : dist a b = (actualShell c).radius * dist (coord (actualShell c) a) (coord (actualShell c) b) :=
    coord_dist hR a b
  have hin : ∀ q : Chart, dist (coord (actualShell c) y) (coord (actualShell c) q) ≤ rad n →
      coord (actualShell c) q ∈ (shellWindow : Set ℂ) := fun q hq => by
    have h1 := rad_le n
    rw [dist_eq_norm] at hq
    have h2 := norm_sub_norm_le (coord (actualShell c) y) (coord (actualShell c) q)
    have h3 := norm_sub_norm_le (coord (actualShell c) q) (coord (actualShell c) y)
    rw [norm_sub_rev] at h3
    exact mem_window.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hyw := hin y (by rw [dist_self]; exact (rad_pos n).le)
  have hread : ∀ (q : Chart) (hq : coord (actualShell c) q ∈ (shellWindow : Set ℂ)),
      P02.internalDistance d {z | z.1 ∈ (P1746.placed c shellWindow : Set ℂ)} y q =
        ENNReal.ofReal w * m (⟨_, hyw⟩, ⟨_, hq⟩) := fun q hq => by
    rw [← hr]
    congr 1
    · exact Subtype.ext (P1746.chart_back c y.1).symm
    · exact Subtype.ext (P1746.chart_back c q.1).symm
  have h := hk n
  simp only [tested, mem_iUnion, Finset.mem_range] at h
  obtain ⟨j, hj, h1, h2⟩ := h
  have low : ∀ q : Chart, rad n ≤ dist (coord (actualShell c) y) (coord (actualShell c) q) →
      ENNReal.ofReal w * step (bar n) j ≤ d (y, q) := fun q hq => by
    refine P1746.crossing d hd.length {z | z.1 ∈ (P1746.placed c shellWindow : Set ℂ)}
      (s := (actualShell c).radius * rad n) (by have := rad_pos n; positivity) ?_ ?_ ?_
    · intro q hq
      change dist q y ≤ _ at hq
      rw [dist_comm, hdist] at hq
      exact hin q (le_of_mul_le_mul_left hq hR)
    · intro q hq
      change dist q y = _ at hq
      rw [dist_comm, hdist] at hq
      have hq := mul_left_cancel₀ hR.ne' hq
      rw [hread q (hin q hq.le)]
      gcongr
      exact h1 _ hy _ hq.ge
    · change _ ≤ dist q y
      rw [dist_comm, hdist]
      gcongr
  refine ⟨fun hz => le_trans ?_ (low z hz), fun hz => ?_⟩
  · rw [mul_comm, ENNReal.ofReal_mul hw.le, ENNReal.ofReal_coe_nnreal]
    gcongr
    exact step_anti _ (by omega)
  · have hzw := hin z (hz.trans (min_le_right _ _))
    have up : d (y, z) ≤ ENNReal.ofReal w * step (bar n) (j + 1) := by
      refine (P366.dist_le_internal d _ y z).trans ((hread z hzw).le.trans ?_)
      gcongr
      exact h2 _ hy _ (hz.trans (min_le_left _ _))
    have hw' : 0 < w.toNNReal := Real.toNNReal_pos.2 hw
    have hball : coord (actualShell c) ⁻¹' Metric.ball (coord (actualShell c) y) (rad n) =
        Metric.ball y ((actualShell c).radius * rad n) := by
      ext q
      rw [mem_preimage, Metric.mem_ball, Metric.mem_ball, hdist, mul_lt_mul_iff_right₀ hR]
    rw [hball, P521.internal_ball_eq hd (δ := w.toNNReal * step (bar n) j) ?_ ?_]
    · refine up.trans ?_
      rw [mul_comm (rad n), ENNReal.ofReal_mul hw.le]
      gcongr
      rw [show rad n = ((bar n : ℝ≥0) : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
      exact_mod_cast step_le' _ _
    · intro q hq
      by_contra hcon
      rw [not_lt, hdist, mul_le_mul_iff_right₀ hR] at hcon
      refine absurd hq (not_lt.2 ?_)
      push_cast
      exact low q hcon
    · refine up.trans_lt ?_
      rw [ENNReal.ofReal]
      exact_mod_cast mul_lt_mul_of_pos_left (step_lt (bar_pos n) j) hw'

/-- One event with moduli. -/
theorem Cutoffs_of (hD : ST2.IsCriticalDG ξ D) (hx : IsOrdinaryExtraction x) : Cutoffs x ξ D := by
  intro η hη
  have hfin : IsFiniteMeasure (fieldLaw x) := by
    rcases law_cases hx with h | h
    · rw [h]; infer_instance
    · infer_instance
  obtain ⟨ε, hε, hsum⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.ofReal_pos.2 hη).ne' ℕ
  have key : ∀ n, ∃ k, fieldLaw x (zoom proto ⁻¹' (good ξ D n k)ᶜ) < ε n := fun n => by
    have hlim := tendsto_measure_iInter_atTop (μ := fieldLaw x) (s := fun k => zoom proto ⁻¹' (good ξ D n k)ᶜ)
      (fun k => (P1450.zoom_measurable proto (good_measurable hD n k).compl).nullMeasurableSet)
      (fun k l hkl F hF h => hF (tested_mono _ _ _ hkl h)) ⟨0, measure_ne_top _ _⟩
    have h0 : fieldLaw x (⋂ k, zoom proto ⁻¹' (good ξ D n k)ᶜ) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [zoom_length hD hx proto_safe proto_shell.2.2] with F hF hn
      obtain ⟨k, hk⟩ := exists_tested hF ring_compact (rad_pos n) (bar_pos n)
      exact mem_iInter.1 hn k hk
    rw [h0] at hlim
    exact (hlim.eventually (gt_mem_nhds (by exact_mod_cast hε n))).exists
  choose k hk using key
  refine ⟨fun n => step (bar n) (k n), fun n => min (1 / ((k n : ℝ) + 1)) (rad n), ⋂ n, good ξ D n (k n),
    fun n => ⟨by exact_mod_cast step_pos (bar_pos n) _, lt_min (by positivity) (rad_pos n)⟩,
    .iInter fun n => good_measurable hD n _, ?_, fun c hc => ?_⟩
  · have e : {F : FieldPair | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ ⋂ n, good ξ D n (k n)} =
        ⋃ n, zoom proto ⁻¹' (good ξ D n (k n))ᶜ := by
      ext F
      simp only [← proto_zoom, mem_iInter, not_forall, mem_iUnion, mem_preimage, mem_compl_iff, mem_ofPred_eq]
    rw [e]
    exact (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun n => (hk n).le).trans hsum.le)
  · filter_upwards [length_ae hD hx, read_ae hD hx hc] with F h1 h2 hF
    exact fits_of hc h1 (P1746.weight_pos _ _) h2 fun n => mem_iInter.1 hF n

/-- **`P1877.Gap2`**, without hypotheses. -/
theorem Gap2_of : CriticalFK.P1877.Gap2 := fun _ _ hD _ _ _ x => Cutoffs_of hD x.property.1

end CriticalFK.P1952

#print axioms CriticalFK.P1952.Gap2_of

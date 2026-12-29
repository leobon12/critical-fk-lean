import CriticalFK.P1854Meas
import CriticalFK.P1723
import CriticalFK.P227Condition
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import MoT.S05M2

/-! P1945, part 3: **reading a chart.** The window which a chart shows (`region`) is a.e. measurable for every law of charts, and a continuous map of the closed
disk is a Borel function of its values on the dense sequence `P650.dpt` (`exists_back`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open P1854
open S11 (QuantumChart)

/-- The points of the plane which the chart shows. -/
def region (Q : QuantumChart) : Window := win {z | pt z ∈ Q.embed '' IGBlueprint.D}

theorem region_eq {Q : QuantumChart} {D : Window} (h : P223.Fits Q D) : region Q = D := by
  have e : {z | pt z ∈ Q.embed '' IGBlueprint.D} = points D := Set.ext fun z => h.mem_iff
  refine TopologicalSpace.Opens.ext ?_
  show interior {z | pt z ∈ Q.embed '' IGBlueprint.D} = points D
  rw [e]
  exact D.isOpen.interior_eq

def rad (k : ℕ) : ℝ := (k : ℝ) / (k + 1)

theorem disk_union (Q : QuantumChart) : Q.embed '' IGBlueprint.D = ⋃ k : ℕ, range fun v : S07.ClosedDisk => Q.embed (rad k • (v : ℂ)) := by
  ext p
  simp only [mem_image, mem_iUnion, mem_range]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have h1 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 h1)
    have hk0 : (0 : ℝ) < k + 1 := by positivity
    have hr : ‖u‖ ≤ rad (k+1) := by
      have h2 : rad (k+1) = 1 - 1 / ((k : ℝ) + 2) := by unfold rad; push_cast; field_simp; ring
      have h3 : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by gcongr; norm_num
      rw [h2]; linarith
    have hp : 0 < rad (k+1) := by unfold rad; positivity
    refine ⟨k+1, ⟨(rad (k+1))⁻¹ • u, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_le_iff₀ hp, mul_one]; exact hr
    · show Q.embed (rad (k+1) • ((rad (k+1))⁻¹ • u)) = _
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  · rintro ⟨k, v, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have h1 : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    have h0 : 0 ≤ rad k := by unfold rad; positivity
    have h2 : rad k < 1 := by unfold rad; rw [div_lt_one (by positivity)]; linarith
    refine mem_ball_zero_iff.2 ?_
    rw [norm_smul, Real.norm_of_nonneg h0]
    nlinarith [norm_nonneg (v : ℂ)]

instance : CompactSpace S07.ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)

theorem range_iff (Q : QuantumChart) (k : ℕ) (p : Sph) : p ∈ range (fun v : S07.ClosedDisk => Q.embed (rad k • (v : ℂ))) ↔
    ∀ U ∈ TopologicalSpace.countableBasis Sph, p ∈ U → ∃ i, Q.embed (rad k • (P650.dpt i : ℂ)) ∈ U := by
  have h0 : Continuous fun v : S07.ClosedDisk => rad k • (v : ℂ) := (continuous_const_smul (rad k)).comp continuous_subtype_val
  have hc : Continuous fun v : S07.ClosedDisk => Q.embed (rad k • (v : ℂ)) := (Q.chart.continuous.comp P227.continuous_closedRetraction).comp h0
  have h1 : IsClosed (range fun v : S07.ClosedDisk => Q.embed (rad k • (v : ℂ))) := (isCompact_range hc).isClosed
  have h2 : closure (range fun i => Q.embed (rad k • (P650.dpt i : ℂ))) = range fun v : S07.ClosedDisk => Q.embed (rad k • (v : ℂ)) := by
    refine Subset.antisymm (closure_minimal ?_ h1) ?_
    · rintro _ ⟨i, rfl⟩; exact ⟨P650.dpt i, rfl⟩
    · have := hc.range_subset_closure_image_dense P1723.dpt_dense
      rwa [← range_comp] at this
  rw [← h2, (TopologicalSpace.isBasis_countableBasis Sph).mem_closure_iff]
  refine forall₂_congr fun U _ => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨_, h, ⟨i, rfl⟩⟩; exact ⟨i, h⟩
  · rintro ⟨i, h⟩; exact ⟨_, h, ⟨i, rfl⟩⟩

theorem shows_measurable : MeasurableSet {p : QuantumChart × ℂ | pt p.2 ∈ p.1.embed '' IGBlueprint.D} := by
  have e : {p : QuantumChart × ℂ | pt p.2 ∈ p.1.embed '' IGBlueprint.D} = ⋃ k : ℕ, ⋂ U ∈ TopologicalSpace.countableBasis Sph,
      ({p | pt p.2 ∈ U}ᶜ ∪ ⋃ i, {p | p.1.embed (rad k • (P650.dpt i : ℂ)) ∈ U}) := by
    ext p
    rw [mem_ofPred_eq, disk_union, mem_iUnion, mem_iUnion]
    refine exists_congr fun k => (range_iff p.1 k _).trans ?_
    simp only [mem_iInter, mem_union, mem_compl_iff, mem_ofPred_eq, mem_iUnion, imp_iff_not_or]
  rw [e]
  refine .iUnion fun k => .biInter (TopologicalSpace.countable_countableBasis Sph) fun U hU => ?_
  have oU := TopologicalSpace.isOpen_of_mem_countableBasis hU
  refine .union (MeasurableSet.compl ?_) (.iUnion fun i => ?_)
  · exact (OnePoint.continuous_coe.measurable.comp measurable_snd) oU.measurableSet
  · exact (P227.measurable_chart_embed.comp (measurable_fst.prodMk measurable_const)) oU.measurableSet

/-- **The shown window is a random variable.** -/
theorem region_ae (μ : Measure QuantumChart) [SFinite μ] : AEMeasurable region μ := by
  have := P227.quantum_standard
  have := P223.window_standardBorel
  have key : ∀ (q : ℂ) (r : ℝ), NullMeasurableSet {Q : QuantumChart | Metric.closedBall q r ⊆ {z | pt z ∈ Q.embed '' IGBlueprint.D}} μ := fun q r => by
    have h1 : MeasurableSet {p : QuantumChart × ℂ | p.2 ∈ Metric.closedBall q r ∧ ¬pt p.2 ∈ p.1.embed '' IGBlueprint.D} :=
      (measurable_snd Metric.isClosed_closedBall.measurableSet).inter shows_measurable.compl
    have h2 := (InteractingSLE.nullMeasurableSet_setOf_exists h1 μ).compl
    refine h2.congr (ae_of_all _ fun Q => propext ?_)
    show (¬∃ z, z ∈ Metric.closedBall q r ∧ ¬_) ↔ _
    push Not; rfl
  have h : NullMeasurable region μ := by
    refine (MoT.S05M2.measurable_window_iff (Ω := NullMeasurableSpace QuantumChart μ) (U := region)).2 fun q r hr => ?_
    have e : {Q : QuantumChart | Metric.closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points (region Q)} =
        ⋃ s : ℚ, ⋃ _ : r < s, {Q | Metric.closedBall (MoT.S05M2.rpt q) (s : ℝ) ⊆ {z | pt z ∈ Q.embed '' IGBlueprint.D}} := by
      ext Q
      simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      constructor
      · intro hQ
        obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open (region Q).isOpen hQ
        have hr' : (0 : ℝ) < r := by exact_mod_cast hr
        rw [cthickening_closedBall hδ.le hr'.le] at h1
        obtain ⟨s, h2, h3⟩ := exists_rat_btwn (show (r : ℝ) < δ + r by linarith)
        exact ⟨s, by exact_mod_cast h2, (Metric.closedBall_subset_closedBall h3.le).trans (h1.trans interior_subset)⟩
      · rintro ⟨s, h2, h3⟩
        have h4 : (r : ℝ) < s := by exact_mod_cast h2
        exact (Metric.closedBall_subset_ball h4).trans (interior_maximal (Metric.ball_subset_closedBall.trans h3) Metric.isOpen_ball)
    show NullMeasurableSet {Q : QuantumChart | _} μ
    rw [e]
    exact .iUnion fun s => .iUnion fun _ => key _ _
  exact h.aemeasurable

/-! ### Maps -/

theorem side_standard : StandardBorelSpace SideMap := by
  have : PolishSpace SideMap := LQGMetric.polishSpace_continuousMap _ _
  infer_instance

/-- A map of the closed disk is a Borel function of its values on the dense sequence. -/
theorem exists_back : ∃ G : (ℕ → Sph) → SideMap, Measurable G ∧ ∀ f : SideMap, G (fun i => f (P650.dpt i)) = f := by
  have := side_standard
  have m : Measurable fun f : SideMap => fun i => f (P650.dpt i) := measurable_pi_iff.2 fun i => (ContinuousEvalConst.continuous_eval_const (P650.dpt i)).measurable
  have hi : Function.Injective fun f : SideMap => fun i => f (P650.dpt i) := fun f g h =>
    DFunLike.coe_injective (P1723.dpt_dense.equalizer f.continuous g.continuous h)
  obtain ⟨G, mG, hG⟩ := (m.measurableEmbedding hi).exists_measurable_extend measurable_id fun _ => ⟨ContinuousMap.const _ pole⟩
  exact ⟨G, mG, fun f => congrFun hG f⟩

def back : (ℕ → Sph) → SideMap := exists_back.choose
theorem back_meas : Measurable back := exists_back.choose_spec.1

/-- The map without its junk value. -/
theorem toMap_back {f : S07.ClosedDisk → Sph} (h : Continuous f) : toMap f = back fun i => f (P650.dpt i) := by
  have e : toMap f = ⟨f,h⟩ := dite_eq_left h
  rw [e]; exact (exists_back.choose_spec.2 ⟨f,h⟩).symm

end CriticalFK.P1945
#print axioms CriticalFK.P1945.region_ae
#print axioms CriticalFK.P1945.toMap_back

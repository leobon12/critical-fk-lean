import CriticalFK.P569Pointwise
import CriticalFK.P569Diagonal
import CriticalFK.P521Metric
import CriticalFK.P519Versions
import CriticalFK.I01DefsActualVisits

/-! P569: measurable events on which every small shell close to the compact set of the witness is tiny. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

def level (k : ℕ) : ℝ := 1 / ((k:ℝ) + 1)
theorem level_pos (k : ℕ) : 0 < level k := by unfold level; positivity
theorem level_lim : Tendsto level atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Room around the compact set of a witness. -/
structure Room (v : S18.Witness prototypeChart.1) (K₂ : Set prototypeChart.1) (δ₀ δ₁ : ℝ) : Prop where
  compact : IsCompact K₂
  pos₀ : 0 < δ₀
  pos₁ : 0 < δ₁
  sub : K₂ ⊆ v.U
  near : ∀ y ∈ v.K, ∀ z : ℂ, dist z y.1 ≤ δ₀ → ∃ h : z ∈ (prototypeChart.1 : Set ℂ), (⟨z, h⟩ : prototypeChart.1) ∈ K₂
  ball : ∀ a ∈ K₂, Metric.ball a δ₁ ⊆ v.U

theorem exists_room {v : S18.Witness prototypeChart.1} (hs : v.Safe) : ∃ K₂ δ₀ δ₁, Room v K₂ δ₀ δ₁ := by
  have : LocallyCompactSpace prototypeChart.1 := prototypeChart.1.isOpen.locallyCompactSpace
  obtain ⟨hU, -, -, -, hK, hKU, -⟩ := hs
  obtain ⟨K₂, hc, h1, h2⟩ := exists_compact_between hK hU hKU
  have hem : IsOpenEmbedding (Subtype.val : prototypeChart.1 → ℂ) := prototypeChart.1.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨δ₀, h0, h0'⟩ := (hK.image continuous_subtype_val).exists_cthickening_subset_open
    (hem.isOpenMap _ isOpen_interior) (image_mono h1)
  obtain ⟨δ₁, h3, h3'⟩ := hc.exists_thickening_subset_open hU h2
  refine ⟨K₂, δ₀, δ₁, hc, h0, h3, h2, fun y hy z hz => ?_, fun a ha z hz =>
    h3' (Metric.mem_thickening_iff.2 ⟨a, ha, hz⟩)⟩
  obtain ⟨w, hw, rfl⟩ := h0' (Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem _ hy) hz)
  exact ⟨w.2, interior_subset hw⟩

/-- Small distances are small, and nothing close in the metric is far in the plane. -/
def metricGood (K₂ : Set prototypeChart.1) (δ₁ θ ρ : ℝ) : Set (P02.Distance prototypeChart.1) :=
  {d | (∀ a ∈ K₂, ∀ b, dist a b ≤ 80 * ρ → d (a, b) ≤ ENNReal.ofReal θ) ∧
    ∀ a ∈ K₂, ∀ b, δ₁ ≤ dist a b → ENNReal.ofReal (2 * θ) ≤ d (a, b)}

theorem metricGood_closed (K₂ : Set prototypeChart.1) (δ₁ θ ρ : ℝ) : IsClosed (metricGood K₂ δ₁ θ ρ) := by
  have he (p : prototypeChart.1 × prototypeChart.1) : Continuous fun d : P02.Distance prototypeChart.1 => d p :=
    continuous_eval_const p
  simp only [metricGood, ofPred_and, ofPred_forall]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (he _) continuous_const
  · exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (he _)

theorem metricGood_eventually {d : P02.Distance prototypeChart.1} (hd : P02.IsLocalLengthMetric d)
    {K₂ : Set prototypeChart.1} (hK : IsCompact K₂) {δ₁ : ℝ} (hδ : 0 < δ₁) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop, d ∈ metricGood K₂ δ₁ (level k) (ρ n) := by
  obtain ⟨δ, hδ0, h1⟩ := P521.uniform_topology hd hK hδ
  have h2 : Tendsto (fun k => 2 * level k) atTop (𝓝 0) := by simpa using level_lim.const_mul 2
  filter_upwards [h2.eventually (gt_mem_nhds (show (0:ℝ) < δ from hδ0))] with k hk
  obtain ⟨σ, hσ, h3⟩ := P521.uniform_small hd hK (δ := (level k).toNNReal) (Real.toNNReal_pos.2 (level_pos k))
  have h4 : Tendsto (fun n => 80 * ρ n) atTop (𝓝 0) := by simpa using hρ.const_mul 80
  filter_upwards [h4.eventually (gt_mem_nhds hσ)] with n hn
  refine ⟨fun a ha b hab => (h3 a ha b (hab.trans_lt hn)).le, fun a ha b hab => ?_⟩
  by_contra h5
  refine absurd (h1 a ha b ((not_le.1 h5).trans_le ?_)) (not_lt.2 hab)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hk.le

theorem metricGood_internal {d : P02.Distance prototypeChart.1} (hd : P02.IsLocalLengthMetric d)
    {v : S18.Witness prototypeChart.1} {K₂ : Set prototypeChart.1} {δ₀ δ₁ θ ρ : ℝ} (hR : Room v K₂ δ₀ δ₁) (hθ : 0 < θ)
    (h : d ∈ metricGood K₂ δ₁ θ ρ) {a b : prototypeChart.1} (ha : a ∈ K₂) (hab : dist a b ≤ 80 * ρ) :
    P02.internalDistance d v.U a b ≤ ENNReal.ofReal θ := by
  have h1 := h.1 a ha b hab
  have h2 : d (a, b) < ((2 * θ).toNNReal : ℝ≥0) := h1.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  refine (P02.internalDistance_anti _ (hR.ball a ha) _ _).trans ?_
  rw [P521.internal_ball_eq hd (δ := (2 * θ).toNNReal) (fun q hq => ?_) h2]
  · exact h1
  · by_contra h3
    exact absurd hq (not_lt.2 (h.2 a ha q (not_lt.1 h3)))

variable {Ω : Type} [MeasurableSpace Ω]

/-- The disks of small radius around the centers of the grid have small area. -/
def areaGood (x : OrdinaryData Ω) (K₂ : Set prototypeChart.1) (θ ρ : ℝ) : Set Ω :=
  {ω | ∀ c : S15.GridCode, (actualShell c).center ∈ Subtype.val '' K₂ → 0 < (actualShell c).radius →
    (actualShell c).radius ≤ ρ →
    areaOf (x.field ω) (Metric.closedBall (actualShell c).center (2 * (actualShell c).radius)) ≤ ENNReal.ofReal θ}

theorem areaGood_measurable {x : OrdinaryData Ω} (hf : Measurable x.field) (K₂ : Set prototypeChart.1) (θ ρ : ℝ) :
    MeasurableSet (areaGood x K₂ θ ρ) := by
  have hm : Measurable fun ω => areaOf (x.field ω) :=
    (P53.measurable_criticalChaos _).comp ((Lib.N2_3R.measurable_restrictField le_top).comp hf)
  simp only [areaGood, ofPred_forall]
  exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ =>
      measurableSet_le ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp hm) measurable_const

theorem areaGood_eventually {x : OrdinaryData Ω} {ω : Ω} (h : AreaRead (x.field ω) (x.height ω))
    {K₂ : Set prototypeChart.1} (hK : IsCompact K₂) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) (k : ℕ) :
    ∀ᶠ n in atTop, ω ∈ areaGood x K₂ (level k) (ρ n) := by
  have : IsFiniteMeasure (areaOf (x.field ω)) := ⟨by rw [h.mass]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨σ, hσ, h1⟩ := small_balls h.no_atoms (hK.image continuous_subtype_val) (ENNReal.ofReal_pos.2 (level_pos k))
  have h4 : Tendsto (fun n => 2 * ρ n) atTop (𝓝 0) := by simpa using hρ.const_mul 2
  filter_upwards [h4.eventually (gt_mem_nhds hσ)] with n hn c hc _ hr
  exact (measure_mono (Metric.closedBall_subset_closedBall (by linarith))).trans (h1 _ hc)

/-- A minimizing path whose middle half visits the hole of a small shell makes the shell tiny. -/
theorem tiny_of {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {v : S18.Witness prototypeChart.1} (hs : v.Safe)
    {K₂ : Set prototypeChart.1} {δ₀ δ₁ θ ρ : ℝ} (hR : Room v K₂ δ₀ δ₁) (hθ : 0 < θ) (hθA : θ < v.A / 4)
    (hρ : 41 * ρ ≤ δ₀) {ω : Ω} (hd : P02.IsLocalLengthMetric (x.metric ξ D ω))
    (h1 : x.metric ξ D ω ∈ metricGood K₂ δ₁ θ ρ) (h2 : ω ∈ areaGood x K₂ θ ρ) {c : S15.GridCode}
    (hr : 0 < (actualShell c).radius) (hrρ : (actualShell c).radius ≤ ρ) {L : ℝ} {γ : C(ℝ, prototypeChart.1)}
    (hγ : S18.ArcGeodesic (x.metric ξ D ω) v.W v.p₀ v.p₁ L γ) (hγK : range γ ⊆ v.K) (hL : v.A ≤ L) {t : ℝ}
    (ht : t ∈ Icc (L / 4) (3 * L / 4)) (hhole : (γ t).1 ∈ S15.shellHole shellGeometry (actualShell c)) :
    Tiny x ξ D v θ (actualShell c) ω ∧ (actualShell c).center ∈ Subtype.val '' K₂ := by
  set s := actualShell c
  have hA : 0 < v.A := hs.2.2.2.2.2.2.2.2.2.1
  have hy : dist (γ t).1 s.center ≤ s.radius := by
    have h3 : dist (γ t).1 s.center < ((shellGeometry.inner - shellGeometry.clearance : ℝ)) * s.radius := hhole
    refine h3.le.trans ?_
    have : (shellGeometry.inner - shellGeometry.clearance : ℝ) ≤ 1 := by norm_num [shellGeometry]
    nlinarith
  have near {z : ℂ} (hz : dist z s.center ≤ 40 * s.radius) :
      ∃ h : z ∈ (prototypeChart.1 : Set ℂ), (⟨z, h⟩ : prototypeChart.1) ∈ K₂ := by
    refine hR.near _ (hγK (mem_range_self t)) z ?_
    linarith [dist_triangle_right z (γ t).1 s.center]
  have hsmall (a b : prototypeChart.1) (ha : dist a.1 s.center ≤ 40 * s.radius) (hb : dist b.1 s.center ≤ 40 * s.radius) :
      P02.internalDistance (x.metric ξ D ω) v.U a b ≤ ENNReal.ofReal θ := by
    refine metricGood_internal hd hR hθ h1 (near ha).2 ?_
    change dist a.1 b.1 ≤ _
    linarith [dist_triangle_right a.1 b.1 s.center]
  have hW (a b : prototypeChart.1) (ha : dist a.1 s.center ≤ 40 * s.radius) (hb : dist b.1 s.center ≤ 40 * s.radius) :
      P02.internalDistance (x.metric ξ D ω) v.W a b ≤ ENNReal.ofReal θ :=
    (P02.internalDistance_anti _ (subset_closure.trans hs.2.2.2.1) _ _).trans (hsmall a b ha hb)
  have hy' : dist (γ t).1 s.center ≤ 40 * s.radius := by linarith
  obtain ⟨g0, g1, g2, -, -, -, g3, -⟩ := hγ
  have htL : t ∈ Icc 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcc : dist s.center s.center ≤ 40 * s.radius := by rw [dist_self]; positivity
  refine ⟨⟨hr, fun z hz => hR.sub (near hz).2, ?_, ?_, hsmall, h2 c ⟨_, (near hcc).2, rfl⟩ hr hrρ⟩, _, (near hcc).2, rfl⟩
  · by_contra h5
    have h6 := hW v.p₀ (γ t) (not_lt.1 h5) hy'
    rw [← g1, g3 0 ⟨le_rfl, g0⟩ t htL, ENNReal.ofReal_le_ofReal_iff hθ.le, zero_sub, abs_neg, abs_of_nonneg htL.1] at h6
    linarith [ht.1]
  · by_contra h5
    have h6 := hW (γ t) v.p₁ hy' (not_lt.1 h5)
    rw [← g2, g3 t htL L ⟨g0, le_rfl⟩, ENNReal.ofReal_le_ofReal_iff hθ.le, abs_sub_comm, abs_of_nonneg (by linarith [htL.2])] at h6
    linarith [ht.2]

#print axioms tiny_of
#print axioms metricGood_eventually
end CriticalFK.P569

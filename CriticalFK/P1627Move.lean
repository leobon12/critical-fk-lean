import CriticalFK.P1627Null
import InteractingSLE.GFF.Markov

/-! P1627: one point of the critical area of a zero boundary field in a small disk B may be replaced by a Lebesgue point,
as far as null sets of (field off B, point) are concerned. Markov property for B and `disk_volume`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1627
open S01 MoT.S03S2

/-- The points of B which are bad for the field k. -/
def cut {V : Window} (E : Set (Fld V × ℂ)) (B : Set ℂ) (k : Fld V) : Set ℂ := {x | (k,x) ∈ E} ∩ B

theorem cut_meas {V : Window} {E : Set (Fld V × ℂ)} (hE : MeasurableSet E) {B : Set ℂ} (hB : MeasurableSet B) :
    MeasurableSet {p : Fld V × ℂ | p.2 ∈ cut E B p.1} := hE.inter (measurable_snd hB)

theorem chaos_add {U : Window} {h : Fld U} (hg : GoodChaos U (criticalChaos h))
    (ha : ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) h) {u : ℂ → ℝ} (hu : ContinuousOn u (points U))
    {N : Set ℂ} (hN : N ⊆ points U) (hNm : MeasurableSet N) :
    criticalChaos (h + regular U u) N = 0 ↔ criticalChaos h N = 0 := by
  have hs := P47.sequenceLimit_add (P53.criticalChaos_limit_of_good hg) ha hu
  rw [P47.criticalChaos_eq hs]
  have hm : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (2 * u z))) ((criticalChaos h).restrict N) :=
    ((((continuousOn_const.mul hu).rexp).mono hN).aemeasurable hNm).ennreal_ofReal
  rw [withDensity_apply _ hNm, lintegral_eq_zero_iff' hm]
  constructor
  · intro h0
    have h1 : ∀ᵐ z ∂(criticalChaos h).restrict N, False := h0.mono fun z hz => by
      have := ENNReal.ofReal_pos.2 (Real.exp_pos (2 * u z))
      exact this.ne' hz
    have h2 : (criticalChaos h).restrict N = 0 := by simpa using ae_iff.1 h1
    exact Measure.restrict_eq_zero.1 h2
  · intro h0
    rw [Measure.restrict_eq_zero.2 h0]
    exact ae_zero (α := ℂ) ▸ Filter.eventually_bot

/-- **Replacing one area point in a disk.** -/
theorem disk_move {r : ℝ} (hr : 0 < r) {x₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : Metric.ball x₀ δ ⊆ Metric.ball (0 : ℂ) r)
    {V : Window} (hV : V ≤ diskWindow 0 r) (hd : Disjoint (V : Set ℂ) (Metric.closedBall x₀ δ))
    {E : Set (Fld V × ℂ)} (hE : MeasurableSet E) :
    (∀ᵐ h ∂diskLaw 0 r, criticalChaos h (cut E (Metric.ball x₀ δ) (restrictField V h)) = 0) ↔
      ∀ᵐ h ∂diskLaw 0 r, volume (cut E (Metric.ball x₀ δ) (restrictField V h)) = 0 := by
  let D := diskWindow 0 r
  let B := diskWindow x₀ δ
  have hBD : B ≤ D := hB
  have hP : IsProbabilityMeasure (diskLaw 0 r) := P52.disk_probability 0 hr
  have hAC := P52.disk_localAC 0 hr
  have hz : LQGMetric.IsZeroBoundaryGFF D id (diskLaw 0 r) := Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero (P53.disk_greenian 0 hr).2
  obtain ⟨G, hGm, hG⟩ := InteractingSLE.GFF.exists_markovMap hBD (P53.disk_greenian 0 hr).2
  have H := hG hz
  let K : Fld D → Fld D := fun h => h - G h
  have hK : Measurable K := LQGMetric.measurable_distOn_iff.2 fun φ =>
    (LQGMetric.measurable_distOn_apply φ).sub ((LQGMetric.measurable_distOn_apply φ).comp hGm)
  let ζ : Fld D → Fld B := fun h => restrictField B (G h)
  have hζ : Measurable ζ := (Lib.N2_3R.measurable_restrictField hBD).comp hGm
  have mV : Measurable (restrictField (U := D) V) := Lib.N2_3R.measurable_restrictField hV
  have eB : ∀ h : Fld D, restrictField B h = InteractingSLE.GFF.restrictDist B h := fun h => Lib.N25_2.restrictField_eq hBD h
  have hζl : (diskLaw 0 r).map ζ = diskLaw x₀ δ := by
    refine Lib.N25_2.map_eq_gffLaw_zero (P53.disk_greenian x₀ hδ).2 ?_
    have := H.isZeroBoundaryGFF
    have e : ζ = fun h => InteractingSLE.GFF.restrictDist B (G (id h)) := funext fun h => eB _
    rw [e]; exact this
  -- off B the field is that of the outer part
  have hO : V ≤ InteractingSLE.GFF.outsideOpens B D := fun z hz => ⟨hV hz, fun hc => hd.le_bot
    ⟨hz, closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hc⟩⟩
  have hOD := InteractingSLE.GFF.outsideOpens_le B D
  have hout : ∀ᵐ h ∂diskLaw 0 r, restrictField V h = restrictField V (K h) := by
    filter_upwards [H.ae_restrictDist_outside_eq_zero] with h h0
    have h1 : restrictField V (G h) = 0 := by
      rw [← rest_rest hO hOD, Lib.N25_2.restrictField_eq hOD]
      change restrictField V (InteractingSLE.GFF.restrictDist _ (G (id h))) = 0
      rw [h0, Lib.N25_2.restrictField_eq hO]
      rfl
    have e : h = K h + G h := (sub_add_cancel h (G h)).symm
    conv_lhs => rw [e, rest_add hV, h1, add_zero]
  -- in B the areas have the same null sets
  have hin : ∀ᵐ h ∂diskLaw 0 r, ∀ N : Set ℂ, N ⊆ points B → MeasurableSet N →
      (criticalChaos h N = 0 ↔ criticalChaos (ζ h) N = 0) := by
    have hg := ae_of_ae_map (μ := diskLaw 0 r) hζ.aemeasurable (by
      rw [hζl]
      exact (l22 _ _ (P52.disk_probability x₀ hδ) (P52.disk_localAC x₀ hδ)).1.2.1)
    have ha := ae_of_ae_map (μ := diskLaw 0 r) (p := fun k : Fld B => ∀ n, MoT.Sk03.AreaGood (nearParameter (chaosSubsequence n)) k)
      hζ.aemeasurable (by
        rw [hζl]
        have := P52.disk_probability x₀ hδ
        exact ae_all_iff.2 fun n => P53.localAC_areaGood (P52.disk_localAC x₀ hδ) (P53.nearParameter_mem _))
    filter_upwards [((l22 _ _ hP hAC).2.1 B hBD).2, hg, ha, H.ae_harmonic] with h h1 h2 h3 h4 N hN hNm
    obtain ⟨g, hg, hgr⟩ := h4
    have hgc : ContinuousOn g (points B) := Lib.N25_2.continuousOn_of_harmonic hg
    have e1 : restrictField B (K h) = regular B g := by
      refine MoT.S03F2.eq_regular fun φ => ?_
      rw [eB]; exact hgr φ
    have e : restrictField B h = ζ h + regular B g := by
      rw [← e1]
      change _ = restrictField B (G h) + _
      rw [← rest_add hBD]
      congr 1
      exact (add_sub_cancel (G h) h).symm
    have e2 : criticalChaos h N = criticalChaos (restrictField B h) N := by
      rw [h1, Measure.restrict_apply hNm, inter_eq_left.2 hN]
    rw [e2, e]
    exact chaos_add h2 h3 hgc hN hNm
  have mB : MeasurableSet (Metric.ball x₀ δ) := measurableSet_ball
  have mc : ∀ k : Fld V, MeasurableSet (cut E (Metric.ball x₀ δ) k) := fun k => measurable_prodMk_left (cut_meas hE mB)
  have hj : MeasurableSet {p : Fld D × Fld D | criticalChaos (restrictField B p.2) (cut E (Metric.ball x₀ δ) (restrictField V p.1)) = 0} := by
    have h1 : MeasurableSet {p : Fld V × Fld B | criticalChaos p.2 (cut E (Metric.ball x₀ δ) p.1) = 0} :=
      P52.measurableSet_null_sections (P52.criticalChaos_measurable l22 B) P52.criticalChaos_local (cut_meas hE mB)
    exact ((mV.comp measurable_fst).prodMk ((Lib.N2_3R.measurable_restrictField hBD).comp measurable_snd)) h1
  have hind : (diskLaw 0 r).map (fun h => (K h,G h)) = ((diskLaw 0 r).map K).prod ((diskLaw 0 r).map G) :=
    (indepFun_iff_map_prod_eq_prod_map_map hK.aemeasurable hGm.aemeasurable).1 H.indepFun.symm
  have pK : IsProbabilityMeasure ((diskLaw 0 r).map K) := (Measure.isProbabilityMeasure_map_iff hK.aemeasurable).2 hP
  have pG : IsProbabilityMeasure ((diskLaw 0 r).map G) := (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 hP
  have s1 : (∀ᵐ h ∂diskLaw 0 r, criticalChaos h (cut E (Metric.ball x₀ δ) (restrictField V h)) = 0) ↔
      ∀ᵐ h ∂diskLaw 0 r, criticalChaos (ζ h) (cut E (Metric.ball x₀ δ) (restrictField V (K h))) = 0 := by
    refine eventually_congr ?_
    filter_upwards [hout, hin] with h h1 h2
    rw [h1]
    exact h2 _ inter_subset_right (mc _)
  have s2 : (∀ᵐ h ∂diskLaw 0 r, criticalChaos (ζ h) (cut E (Metric.ball x₀ δ) (restrictField V (K h))) = 0) ↔
      ∀ᵐ k ∂(diskLaw 0 r).map K, ∀ᵐ g ∂(diskLaw 0 r).map G,
        criticalChaos (restrictField B g) (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0 := by
    have := Measure.ae_prod_iff_ae_ae hj (μ := (diskLaw 0 r).map K) (ν := (diskLaw 0 r).map G)
    rw [← this, ← hind]
    exact (ae_map_iff (hK.prodMk hGm).aemeasurable hj).symm
  have s3 : ∀ k : Fld D, (∀ᵐ g ∂(diskLaw 0 r).map G, criticalChaos (restrictField B g) (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0) ↔
      volume (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0 := by
    intro k
    have h1 := disk_volume x₀ hδ (mc (restrictField V k))
    rw [show cut E (Metric.ball x₀ δ) (restrictField V k) ∩ Metric.ball x₀ δ = cut E (Metric.ball x₀ δ) (restrictField V k) from
      inter_eq_left.2 inter_subset_right] at h1
    rw [← h1, ← hζl, ae_map_iff hζ.aemeasurable (meas_null B (mc _))]
    exact ae_map_iff (p := fun g : Fld D => criticalChaos (restrictField B g) (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0)
      hGm.aemeasurable ((Lib.N2_3R.measurable_restrictField hBD) (meas_null B (mc _)))
  have m4 : MeasurableSet {k : Fld D | volume (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0} :=
    (measurable_measure_prodMk_left ((mV.prodMap measurable_id) (cut_meas hE mB))) (measurableSet_singleton 0)
  rw [s1, s2, eventually_congr (ae_of_all _ s3), ae_map_iff hK.aemeasurable m4]
  refine eventually_congr ?_
  filter_upwards [hout] with h h1
  rw [h1]

end CriticalFK.P1627
#print axioms CriticalFK.P1627.disk_move

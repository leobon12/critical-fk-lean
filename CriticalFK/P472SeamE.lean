import CriticalFK.P472SeamM

/-! P472, part 25: the equality of the two lengths of a loop, for one good sample; almost every sample is good. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 S07 S04
open P114 (Same kf stq pp arc tgt tch Aff)
open P112 (Marks)
open P106 (Gen)

variable {h : HField} {d : MarkedD} {g : Geometry}

/-! ### The family -/

theorem exists_fam : ∃ F G : ℚ × ℚ × ℚ × ℚ → ℕ → HTest, (∀ c n, Flat (F c n) ∧ Flat (G c n)) ∧
    ∀ c : ℚ × ℚ × ℚ × ℚ, (0 : ℝ) < c.1 → (c.2.2.1 : ℝ) < c.2.2.2 →
      (∀ n (z : ℂ), 0 ≤ (Real.exp (F c n z) - 1) * (Real.exp (G c n z) - 1) ∧ (Real.exp (F c n z) - 1) * (Real.exp (G c n z) - 1) ≤ 1) ∧
      (∀ n (z : ℂ), z ∉ box c.1 c.2.1 c.2.2.1 c.2.2.2 → (Real.exp (F c n z) - 1) * (Real.exp (G c n z) - 1) = 0) ∧
      ∀ z ∈ box c.1 c.2.1 c.2.2.1 c.2.2.2, Tendsto (fun n => (Real.exp (F c n z) - 1) * (Real.exp (G c n z) - 1)) atTop (𝓝 1) := by
  have key : ∀ c : ℚ × ℚ × ℚ × ℚ, ∃ F G : ℕ → HTest, (∀ n, Flat (F n) ∧ Flat (G n)) ∧ ((0 : ℝ) < c.1 → (c.2.2.1 : ℝ) < c.2.2.2 →
      (∀ n (z : ℂ), 0 ≤ (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1) ∧ (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1) ≤ 1) ∧
      (∀ n (z : ℂ), z ∉ box c.1 c.2.1 c.2.2.1 c.2.2.2 → (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1) = 0) ∧
      ∀ z ∈ box c.1 c.2.1 c.2.2.1 c.2.2.2, Tendsto (fun n => (Real.exp (F n z) - 1) * (Real.exp (G n z) - 1)) atTop (𝓝 1)) := fun c => by
    by_cases hc : (0 : ℝ) < c.1 ∧ (c.2.2.1 : ℝ) < c.2.2.2
    · obtain ⟨F, G, h1, h2⟩ := exists_pair (p := c.1) (q := c.2.1) (u := c.2.2.1) (v := c.2.2.2) hc.1 hc.2
      exact ⟨F, G, h1, fun _ _ => h2⟩
    · have h0 : Flat 0 := fun r _ => by
        have : ∀ z : ℂ, (0 : HTest) z = 0 := fun z => rfl
        simp [this]
      exact ⟨fun _ => 0, fun _ => 0, fun _ => ⟨h0, h0⟩, fun a b => absurd ⟨a, b⟩ hc⟩
  choose F G h1 h2 using key
  exact ⟨F, G, h1, h2⟩

def FF : ℚ × ℚ × ℚ × ℚ → ℕ → HTest := exists_fam.choose
def GG : ℚ × ℚ × ℚ × ℚ → ℕ → HTest := exists_fam.choose_spec.choose

theorem fam_flat (c : ℚ × ℚ × ℚ × ℚ) (n : ℕ) : Flat (FF c n) ∧ Flat (GG c n) := exists_fam.choose_spec.choose_spec.1 c n

/-- **A sample which is good for all shifts of the family.** -/
structure Full4 (h : HField) (d : MarkedD) (g : Geometry) : Prop where
  env : Env h d g
  disk : DFull d.1.1
  shift : ∀ c n, Env h (Tj (FF c n) d) g ∧ Env h (Tj (GG c n) d) g ∧ Env h (Tj (FF c n + GG c n) d) g

theorem ae_full4 (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) (h6 : Q17_clock)
    (h7 : S44.CriticalReadout_measurable) (h8 : Q17_law) {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    ∀ᵐ p ∂cutMix ρ, ∃ h g₀, Same p.2 g₀ ∧ Full4 h p.1 g₀ := by
  let Φ : (ℚ × ℚ × ℚ × ℚ) × ℕ × Fin 3 → HTest := fun i =>
    if i.2.2 = 0 then FF i.1 i.2.1 else if i.2.2 = 1 then GG i.1 i.2.1 else FF i.1 i.2.1 + GG i.1 i.2.1
  have hΦ : ∀ i, Flat (Φ i) := fun i => by
    show Flat (if _ then _ else if _ then _ else _)
    have h := fam_flat i.1 i.2.1
    split_ifs
    exacts [h.1, h.2, h.1.add h.2]
  filter_upwards [ae_family h1 h2 h3 h4 h5 h6 h7 h8 hρ hΦ] with p ⟨h, g₀, e, E, hD, b⟩
  exact ⟨h, g₀, e, E, hD, fun c n => ⟨b (c, n, 0), b (c, n, 1), b (c, n, 2)⟩⟩

/-! ### The limit -/

theorem box_lim {μ : Measure ℂ} [IsFiniteMeasure μ] (hμ : ∀ᵐ w ∂μ, ‖w‖ ≤ 1) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (Metric.closedBall 0 1))
    (hm : MapsTo φ (Metric.closedBall 0 1) (Metric.closedBall 0 1)) {c : ℚ × ℚ × ℚ × ℚ} (h0 : (0 : ℝ) < c.1) (h1 : (c.2.2.1 : ℝ) < c.2.2.2) :
    Tendsto (fun n => ∫ w, two (FF c n) (GG c n) (φ w) ∂μ) atTop (𝓝 ((μ.map φ) (dbox c.1 c.2.1 c.2.2.1 c.2.2.2)).toReal) := by
  obtain ⟨b1, b2, b3⟩ := exists_fam.choose_spec.choose_spec.2 c h0 h1
  have hr : μ.restrict (Metric.closedBall 0 1) = μ := Measure.restrict_eq_self_of_ae_mem (hμ.mono fun w hw => mem_closedBall_zero_iff.2 hw)
  have ha : AEMeasurable φ μ := by rw [← hr]; exact hφ.aemeasurable Metric.isClosed_closedBall.measurableSet
  have mb := (dbox_open c.1 c.2.1 c.2.2.1 c.2.2.2).measurableSet
  have e : ((μ.map φ) (dbox c.1 c.2.1 c.2.2.1 c.2.2.2)).toReal = ∫ w, (dbox c.1 c.2.1 c.2.2.1 c.2.2.2).indicator (fun _ => (1 : ℝ)) (φ w) ∂μ := by
    rw [← integral_map ha (f := (dbox (c.1 : ℝ) c.2.1 c.2.2.1 c.2.2.2).indicator fun _ => (1 : ℝ))
      ((measurable_const.indicator mb).aestronglyMeasurable), integral_indicator mb]
    simp [Measure.real]
  rw [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun n => ?_) (integrable_const _) (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun w => ?_)
  · have hc : ContinuousOn (fun w => two (FF c n) (GG c n) (φ w)) (Metric.closedBall 0 1) :=
      ((Real.continuous_exp.comp_continuousOn ((fh_cont _).comp hφ hm)).sub continuousOn_const).mul
        ((Real.continuous_exp.comp_continuousOn ((fh_cont _).comp hφ hm)).sub continuousOn_const)
    exact (int_on hμ hc).aestronglyMeasurable
  · have h3 : 0 ≤ two (FF c n) (GG c n) (φ w) ∧ two (FF c n) (GG c n) (φ w) ≤ 1 := b1 n (uncayley (φ w))
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [h3.1], h3.2⟩
  · by_cases hw : uncayley (φ w) ∈ box c.1 c.2.1 c.2.2.1 c.2.2.2
    · have h2 : φ w ∈ dbox c.1 c.2.1 c.2.2.1 c.2.2.2 := ⟨fun k => by
        rw [k] at hw
        have h3 := hw.1
        simp [uncayley] at h3, hw⟩
      rw [indicator_of_mem h2]; exact b3 _ hw
    · rw [indicator_of_notMem fun k => hw k.2]
      exact tendsto_const_nhds.congr fun n => (b2 n _ hw).symm

/-- **The two lengths of a loop agree off the earlier curve.** -/
theorem Full4.seam (E : Full4 h d g) {n : ℕ} {x : PinchDisk S05.D} {a₀ : ℝ≥0} (hx : rawCut 2 d g n = some x) (hp : x.positive = true)
    (ha : ∀ r : ℝ≥0, g.clock r < g.clock x.time → r ≤ a₀) {a b : ℝ} (hA : Aff d g x.time a b) {Y : Set ℂ} (hY : MeasurableSet Y)
    (hYK : Y ⊆ Metric.ball 0 1 \ parentTrace d g '' Icc 0 a₀) :
    (stateAt 2 d g x.time).boundary (tch d g x.time ⁻¹' Y ∩ sarc (tgt d g x.time) b x.side) = (x.disk.1.2.2 : Measure ℂ) (x.chart ⁻¹' Y) := by
  have hd := E.env.smp.marks
  have hg := E.env.smp.crit.gen
  have hf := E.env.smp.crit.fair
  have hcut := (P100.raw_iff.1 hx).1
  have H := E.env.good_cut hx
  have C := E.env.child n x hx
  have ms := sarc_meas (P114.tgt_spec hd hg.tame hg.full0 x.time).1 b x.side
  have hs := P114.tch_cht hd hg.tame hg.full0 x.time
  have hch : P112.Cht (bornRegion d g (rationalPoint n)) x.chart := by
    rw [(P100.raw_iff.1 hx).2.2]; exact hcut.chart hd hf
  have maps : ∀ {U : Set ℂ} {F : ℂ → ℂ}, P112.Cht U F → U ⊆ Metric.ball 0 1 → MapsTo F (Metric.closedBall 0 1) (Metric.closedBall 0 1) :=
    fun hF hU w hw => closure_minimal (hU.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall (by rw [← hF.img]; exact mem_image_of_mem _ hw)
  set μ₁ := (stateAt 2 d g x.time).boundary.restrict (sarc (tgt d g x.time) b x.side) with hμ₁
  set μ₂ := (x.disk.1.2.2 : Measure ℂ) with hμ₂
  have c1 : ∀ᵐ w ∂μ₁, ‖w‖ ≤ 1 := by
    have : ∀ᵐ w ∂(stateAt 2 d g x.time).boundary, ‖w‖ = 1 := by rw [(fine_boundary4 H).1, ae_iff]; exact LM_circle _
    exact ae_restrict_of_ae (this.mono fun w hw => hw.le)
  have c2 : ∀ᵐ w ∂μ₂, ‖w‖ ≤ 1 := by
    have : ∀ᵐ w ∂μ₂, ‖w‖ = 1 := by rw [ae_iff]; exact C.circle.1
    exact this.mono fun w hw => hw.le
  have am : ∀ {μ : Measure ℂ} {φ : ℂ → ℂ}, (∀ᵐ w ∂μ, ‖w‖ ≤ 1) → ContinuousOn φ (Metric.closedBall 0 1) → AEMeasurable φ μ := fun {μ φ} hμ hφ => by
    have hr : μ.restrict (Metric.closedBall 0 1) = μ := Measure.restrict_eq_self_of_ae_mem (hμ.mono fun w hw => mem_closedBall_zero_iff.2 hw)
    rw [← hr]; exact hφ.aemeasurable Metric.isClosed_closedBall.measurableSet
  have hK : IsClosed (parentTrace d g '' Icc 0 a₀) := (P114.trk hg.tame a₀).isClosed
  have key := box_ext (M₁ := μ₁.map (tch d g x.time)) (M₂ := μ₂.map x.chart) hK (fun p q u v h0 h1 hdis => by
    obtain ⟨e1, e2, e3⟩ := (forall_and.1 fun n => E.shift (p, q, u, v) n) |>.imp id forall_and.1
    have z0 : ∀ m, ∀ r ≤ a₀, two (FF (p, q, u, v) m) (GG (p, q, u, v) m) (parentTrace d g r) = 0 := fun m r hr => by
      by_cases hw : uncayley (parentTrace d g r) ∈ box p q u v
      · have h2 : parentTrace d g r ∈ dbox p q u v := ⟨fun k => by
          rw [k] at hw
          have h3 := hw.1
          simp [uncayley] at h3, hw⟩
        exact absurd ⟨r, ⟨zero_le, hr⟩, rfl⟩ (Set.disjoint_left.1 hdis h2)
      · exact (exists_fam.choose_spec.choose_spec.2 (p, q, u, v) h0 h1).2.1 m _ hw
    have l1 := box_lim (c := (p, q, u, v)) c1 hs.cont (maps hs (P114.comp_sub_ball hd hg.tame _)) h0 h1
    have l2 := box_lim (c := (p, q, u, v)) c2 hch.cont (maps hch hcut.sub) h0 h1
    have l3 := tendsto_nhds_unique l1 (l2.congr fun m => (box_int E.env hx hp ha (e1 m) (e2 m) (e3 m) (z0 m) hA).symm)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 l3) hY hYK
  rw [Measure.map_apply_of_aemeasurable (am c1 hs.cont) hY, Measure.map_apply_of_aemeasurable (am c2 hch.cont) hY, Measure.restrict_apply' ms] at key
  exact key

end CriticalFK.P472

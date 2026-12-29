import CriticalFK.P1064Plan
import CriticalFK.P1023Couplings
import CriticalFK.P1139Disk

/-! P1197: exhaustion at infinity for the sphere law (`P1064.Gap4`). An outer-measure bound for an
arbitrary property of the walls inside a ball passes from the disks to the sphere; no measurability of
the event "a wall surrounds the ball r" is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1197
open S10 P801 P203 P1085 P1064

/-- A bound for the outer measure of an arbitrary set passes to a limit in total variation. -/
theorem le_of_tv {X : Type} [MeasurableSpace X] (μ : ℕ → Measure X) (ν : Measure X)
    [∀ n, IsFiniteMeasure (μ n)] [IsFiniteMeasure ν]
    (hlim : Tendsto (fun n => tv (μ n) ν) atTop (𝓝 0)) {E : Set X} {ε : ℝ≥0∞}
    (h : ∀ᶠ n in atTop, μ n E ≤ ε) : ν E ≤ ε := by
  let B : Set X := ⋂ n, toMeasurable (μ n) E
  have hB : MeasurableSet B := MeasurableSet.iInter fun n => measurableSet_toMeasurable _ _
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_measure_real_of_tv μ ν hlim hB)
  simp only [Function.comp_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
  refine (measure_mono (subset_iInter fun n => subset_toMeasurable (μ n) E)).trans
    (le_of_tendsto h1 ?_)
  filter_upwards [h] with n hn
  calc μ n B ≤ μ n (toMeasurable (μ n) E) := measure_mono (iInter_subset _ n)
    _ = μ n E := measure_toMeasurable _
    _ ≤ ε := hn

/-- Quantitative form of `P1064.transfer` for properties of the walls. -/
theorem transfer_le (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q) (n : ℕ) {P : WallSystem → Prop}
    (hP : ∀ S T, ValidSystem p S → ValidSystem p T →
      (∀ W : S10.Wall, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) → (Occurs S W ↔ Occurs T W)) →
      P S → P T) {ε : ℝ≥0∞}
    (hd : ∀ᶠ R in atTop, mixedDiskSamples p R {x | ¬ P x.2} ≤ ε) :
    Q {x | ¬ P x.2} ≤ ε := by
  let := hg.probability
  let := P206.wall_standardBorel
  let C : LocalAuxiliaryField (fieldBall n) × Measure S10.Wall → WallCode := fun y => countCode y.2
  have hC : Measurable C := measurable_countCode.comp measurable_snd
  let E : Set WallCode := {y | ∃ S, ValidSystem p S ∧
    countCode (localWallCounting (S43.disk ((n : ℝ) + 1)) S) = y ∧ ¬ P S}
  have (R : ℕ) : IsFiniteMeasure (mixedDiskLocalLaw p R n) := mixedDiskLocalLaw_finite hF p R n
  have hlim := Lib.N25_2.tendsto_tv_map hC (hl n)
  have hD : ∀ᶠ R in atTop, (mixedDiskLocalLaw p R n).map C E ≤ ε := by
    filter_upwards [hd, eventually_ge_atTop n] with R hR hn
    let := mixedDiskSamples_probability hF p R
    let : StandardBorelSpace (Fld (fieldBall R)) := LQGMetric.standardBorelSpace_distOn _
    let : Nonempty (Fld (fieldBall R) × WallSystem) := ⟨(0, fun _ => none)⟩
    rw [mixedDiskLocalLaw, Measure.map_map hC (measurable_diskLocalReadout hn),
      P204.map_apply_of_standardBorel_source _ (hC.comp (measurable_diskLocalReadout hn))]
    refine (measure_mono_ae ?_).trans hR
    filter_upwards [mixedDiskSamples_valid hF p R] with x hv
    rintro ⟨S, hS, he, hn⟩ hx
    exact hn (hP x.2 S hv hS (fun W hW =>
      ⟨occurs_of_code hv hS he.symm W hW, occurs_of_code hS hv he W hW⟩) hx)
  have hQ := le_of_tv _ _ hlim hD
  rw [Measure.map_map hC (measurable_sphereLocalReadout n)] at hQ
  refine (measure_mono_ae ?_).trans ((Measure.le_map_apply
    (hC.comp (measurable_sphereLocalReadout n)).aemeasurable E).trans hQ)
  filter_upwards [hg.valid] with x hv hx
  exact ⟨x.2, hv, rfl, hx⟩

/-- A wall inside the ball `n + 1` whose side off infinity contains the closed ball `r`. -/
def Surrounds (n : ℕ) (r : ℝ) (S : WallSystem) : Prop :=
  ∃ W s, Occurs S W ∧ W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) ∧ pole ∉ W.side s ∧
    pt '' Metric.closedBall 0 r ⊆ W.side s

/-- A wall along the frontier of a bounded disk has that disk as one of its sides. -/
theorem exists_side {W : S10.Wall} {C : Window} (hW : W.Valid) (hC : S43.BoundedDisk C)
    (ht : W.loop.trace = frontier (onSphere C)) : ∃ s, W.side s = onSphere C := by
  obtain ⟨f, hf⟩ := hC.1
  have hc : IsConnected (points C) := P201.conn_of_unif hf
  have hO : IsOpen (onSphere C) := P202.isOpen_onSphere C
  obtain ⟨z, hz⟩ := hc.nonempty
  have hx : pt z ∈ onSphere C := mem_image_of_mem _ hz
  have h1 := P1139.comp_frontier hO
    (hc.isPreconnected.image _ OnePoint.continuous_coe.continuousOn) hx
  rw [← ht] at h1
  have hxt : pt z ∉ W.loop.trace := by
    rw [ht]
    exact fun h => (disjoint_frontier_iff_isOpen.2 hO).le_bot ⟨h, hx⟩
  have h2 := P209.sides hW .left
  have hxu : pt z ∈ W.side .left ∪ W.side Side.left.opp := by rw [h2.union]; exact hxt
  rcases hxu with h | h
  · exact ⟨_, by rw [← h2.compA h, h1]⟩
  · exact ⟨_, by rw [← h2.symm.compA h, h1]⟩

/-- One disk: a cell between the two balls gives a surrounding wall. -/
theorem disk_bound (hF : S43.U6_1a) (p : Bool) {r : ℝ} {n R : ℕ} {ε : ℝ≥0∞}
    (h : ∀ e : Bool, (gffLaw (fieldBall R) (fun _ => diskBoundary p e))
      {k | ¬ P38.AnnularCell (fieldBall R) (diskBoundary p e) k 0 r ((n : ℝ) + 1)} ≤ ε) :
    mixedDiskSamples p R {x | ¬ Surrounds (n + 1) r x.2} ≤ ε := by
  have he (e : Bool) : ((gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
      (signedDiskSample (fieldBall R) (diskBoundary p e))) {x | ¬ Surrounds (n + 1) r x.2} ≤ ε := by
    have hU := fieldBall_boundedDisk R
    rw [(signedDiskSample_embedding hF hU.2 _).map_apply]
    refine (measure_mono_ae ?_).trans (h e)
    filter_upwards [P38.s43_ae_node_jordanTrace hF hU (diskBoundary p e),
      P38.s43_ae_node_boundedDisk hF hU (diskBoundary p e)] with k hj hb
    rintro hx ⟨s, hs, ha, hi, ho⟩
    have hr := (hj ⟨s, hs, ha⟩).reader_spec
    have hv := nodeWall_valid hU.2 s hs ha hr.1 hr.2
    have ht : (nodeWall (fieldBall R) (diskBoundary p e) k s).loop.trace =
        frontier (onSphere (P38.nodeState (fieldBall R) (diskBoundary p e) k s).1) := by
      rw [nodeWall_loop _ _ k s hs]
      exact hr.2
    obtain ⟨t, hside⟩ := exists_side hv (hb s ha) ht
    refine hx ⟨nodeWall _ _ k s, t,
      (occurs_signedDiskSystem _ _ k _).2 ⟨s, hs, ha, rfl⟩, ?_, ?_, ?_⟩
    · rw [ht, P38.frontier_onSphere_of_bounded (hb s ha).2]
      refine image_mono fun z hz => ?_
      have h1 := closure_mono ho (frontier_subset_closure hz)
      have h2 := Metric.closure_ball_subset_closedBall h1
      rw [Metric.mem_closedBall] at h2
      rw [Metric.mem_ball]
      push_cast
      linarith
    · rw [hside]
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    · rw [hside]
      exact image_mono hi
  calc mixedDiskSamples p R {x | ¬ Surrounds (n + 1) r x.2}
      ≤ (1 / 2 : ℝ≥0∞) * ε + (1 / 2 : ℝ≥0∞) * ε := by
        rw [mixedDiskSamples, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
          smul_eq_mul, smul_eq_mul]
        exact add_le_add (mul_le_mul_right (he false) _) (mul_le_mul_right (he true) _)
    _ = ε := by rw [← add_mul, ENNReal.add_halves, one_mul]

/-- Every ball is surrounded, almost surely for the sphere law. -/
theorem ae_surrounded (hF : S43.U6_1a) (hs : StableDiskCouplings) {p : Bool}
    {Q : Measure WallSample} (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    {r : ℝ} (hr : 0 < r) : ∀ᵐ x ∂Q, ∃ n, Surrounds n r x.2 := by
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
  obtain ⟨n, N, -, -, h⟩ := P1023.integer_annular_bound hF hs p r ε hr hε
  rw [ENNReal.ofReal_coe_nnreal] at h
  rw [zero_add]
  have hsub : {x : WallSample | ¬ ∃ n, Surrounds n r x.2} ⊆ {x | ¬ Surrounds (n + 1) r x.2} :=
    fun x hx hn => hx ⟨n + 1, hn⟩
  refine (measure_mono hsub).trans (transfer_le hF hg hl (n + 1) (P := Surrounds (n + 1) r) ?_
      ((eventually_ge_atTop N).mono fun R hR => disk_bound hF p (h R hR)))
  rintro S T - - he ⟨W, s, hW, ht, hp, hb⟩
  exact ⟨W, s, (he W ht).1 hW, ht, hp, hb⟩

theorem Gap4_of : P1064.Gap4 := by
  intro hF hd p Q hg hl
  filter_upwards [ae_all_iff.2 fun m : ℕ =>
    ae_surrounded hF hd.1 hg hl (r := (m : ℝ) + 1) (by positivity)] with x hx K hK hp
  obtain ⟨R, hR⟩ := ((OnePoint.isClosed_iff_of_notMem hp).1 hK.isClosed).2.isBounded.subset_ball 0
  obtain ⟨m, hm⟩ := exists_nat_ge R
  obtain ⟨n, W, s, hW, -, hps, hb⟩ := hx m
  refine ⟨W, s, hW, hps, fun y hy => hb ?_⟩
  induction y using OnePoint.rec with
  | infty => exact (hp hy).elim
  | coe z =>
    exact ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hR hy)), rfl⟩

#print axioms Gap4_of
end CriticalFK.P1197

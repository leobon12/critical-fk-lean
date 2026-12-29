import CriticalFK.P104Law
import CriticalFK.P104Conv
import CriticalFK.P189Borel
import LQGMetric.Field.RandomDistVersion

/-! P104: the integral of a continuous test of the canonical field is a continuous function of the split; the facts
which hold for almost every disk with prescribed split. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P104
open MoT.Anc6 (toStrip ofStrip)
open S04 P91
open S05 (Split MarkedD total positiveSplits J)
open LQGMetric (pairJ CoordJ)

variable {γ : ℝ}

/-- The gauges are continuous in the mark. -/
theorem canon_mark (γ : ℝ) (u : S04.DiskField) {m : Measure ℂ} [IsFiniteMeasure m] (h0 : m ≠ 0) (hb : m (Metric.ball 0 1)ᶜ = 0) {yn : ℕ → ℂ} {y : ℂ}
    (hyn : ∀ n, ‖yn n‖ = 1) (hy : ‖y‖ = 1) (h : Tendsto yn atTop (𝓝 y)) (φ : HTest) :
    Tendsto (fun n => canon γ u m (yn n) φ) atTop (𝓝 (canon γ u m y φ)) := by
  have hB : MeasurableSet (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.measurableSet
  have e : m.restrict (Metric.ball 0 1) = m := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hb)
  have h0' : m (Metric.ball 0 1) ≠ 0 := fun k => h0 (by rw [← e]; exact Measure.restrict_eq_zero.2 k)
  obtain ⟨g1, g2⟩ := gauge_conv (μ := m) (Un := fun _ => Metric.ball 0 1) (U := Metric.ball 0 1) (Gn := fun _ => id) (G := id) (fun _ => hB) hB
    (fun _ => Subset.rfl) (fun p hp => .of_forall fun _ => hp) h0' (fun _ => aemeasurable_id) aemeasurable_id (fun p hp => mem_ball_zero_iff.1 hp)
    (fun _ _ => tendsto_const_nhds) hy h
  simp only [Measure.map_id, e] at g1 g2
  have hid : Conf id dWin dWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hz⟩
  have := canon_tendsto γ (fn := fun _ => id) (f := id) (.of_forall fun _ => hid) hid
    (Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x _ => ⟨univ, univ_mem, .of_forall fun n y _ => by simpa using hε⟩) (.of_forall hyn) hy h g1 g2 u φ
  simpa only [chg_id] using this

theorem canon_shift (γ : ℝ) (u : S04.DiskField) (m : Measure ℂ) {y : ℂ} (hy : ‖y‖ = 1) (c : ℝ) :
    canon γ (IGBlueprint.shift u c) m y = IGBlueprint.shift (canon γ u m y) c := S08J.chg_shift (conf_back hy _ _) u c

theorem canon_smul (γ : ℝ) (u : S04.DiskField) (m : Measure ℂ) (y : ℂ) {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) : canon γ u (c • m) y = canon γ u m y := by
  have e1 : gs (c • m) y = gs m y := cen_smul h0 h1
  have e2 : gb (c • m) y = gb m y := by unfold gb; rw [e1]; exact cen_smul h0 h1
  unfold canon; rw [e1, e2]

variable {A : Set HField}

/-- The canonical field of a sample, for all splits. -/
theorem canon_thet (h : S04.Subcritical γ) (hAF : ∀ k ∈ A, Fine γ k) {z : Split} (hz : z ∈ positiveSplits) {q : StripNoise × ℂ} (H1 : GoodW γ A 1 q.1)
    (H : GoodW γ A (total z) q.1) (hx : q.2 ∈ boundaryCircle) :
    GoodD (thet γ z q) ∧ canonD γ (thet γ z q) = IGBlueprint.shift (canon γ (S05.unitField γ (smp γ 1 q.1)) ((smp γ 1 q.1).2.1 : Measure ℂ)
      (boundaryLabel (smp γ 1 q.1).2.2 q.2 (z.1 / total z))) (2 / γ * Real.log (total z)) := by
  have hy := (thet_facts hz H.circ hx).1
  have e1 : (thet γ z q).2 = boundaryLabel (smp γ 1 q.1).2.2 q.2 (z.1 / total z) := by
    show boundaryLabel _ _ _ = _
    rw [GoodW.len h hAF H1 H, label_smul (exp_ne _).1 (exp_ne _).2]
  have ha : area (thet γ z q) = AM γ (ofStrip γ (S04.diskField γ (total z) q.1)) := state_area h (hAF _ H.mem)
  refine ⟨⟨hy, by rw [ha]; exact AM_ball _ _, by rw [ha]; exact AM_ne (hAF _ H.mem)⟩, ?_⟩
  have e2 : area (thet γ z q) = _ := GoodW.area h hAF H1 H
  have e3 : S05.unitField γ (thet γ z q).1.1 = IGBlueprint.shift (S05.unitField γ (smp γ 1 q.1)) (2 / γ * Real.log (total z)) := by
    show chg γ dWin _ (S04.diskField γ (total z) q.1) = _
    rw [H.shift]; exact S08J.chg_shift conf_strip _ _
  unfold canonD
  rw [e3, canon_shift γ _ _ hy, e2, canon_smul γ _ _ _ (exp_ne _).1 (exp_ne _).2, e1]

/-- The continuous tests. -/
def ctest (γ : ℝ) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) : MarkedD → ℝ≥0∞ := testF γ fun k => (Φ (pairJ hWin k) : ℝ≥0∞)

theorem measurable_ctest (γ : ℝ) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) : Measurable (ctest γ Φ) :=
  measurable_testF γ (Φ.continuous.measurable.comp (LQGMetric.measurableEmbedding_pairJ hWin).measurable).coe_nnreal_ennreal

theorem ctest_le (γ : ℝ) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (d : MarkedD) : ctest γ Φ d ≤ nndist Φ 0 := by
  unfold ctest testF; split_ifs
  · exact ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound Φ _)
  · exact zero_le

theorem pairJ_tendsto {kn : ℕ → HField} {k : HField} (h : ∀ φ : HTest, Tendsto (fun n => kn n φ) atTop (𝓝 (k φ))) :
    Tendsto (fun n => pairJ hWin (kn n)) atTop (𝓝 (pairJ hWin k)) := tendsto_pi_nhds.2 fun _ => h _

/-- **The kernel is continuous in the split** on these tests. -/
theorem jInt_cont (h : S04.Subcritical γ) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) : ContinuousOn (jInt γ (ctest γ Φ)) positiveSplits := by
  obtain ⟨A, -, hAF, -, hA⟩ := exists_fine h
  have := lam_prob h
  intro z hz
  refine tendsto_of_seq_tendsto fun w hw => ?_
  obtain ⟨hw1, hw2⟩ := tendsto_nhdsWithin_iff.1 hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 hw2
  rw [← tendsto_add_atTop_iff_nat N]
  have hwn : ∀ n, w (n + N) ∈ positiveSplits := fun n => hN _ (Nat.le_add_left N n)
  have hw3 : Tendsto (fun n => w (n + N)) atTop (𝓝 z) := (tendsto_add_atTop_iff_nat N).2 hw1
  have hm := measurable_ctest γ Φ
  have e : ∀ n, (jInt γ (ctest γ Φ) ∘ w) (n + N) = ∫⁻ q, ctest γ Φ (thet γ (w (n + N)) q) ∂lam γ := fun n => lint_J h (hwn n) hm
  show Tendsto (fun n => (jInt γ (ctest γ Φ) ∘ w) (n + N)) atTop (𝓝 (∫⁻ d, _ ∂_))
  simp only [e]
  rw [lint_J h hz hm]
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => (nndist Φ 0 : ℝ≥0∞)) (fun n => (hm.comp (measurable_thet h _)).aemeasurable)
    (fun n => .of_forall fun q => ctest_le γ Φ _) (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) ?_
  filter_upwards [lam_circle h, lam_fst h (goodW_ae h hA one_pos), lam_fst h (goodW_ae h hA (total_pos hz)),
    ae_all_iff.2 fun n => lam_fst h (goodW_ae h hA (total_pos (hwn n)))] with q hx H1 H Hn
  obtain ⟨a1, a2⟩ := canon_thet h hAF hz H1 H hx
  have b := fun n => canon_thet h hAF (hwn n) H1 (Hn n) hx
  have c1 : ctest γ Φ (thet γ z q) = Φ (pairJ hWin (canonD γ (thet γ z q))) := ite_eq_left a1
  have c2 : ∀ n, ctest γ Φ (thet γ (w (n + N)) q) = Φ (pairJ hWin (canonD γ (thet γ (w (n + N)) q))) := fun n => ite_eq_left (b n).1
  simp only [c1, c2]
  refine ENNReal.tendsto_coe.2 ((Φ.continuous.tendsto _).comp (pairJ_tendsto fun φ => ?_))
  rw [a2]; simp only [(b _).2, S03F1.shift_eval]
  have ht : Tendsto (fun n => total (w (n + N))) atTop (𝓝 (total z)) := ((continuous_fst.tendsto z).comp hw3).add ((continuous_snd.tendsto z).comp hw3)
  have hy : Tendsto (fun n => boundaryLabel ((smp γ 1 q.1).2.2 : Measure ℂ) q.2 ((w (n + N)).1 / total (w (n + N)))) atTop
      (𝓝 (boundaryLabel ((smp γ 1 q.1).2.2 : Measure ℂ) q.2 (z.1 / total z))) :=
    ((label_cont one_pos H1.circ hx).tendsto _).comp (((continuous_fst.tendsto z).comp hw3).div ht (total_pos hz).ne')
  have ha : ((smp γ 1 q.1).2.1 : Measure ℂ) = AM γ (ofStrip γ (S04.diskField γ 1 q.1)) := state_area h (hAF _ H1.mem)
  refine (canon_mark γ _ (by rw [ha]; exact AM_ne (hAF _ H1.mem)) (by rw [ha]; exact AM_ball _ _) (fun n => label_mem _ hx _) (label_mem _ hx _) hy φ).add ?_
  exact ((ht.log (total_pos hz).ne').const_mul _).mul_const _

/-! ### The facts for almost every disk -/

/-- The representation under the disk law. -/
theorem jInt_rep (h : S04.Subcritical γ) {z : Split} (hz : z ∈ positiveSplits) {F : MarkedD → ℝ≥0∞} (hF : Measurable F) (hi : S05.MarkInvariant γ F) :
    jInt γ F z = ∫⁻ d, F (model γ (canon γ (S05.unitField γ d.1.1) (area d) (mk1 d.2), z)) ∂J γ z := by
  obtain ⟨A, -, hAF, -, hA⟩ := exists_fine h
  have m1 : Measurable fun d : MarkedD => F (model γ (canon γ (S05.unitField γ d.1.1) (area d) (mk1 d.2), z)) :=
    hF.comp ((measurable_model h.2.ne).comp ((measurable_canon1 γ).prodMk measurable_const))
  unfold jInt
  rw [lint_J h hz hF, lint_J h hz m1]
  refine lintegral_congr_ae ?_
  filter_upwards [lam_circle h, lam_fst h (goodW_ae h hA (total_pos hz))] with q hx H
  obtain ⟨b1, b2, b3, b4⟩ := thet_facts hz H.circ hx
  have := (rep h (d := thet γ z q) (f := S04.diskField γ (total z) q.1) rfl (hAF _ H.mem) hx b1 b2 b3 b4).2 F hi
  rw [this, mk1_eq b1]; rfl

/-- The facts of the parent disk. -/
structure Parent (γ : ℝ) (A : Set HField) (d : MarkedD) : Prop where
  state : d.1.1 = diskState γ d.1.1.1
  mem : ofStrip γ d.1.1.1 ∈ A
  src : ‖d.1.2‖ = 1
  tgt : ‖d.2‖ = 1
  ne : d.1.2 ≠ d.2

theorem parent_ae (h : S04.Subcritical γ) (hAm : MeasurableSet A) (hA : ∀ s : ℝ, ∀ᵐ ω ∂shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A)
    {z : Split} (hz : z ∈ positiveSplits) : ∀ᵐ d ∂J γ z, Parent γ A d := by
  classical
  have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have hm : MeasurableSet {d : MarkedD | Parent γ A d} := by
    have e : {d : MarkedD | Parent γ A d} = {d | d.1.1.2 = (diskState γ d.1.1.1).2} ∩ ((fun d : MarkedD => ofStrip γ d.1.1.1) ⁻¹' A ∩
        ({d | ‖d.1.2‖ = 1} ∩ ({d | ‖d.2‖ = 1} ∩ {d | d.1.2 = d.2}ᶜ))) := by
      ext d
      exact ⟨fun k => ⟨congrArg Prod.snd k.state, k.mem, k.src, k.tgt, k.ne⟩, fun k => ⟨Prod.ext rfl k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩⟩
    rw [e]
    have m1 : Measurable fun d : MarkedD => d.1.1.1 := measurable_fst.fst.fst
    refine (measurableSet_eq_fun measurable_fst.fst.snd ((measurable_diskState h.2.ne).comp m1).snd).inter
      ((((measurable_ofStrip γ).comp m1) hAm).inter ((measurableSet_eq_fun measurable_fst.snd.norm measurable_const).inter
        ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)))
  have h1 := lint_J h hz (measurable_const.indicator hm.compl (f := fun _ => (1 : ℝ≥0∞)))
  have h2 : ∫⁻ q, ({d : MarkedD | Parent γ A d}ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) (thet γ z q) ∂lam γ = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [lam_circle h, lam_fst h (goodW_ae h hA (total_pos hz))] with q hx H
    obtain ⟨b1, b2, -, -⟩ := thet_facts hz H.circ hx
    have hP : Parent γ A (thet γ z q) := ⟨rfl, H.mem, hx, b1, b2⟩
    exact indicator_of_notMem (fun k : thet γ z q ∈ {d : MarkedD | Parent γ A d}ᶜ => k hP) _
  rw [h2, lintegral_indicator hm.compl, lintegral_const, one_mul, Measure.restrict_apply_univ] at h1
  exact h1

/-- The canonical field of almost every disk is good. -/
theorem canon_ae (h : S04.Subcritical γ) (hAm : MeasurableSet A) (hAi : ∀ g : DiskAut, ∀ k ∈ A, P88.moved γ g k ∈ A)
    (hA : ∀ s : ℝ, ∀ᵐ ω ∂shapeLaw γ, ofStrip γ (S04.diskField γ s ω) ∈ A) {z : Split} (hz : z ∈ positiveSplits) :
    ∀ᵐ d ∂J γ z, canon γ (S05.unitField γ d.1.1) (area d) (mk1 d.2) ∈ A := by
  filter_upwards [parent_ae h hAm hA hz] with d H
  obtain ⟨g, h1, -⟩ := canon_moved H.state H.tgt
  rw [mk1_eq H.tgt]
  show canonD γ d ∈ A
  rw [h1]; exact hAi g _ H.mem

end CriticalFK.P104

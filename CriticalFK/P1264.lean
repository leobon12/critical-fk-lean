import CriticalFK.P511Plan
import CriticalFK.P1264Compact
import CriticalFK.P1264Window

/-! `P511.Gap4`: the exponential concentration under the raw reference is
transferred to the lifted law and gives tightness of each window coordinate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P1264
open S08 P511

instance : Countable I01.FiniteBalancedSample := by
  unfold I01.FiniteBalancedSample; infer_instance

lemma uniformOn_apply {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (s : Finset A) (B : Set A) :
    S20.uniformOn s B = (s.card : ℝ≥0∞)⁻¹ * ((s.filter (· ∈ B)).card : ℝ≥0∞) := by
  simp [S20.uniformOn, Measure.finsetSum_apply, Set.indicator_apply]

lemma uniformOn_small {A : Type*} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {s : Finset A} (hs : s.Nonempty) (B : Set A) {ε : ℝ}
    (h : ((s.filter (· ∈ B)).card : ℝ) ≤ ε * s.card) :
    S20.uniformOn s B ≤ ENNReal.ofReal ε := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [uniformOn_apply, mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' hc.le]
  exact ENNReal.ofReal_le_ofReal h

/-- The likelihood bound beats the raw failure probability. -/
lemma lifted_rare {c : S20.ScaleParameters} {E : Experiment} {C : ℝ} {n : ℕ}
    (hC : (S20.liftedLaw c E n).map (fun z => (prefixReading E n z.1, z.2)) ≤
      ENNReal.ofReal (Real.exp (C * ((E.parameters n).N + 1))) • prefixAddressReference c E n)
    {B : Set (Prefix (E.parameters n).p × (Fin c.moment → ℤ))}
    (hB : prefixAddressReference c E n B ≤
      ENNReal.ofReal (Real.exp (-(C + 1) * ((E.parameters n).N + 1)))) :
    S20.liftedLaw c E n {z | (prefixReading E n z.1, z.2) ∈ B} ≤
      ENNReal.ofReal (Real.exp (-((E.parameters n).N : ℝ))) := by
  calc S20.liftedLaw c E n {z | (prefixReading E n z.1, z.2) ∈ B}
      = (S20.liftedLaw c E n).map (fun z => (prefixReading E n z.1, z.2)) B :=
        (Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete).symm
    _ ≤ ENNReal.ofReal (Real.exp (C * ((E.parameters n).N + 1))) *
        prefixAddressReference c E n B := by simpa using hC B
    _ ≤ ENNReal.ofReal (Real.exp (C * ((E.parameters n).N + 1))) *
        ENNReal.ofReal (Real.exp (-(C + 1) * ((E.parameters n).N + 1))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-((E.parameters n).N + 1 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

theorem Gap4_of : CriticalFK.P511.Gap4 := by
  intro c E hE hdom hconc h a j b
  have hprob := fun n => raw_lift_probability hE n
  have hfin : ∀ n, IsFiniteMeasure (S20.typicalLaw c E n) := fun n => by
    unfold S20.typicalLaw; infer_instance
  have hmeas : Measurable (fun w : I01.MainTangentArray c.moment => (w h a).windows j b) := by
    have h1 : Measurable (fun w : S20.TangentRecord => w.windows j b) :=
      (measurable_pi_apply b).comp ((measurable_pi_apply j).comp
        (measurable_fst.comp (comap_measurable _)))
    exact h1.comp ((measurable_pi_apply a).comp (measurable_pi_apply h))
  have hmap : (fun n => (jointLaw c E n).map (fun w => (w h a).windows j b)) =
      fun n => (S20.typicalLaw c E n).map
        (fun z => (S20.shiftedTangentReading c E n z h a).windows j b) := by
    funext n
    rw [jointLaw, Measure.map_map hmeas Measurable.of_discrete]; rfl
  rw [hmap]
  apply tight_of_stopped (fun n => S20.typicalLaw c E n)
  intro m δ hδ
  obtain ⟨C, hC0, hC⟩ := hdom
  obtain ⟨K, hK, hev⟩ := hconc h a j b m (C + 1) (δ / 2) (by linarith) (by linarith)
  refine ⟨K, hK, ?_⟩
  have hN : Tendsto (fun n => Real.exp (-((E.parameters n).N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.comp hE.1.2.2.2.1)
  filter_upwards [hev, window_eq_prefix hE h j b m, logLevels_eventually_nonempty hE.1,
    hN.eventually (gt_mem_nhds (half_pos hδ))] with n hn hw hne hexp
  have := hprob n
  have := P395.uniformOn_prob hne
  have hrare := lifted_rare (hC n) hn
  set B : Set (I01.FiniteBalancedSample × (Fin c.moment → ℤ)) :=
    {z | (prefixReading E n z.1, z.2) ∈ {z | δ / 2 * (S20.logLevels c (E.parameters n)).card ≤
      ((atypicalLevels c E n h a j b m K z).card : ℝ)}} with hBdef
  have hsupp : ∀ᵐ z ∂S20.liftedLaw c E n, ∀ i, z.2 i ∈ E.candidates n := by
    have := (hE.2.1 n).1
    obtain ⟨C', -, hC'⟩ := hE.2.2.1
    filter_upwards [P395.lift_support (P := E.original n) (E := S20.liftEvent c E n)
      (bad := E.bad n) (d := c.moment) MeasurableSet.of_discrete (hE.2.1 n).2.2
      (ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (hE.2.2.2.1 n)))]
      with z hz i
    exact (hC' n).1 z.1 (hz.2 i)
  rw [S20.typicalLaw, Measure.prod_apply MeasurableSet.of_discrete]
  calc ∫⁻ z, S20.uniformOn (S20.logLevels c (E.parameters n)) (Prod.mk z ⁻¹'
        {z | stopVector m ((S20.shiftedTangentReading c E n z h a).windows j b) ∉ K})
          ∂S20.liftedLaw c E n
      ≤ ∫⁻ z, ENNReal.ofReal (δ / 2) + B.indicator 1 z ∂S20.liftedLaw c E n := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsupp] with z hz
        by_cases hzB : z ∈ B
        · rw [indicator_of_mem hzB]
          exact prob_le_one.trans le_add_self
        · refine (uniformOn_small hne _ ?_).trans le_self_add
          have hlt : ((atypicalLevels c E n h a j b m K (prefixReading E n z.1, z.2)).card : ℝ) <
              δ / 2 * (S20.logLevels c (E.parameters n)).card := not_le.1 hzB
          refine le_of_eq_of_le ?_ hlt.le
          congr 2
          refine Finset.filter_congr fun l hl => ?_
          exact not_congr (Eq.to_iff (congrArg (· ∈ K) (hw z.1 (z.2 a) (hz a) l hl)))
    _ = ENNReal.ofReal (δ / 2) + S20.liftedLaw c E n B := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one MeasurableSet.of_discrete]
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        gcongr
        exact hrare.trans (ENNReal.ofReal_le_ofReal hexp.le)
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

end CriticalFK.P1264

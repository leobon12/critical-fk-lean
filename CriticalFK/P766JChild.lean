import CriticalFK.P766JFresh

/-! Copy of `P470Child` for the path `jumpReadout` (P766).
P470: the field and the marks of a disk which has been cut off: almost surely its exploration is regular. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S07 S44 P230
open S05 (MarkedD Geometry PinchDisk rawCut pinchRun pinchChild J componentChart incomingPrime primePreimage)
open S04 (circleFrom)
open F04 (positiveQuadrant)
open P112 (Marks)
open P100 (Fine2)

/-- The root of the `n`-th cut disk. -/
def xN (n : ℕ) (p : CutSample) : ℂ := (rawCut 2 p.1 p.2 n).elim 0 fun ch => incomingPrime p.1 p.2 ch
/-- The preimage of the point `y` under its chart. -/
def yN (n : ℕ) (y : ℂ) (p : CutSample) : ℂ := (rawCut 2 p.1 p.2 n).elim 0 fun ch => primePreimage ch.chart y

theorem Hyp.marks_meas (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) (n : ℕ) {y : MarkedD → ℂ} (hy : Measurable y) {B : Set CutSample}
    (hBm : MeasurableSet B) (hB : ∀ᵐ p ∂S44.cutLaw z, p ∈ B ↔ NCut n p.1 p.2) :
    AEMeasurable (xN n) ((S44.cutLaw z).restrict B) ∧ AEMeasurable (fun p => yN n (y p.1) p) ((S44.cutLaw z).restrict B) := by
  have := J_prob hz
  have := critLaw_prob
  have : IsProbabilityMeasure (S44.cutLaw z) := by unfold S44.cutLaw; infer_instance
  have hR : AEMeasurable (S07.cutReadout 2) (S44.cutLaw z) := (H.read z hz).1
  obtain ⟨G, hGm, hGa, hG⟩ := P149.full_measurable_subset ((hR.ae_eq_mk.and (H.ae_law hz)).and hB)
  set R₀ := hR.mk _ with hR₀
  have hR₀m : Measurable R₀ := hR.measurable_mk
  have hoff : ∀ p ∈ G, (R₀ p).exploration.offspring n = (rawCut 2 p.1 p.2 n).map (pinchChild 2 p.1 p.2) := fun p hp => by
    rw [← (hG p hp).1.1]; rfl
  have hae : ∀ᵐ p ∂(S44.cutLaw z).restrict B, p ∈ G ∩ B := (ae_restrict_of_ae hGa).and (ae_restrict_mem hBm)
  constructor
  · have m : Measurable fun p => ((R₀ p).exploration.offspring n).elim (0 : ℂ) fun c => c.disk.2 := by
      have h0 : Measurable fun c : PinchDisk S05.D => c.disk.2 := (measurable_fst.comp (comap_measurable _)).snd
      exact ((S06P1.measurable_elim _ h0).comp (P155.meas_offspring n)).comp hR₀m
    refine ⟨_, m, ?_⟩
    filter_upwards [hae] with p hp
    rw [hoff p hp.1]
    unfold xN
    rcases rawCut 2 p.1 p.2 n with _ | ch <;> rfl
  · let F : CutSample × ℝ → ℂ := fun q => if q.1 ∈ G ∩ B then P155.chC n (R₀ q.1) (circleFrom 1 q.2) else 0
    have hch : ∀ p ∈ G ∩ B, ∃ ch, rawCut 2 p.1 p.2 n = some ch ∧ P155.chC n (R₀ p) = ch.chart ∧ ContinuousOn ch.chart (Metric.closedBall 0 1) := by
      intro p hp
      obtain ⟨ch, h1, -⟩ := (hG p hp.1).2.1 hp.2
      refine ⟨ch, h1, ?_, ?_⟩
      · unfold P155.chC; rw [hoff p hp.1, h1]; rfl
      · obtain ⟨a1, -, a3⟩ := P100.raw_iff.1 h1
        rw [a3]
        exact (a1.chart (hG p hp.1).1.2.1 (hG p hp.1).1.2.2.fair).cont
    have hF : Measurable F := by
      have h1 : Measurable (Function.uncurry fun (a : ℝ) (p : CutSample) => F (p, a)) := by
        refine measurable_uncurry_of_continuous_of_measurable (fun p => ?_) (fun a => ?_)
        · by_cases hp : p ∈ G ∩ B
          · obtain ⟨ch, -, h2, h3⟩ := hch p hp
            have : (fun a => F (p, a)) = fun a => ch.chart (circleFrom 1 a) := funext fun a => by
              show (if _ then _ else _) = _
              rw [ite_eq_left hp, h2]
            rw [this]
            refine h3.comp_continuous (P91.continuous_circleFrom 1) fun a => ?_
            have : circleFrom 1 a ∈ S04.boundaryCircle := P91.circleFrom_mem (by simp [S04.boundaryCircle]) a
            exact mem_closedBall_zero_iff.2 (le_of_eq this)
          · have : (fun a => F (p, a)) = fun _ => 0 := funext fun a => ite_eq_right hp
            rw [this]; exact continuous_const
        · have h2 : Measurable fun p : CutSample => P155.chC n (R₀ p) (circleFrom 1 a) := (P155.meas_chC n (circleFrom 1 a)).comp hR₀m
          exact Measurable.ite (hGm.inter hBm) h2 measurable_const
      exact h1.comp measurable_swap
    have hE : MeasurableSet {q : CutSample × ℝ | q.2 ∈ Icc (0 : ℝ) 1 ∧ F q = y q.1.1} :=
      (measurable_snd measurableSet_Icc).inter (measurableSet_eq_fun hF (hy.comp measurable_fst.fst))
    have h := (P91.continuous_circleFrom 1).measurable.comp_aemeasurable (P101.aemeasurable_sInf_section (ν := (S44.cutLaw z).restrict B) hE)
    refine h.congr ?_
    filter_upwards [hae] with p hp
    obtain ⟨ch, h1, h2, -⟩ := hch p hp
    unfold yN
    rw [h1]
    show circleFrom 1 (sInf {a : ℝ | a ∈ Icc (0 : ℝ) 1 ∧ F (p, a) = y p.1}) = circleFrom 1 (sInf {a : ℝ | a ∈ Icc 0 1 ∧ ch.chart (circleFrom 1 a) = y p.1})
    have : ∀ a, F (p, a) = ch.chart (circleFrom 1 a) := fun a => by
      show (if _ then _ else _) = _
      rw [ite_eq_left hp, h2]
    simp only [this]

/-- **The exploration in a cut disk is regular**, towards any second mark which depends on the marked disk only. -/
theorem Hyp.ae_child (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {y : MarkedD → ℂ} (hy : Measurable y) :
    ∀ᵐ w ∂sL z, ∀ n, NCut n w.1 (gE w) → GoodMarks (xN n (w.1, gE w)) (yN n (y w.1) (w.1, gE w)) →
      FOK (chordField 0 (xN n (w.1, gE w)) (yN n (y w.1) (w.1, gE w)) (kF n w.1 (gE w) w.2)) := by
  refine ae_all_iff.2 fun n => ?_
  have := J_prob hz
  have := critLaw_prob
  have : IsProbabilityMeasure (S44.cutLaw z) := by unfold S44.cutLaw; infer_instance
  obtain ⟨hσ, hσl⟩ := H.trans.2.2 z hz 0
  obtain ⟨B, hBm, hB, hk, hM⟩ := H.fresh_law hz n
  obtain ⟨hx, hy'⟩ := H.marks_meas hz n hy hBm hB
  have h1 := ae_chord H.trans H.fok (ν := (S44.cutLaw z).restrict B) hx.measurable_mk hy'.measurable_mk
  have h2 : ∀ᵐ q ∂((S44.cutLaw z).restrict B).prod (levelLaw 0), xN n q.1 = hx.mk _ q.1 := Measure.quasiMeasurePreserving_fst.ae hx.ae_eq_mk
  have h3 : ∀ᵐ q ∂((S44.cutLaw z).restrict B).prod (levelLaw 0), yN n (y q.1.1) q.1 = hy'.mk _ q.1 := Measure.quasiMeasurePreserving_fst.ae hy'.ae_eq_mk
  have h4 : ∀ᵐ q ∂((S44.cutLaw z).restrict B).prod (levelLaw 0), GoodMarks (xN n q.1) (yN n (y q.1.1) q.1) →
      FOK (chordField 0 (xN n q.1) (yN n (y q.1.1) q.1) q.2) := by
    filter_upwards [h1, h2, h3] with q a b c
    rw [b, c]; exact a
  rw [← hM] at h4
  have hN : NullMeasurableSet {w | NCut n w.1 (gE w)} (sL z) := by
    have h5 : NullMeasurableSet (S44.signedSample 0 ⁻¹' B) (sL z) := hσ.nullMeasurable hBm
    refine h5.congr (eventuallyEqSet_iff.2 ?_)
    rw [← hσl] at hB
    exact ae_of_ae_map hσ hB
  exact (ae_restrict_iff'₀ hN).1 (ae_of_ae_map ((hσ.mono_measure Measure.restrict_le_self).prodMk hk) h4)

end CriticalFK.P766.J

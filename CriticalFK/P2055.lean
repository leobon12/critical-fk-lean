import CriticalFK.P2055Finish
import CriticalFK.P1993Plan
import CriticalFK.P1991Twin
import CriticalFK.P1992
import CriticalFK.P474ListRecovery
import CriticalFK.P472Curve

/-! P2055: **`P1993.Gap2`**: almost every exploration, seen through w ↦ z + a w in the unit t, is a good exploration again. This file has the facts which hold almost surely
(`able_ae`) and the statement; the map is `moved` (`P2055Make`), the visits are `seen` (`P2055Tour`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open CriticalFK.I01
open S11
open K13 (Input Slice Data Visit Met caller quantum branchOf rim source target IsExploration OnSphere)
open S07 (branchPath cutReadout)

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- The clock counts the small jumps of the branch, at all times before the end. -/
def Counts (b : S07.CriticalBranch) : Prop := ∀ T : ℝ≥0, (T : ℝ≥0∞) < (branchPath b).1 → UniformClock (branchPath b) T

theorem counts_ae (H : P1860.CutInputs) (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n j, Met r.2.1 n → Counts (branchOf r.2.1 n j) := by
  have := P1860.unitSplit_law.1
  have hR : ∀ᵐ p ∂S44.cutMix P1860.unitSplit, Counts (cutReadout 2 p) := by
    have k : ∀ᵐ v ∂P1860.unitSplit.bind S07.cornerLaw, P229.ClockReadout v := P229.mix_readout P149.L5_1_of measurable_id P1860.unitSplit_law.2
    rw [← P474.cutMix_path_law H.h53' P1860.unitSplit_law] at k
    exact (ae_of_ae_map (P474.cutMix_branchPath_aemeasurable H.h53' P1860.unitSplit_law) k).mono fun p hp => hp.1
  rw [← P1860.split_mix] at hR
  filter_upwards [P1860.branches_run H.h53 H.h57 (P474.critMap_exists_of H.h53') hR hq] with r h1 n j hn
  obtain ⟨g, a1, a2, a3, a4⟩ := h1 n j hn
  have hb := P230.fac_pos (Real.log (P1860.peri r.2.1 n))
  have R := (a2.run a3).path
  rw [a4]
  intro T hT
  obtain ⟨u, rfl⟩ : ∃ u, T = P230.fac (Real.log (P1860.peri r.2.1 n)) * u := ⟨(P230.fac _)⁻¹ * T, (mul_inv_cancel_left₀ hb.ne' T).symm⟩
  exact R.clock hb (a1 u ((R.lt_life hb u).1 hT))

/-- What is used of the branches of one exploration. -/
theorem lines_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (h4 : S10.P5_7_line) (hc : S44.Q16_curve) (hk : S44.Q17_clock) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → Lines r.2 n := by
  filter_upwards [P1862.transfer P158.l44 (P2038.fresh_straight h4 P463.Q13_transport_of hc hk) Λ q inferInstance hΛ hq, P1901.mean_int_ae hC h6 hΛ hq] with r a b n hn
  obtain ⟨m, hm⟩ := b n hn
  exact fun j => a n hn m hm j

/-- **Almost every exploration can be moved.** -/
theorem able_ae (hJ : S44.R_jumpNodes) (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (H : P1860.CutInputs) (m2 : S44.Q13_fresh) (hΛ : OnSphere Λ)
    (hq : IsExploration q Λ) (z : ℂ) {a : ℂ} (ha : a ≠ 0) : ∀ᵐ r ∂(Λ ⊗ₘ q), Able z a r.2 := by
  have hF := P1853.field_ae hC h6 (P231.ae_fair P201.U6_1a_new h6.1 h6.2.1) hΛ hq
  filter_upwards [P1853.field_ae hC h6 (fields_ae hC h6 hs H.h53' H.dense m2 z ha) hΛ hq, hq.shown, P1853.nodes_good hJ hq hF, P1853.reads_good hq, P1853.charts_good hq,
    P1860.ends_ae hq, P1991.ready_ae H hq, counts_ae H hq] with r a b c d e f g h
  have ends : ∀ n, Met r.2.1 n → ∀ k, target r.2.1 n k ∈ S04.boundaryCircle := fun n hn k => ((f n hn).2.2 k).1
  refine ⟨⟨a, ?_⟩, ⟨a.nice, b.charts, e.disks, fun n hn => (P1853.goodRim_iff _).2 ⟨(e.disks n hn).rim, (e.disks n hn).pos⟩, d, c, ends⟩, fun n hn => ?_⟩
  · obtain ⟨w, w1, w2, -⟩ := b.central; exact ⟨w, w1, w2⟩
  · have G := fun j => c n j hn (ends n hn j)
    exact ⟨P1864.fits_of (b.charts n hn), d n hn, G, fun j => run_good (G j) (g n j hn).nice (h n j hn), fun j => (g n j hn).nice⟩

/-- **`P1993.Gap2`.** -/
theorem Gap2_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs) (hli : CriticalFK.S10.P5_7_line)
    (h53 : CriticalFK.S07.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (h5 : CriticalFK.S44.P5_3) (hx3 : CriticalFK.S44.P5_3_mixed) (hd : CriticalFK.S44.Q13_dense)
    (hc : CriticalFK.S44.Q17_clock) (hw : CriticalFK.S44.Q17_law) (hr : CriticalFK.S44.CriticalReadout_measurable) (hJ : CriticalFK.S44.R_jumpNodes)
    (m2 : CriticalFK.S44.Q13_fresh) : CriticalFK.P1993.Gap2 := by
  intro t z a ht ha κ Ω _ _ x T F L hx q hq
  have H : P1860.CutInputs := ⟨h53, h5, h57, hx3, hd, hc⟩
  have hcu : S44.Q16_curve := P472.Q16_curve_of (P474.critMap_exists_of h5) P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) hd hc hr hw
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  have iq := hq.markov
  have := K13.surface_finite hx.1
  have hΛ := K13.surface_onSphere hx.1
  have hm : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), ST2.DistinctMarks r.1.2.1.1.1.2 := by
    refine ae_of_ae_map (f := Prod.fst) (p := fun v : Input => ST2.DistinctMarks v.2.1.1.1.2) measurable_fst.aemeasurable ?_
    rw [← Measure.fst, Measure.fst_compProd]
    exact P1853.sphere_distinct hΛ
  filter_upwards [P1992.lower hF hx.1 hq ((able_ae hJ hC h6 hs H m2 hΛ hq z ha).and ((lines_ae hC h6 hli hcu hc hΛ hq).and hm))] with r ⟨a1, a2, a3⟩ A hA hG hf
  exact ⟨moved t z ha r, seen t z ha r.2 A, moved_of ha a1, good_seen ht a1 a2 a3 hG, finish_seen a1 a3 hA hf⟩

end CriticalFK.P2055
#print axioms CriticalFK.P2055.Gap2_of
#check (CriticalFK.P2055.Gap2_of : CriticalFK.S02.CLE4SphereLaw → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S10.P5_7_line → CriticalFK.S07.P5_3 →
  CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3 → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S44.Q17_law →
  CriticalFK.S44.CriticalReadout_measurable → CriticalFK.S44.R_jumpNodes →
  CriticalFK.S44.Q13_fresh → CriticalFK.P1993.Gap2)

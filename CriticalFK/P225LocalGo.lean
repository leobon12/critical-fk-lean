import CriticalFK.P225Carriers
import IGBlueprint.Lib.N72_8FinTlg

/-!
# P225: two paths go on together, for all `0 < k ≤ 4`

`localGo`: the theorem `Tsn.localGo` of the library, for `0 < k ≤ 4` in place of `0 < k < 4`. One set of samples (word, stage,
field), which has full measure for every LEGAL word, such that two samples whose fields agree in a chart start together at a common
root, and go on together at each time up to which they agree. The proofs are those of the library; only the life of the stage
needs a new word: it is infinite for a legal word.
-/

set_option autoImplicit false
noncomputable section

namespace CriticalFK.P225

section Tested
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_6Gen IGBlueprint.Lib.N62_8Fin
open IGBlueprint.Lib.N59_1Fin (later_good)
open N4_6LandingStop N4_6RestartActual IGBlueprint.Lib.N4_6RestartGen
open QuantumZipper (Hbar)

theorem ae_reg {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) : ∀ᵐ a ∂stageLaw k w, Reg w a ∧ a.life = ⊤ := by
  filter_upwards [N7_2Fin.ae_facts hk (N5_2.ready_of_legal hw)] with a h
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  have hl := a6 hw
  exact ⟨⟨a1, a2, a4, a5, fun s _ t _ h => a3.1 (show (s : ℝ≥0∞) < a.life from hl ▸ ENNReal.coe_lt_top)
    (show (t : ℝ≥0∞) < a.life from hl ▸ ENNReal.coe_lt_top) h⟩, hl⟩

theorem ae_coreSet {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) : ∀ᵐ a ∂stageLaw k w, (w, a) ∈ CoreSet := by
  filter_upwards [ae_reg hk hw] with a ha
  obtain ⟨h1, h2⟩ := ha
  have h2 : 0 < a.life := h2 ▸ ENNReal.zero_lt_top
  exact ⟨N5_2.ready_of_legal hw, mem_gen_of_regular (N42_1Fin.regular_of h1 h2), N2_8Transfer.mem_G8 h1.fr h1.gen h1.zero h1.inj, h2, h1.fr,
    readTr_of h1.fr.1 h1.tr⟩

theorem exists_tested {k : ℝ} {C : Set Sample} (hk : ordinary k) (hC : Carrier k C) : ∃ E : Set (Word × (Stage × HField)), MeasurableSet E ∧
    (∀ w : Word, w.legal → ∀ᵐ p ∂coupled k w, (w, p) ∈ E) ∧ ∀ v X g, (v, (X, g)) ∈ E → N59_1Fin.Tested k C v X g := by
  obtain ⟨S₁, hS₁, hR⟩ := exists_read_carrier hk.1
  have hpm : Measurable fun p : Word × (Stage × HField) => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨{p | (p.1, p.2.1) ∈ CoreSet ∧ (p.1, (Curve.ofRaw (PathMeasurable.raw p.2.1), p.2.2)) ∈ C ∧
    p ∈ timeCarrier k S₁ ∧ p ∈ restartCarrier k C}, ?_, fun w hw => ?_, ?_⟩
  · refine (hpm measurableSet_coreSet).inter (MeasurableSet.inter ?_
      ((measurableSet_timeCarrier k hS₁.1).inter (measurableSet_restartCarrier k hC.1)))
    exact (measurable_fst.prodMk ((PathMeasurable.measurable_path'.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))) hC.1
  · have h1 := N15_6.coupled_fst hk.1 hw.1
    have h2 : ∀ᵐ p ∂coupled k w, (w, p.1) ∈ CoreSet := by
      refine ae_of_ae_map (f := Prod.fst) (p := fun a => (w, a) ∈ CoreSet) measurable_fst.aemeasurable ?_
      rw [h1]
      exact ae_coreSet hk hw
    have h3 : ∀ᵐ p ∂coupled k w, (w, (p.1.path, p.2)) ∈ C :=
      ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hw.1) (hC.2.2 w (N5_2.ready_of_legal hw))
    filter_upwards [h2, h3, ae_timeCarrier hk.1 hw.1 hS₁.1 hS₁.2.2, ae_restartCarrier hk.1 hw.1 hC.1 hC.2.2]
      with p h2 h3 h4 h5
    refine ⟨h2, ?_, h4, h5⟩
    rwa [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (core_facts h2).2.1.gen)] at h3
  · rintro v X g ⟨h1, h2, h3, h4⟩
    obtain ⟨hw, hX, -, hl⟩ := core_facts h1
    have hrd : ∀ p ∈ S₁, p.1.ready := hS₁.2.1
    refine ⟨hw, hX, hl, ?_, fun j hj hjl => ?_, fun s t hst ht => stage_leaves hX hrd h3 hst ht, fun s m t ht => ?_⟩
    · rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hX.gen)]; exact h2
    · obtain ⟨a1, a2, a3⟩ := later_facts hX hrd h3 rfl hj hjl
      exact ⟨a1, a2, a3, hR _ (timeCarrier_at h3 rfl hj hjl)⟩
    · have h5 := restartCarrier_landing h4 ht
      obtain ⟨ht0, htL, j, hj⟩ := N4_6BoundaryFamily.exists_landing_stop_index hX.gen ht
      have he : landingCode (j.1 : ℝ).toNNReal j.2 X = t := (landingCode_eq h4.1.1.1.2.2 _ _).trans hj
      have hT := h4.2 j
      rw [he] at hT
      obtain ⟨hb, -⟩ := hT ht0 htL
      obtain ⟨a1, a2⟩ := later_good hX hb ht0 htL (hC.2.1 _ h5).1
      refine ⟨a1, a2, hC.2.1 _ h5, ?_⟩
      rwa [N4_6Lifted.liftedFuture_eq a1.ga a1.gb a1.Wa a1.Wb a1.a0 a1.b0 a1.pos a1.lt a1.life a1.shift] at h5

end Tested

section Rode
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_4 IGBlueprint.Lib.N4_6Gen
open IGBlueprint.Lib.N62_8Fin (Sample Carrier later later_rst)
open IGBlueprint.Lib.N65_1Fin (testCarrier measurableSet_testCarrier testCarrier_at)
open IGBlueprint.Lib.N59_1Fin (Tested)
open IGBlueprint.Lib.N72_8Fin.Rid (timed measurableSet_timed aeTimed measurableSet_aeTimed read_code Rode)
open N42_1WordReads

theorem ae_aeTimed {k : ℝ} (hk : ordinary k) {S : Set Sample} (hS : Carrier k S) {w : Word} (hw : w.ready) : ∀ᵐ p ∂coupled k w, (w, p) ∈ aeTimed k S := by
  have hP : IsProbabilityMeasure (coupled k w) := N4_1.isProbabilityMeasure_coupled hk.1 hw.1
  have h1 : MeasurableSet {q : ℝ × (Stage × HField) | (q.1, (w, q.2)) ∈ timed k S} :=
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)) (measurableSet_timed k hS.1)
  refine (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := coupled k w) (p := fun s p => (s, (w, p)) ∈ timed k S) h1).1 (Eventually.of_forall fun s => ?_)
  filter_upwards [ae_testCarrier (T := fun _ (_ : Unit) _ => ((s.toNNReal : ℝ≥0) : ℝ≥0∞)) hk hw [] (fun _ => ⟨measurable_const, fun _ _ _ _ => Iff.rfl⟩)
    hS.1 hS.2.2] with p hp h0 hl
  have := hp.2 ()
  simp only [ENNReal.toNNReal_coe] at this
  exact this h0 hl

theorem exists_rode {k : ℝ} {u : BoundaryPlan} (hk : ordinary k) {C : Set Sample} (hC : Carrier k C) (hu : ∀ i ∈ u, BoundaryTurn.valid i) :
    ∃ E : Set ((Word × WordLog) × (Stage × HField)), MeasurableSet E ∧ (∀ (w : Word) (l : WordLog), w.legal → ∀ᵐ p ∂coupled k w, ((w, l), p) ∈ E) ∧
      ∀ v l X g, ((v, l), (X, g)) ∈ E → Rode k C u l v X g := by
  obtain ⟨E₁, hE₁, hf₁, hT⟩ := exists_tested hk hC
  have hcu : Countable {i // i ∈ u} := (List.finite_toSet u).countable.to_subtype
  let T : {i // i ∈ u} → WordLog → Stage → ℝ≥0∞ := fun i => i.1.test
  have hpm : Measurable fun p : (Word × WordLog) × (Stage × HField) => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  refine ⟨{p | (p.1.1, p.2) ∈ E₁ ∧ p ∈ testCarrier k T C ∧ (p.1.1, p.2) ∈ aeTimed k C}, ?_, fun w l hw => ?_, ?_⟩
  · have h1 : MeasurableSet (testCarrier k T C) := measurableSet_testCarrier k (T := T) (fun i => (hu i.1 i.2).1) hC.1
    exact (hpm hE₁).inter (h1.inter (hpm (measurableSet_aeTimed k hC.1)))
  · filter_upwards [hf₁ w hw, ae_testCarrier (T := fun l i => T i l) hk (N5_2.ready_of_legal hw) l (fun i => ownT_of_valid (hu i.1 i.2) l) hC.1 hC.2.2,
      ae_aeTimed hk hC (N5_2.ready_of_legal hw)] with p h1 h2 h3 using ⟨h1, h2, h3⟩
  · rintro v l X g ⟨h1, h2, h3⟩
    have hb := hT _ _ _ h1
    have hG : X ∈ Gen := h2.1
    refine ⟨hb, ?_, fun i hi t ht h0 hl => ?_⟩
    · filter_upwards [h3] with s hs h0 hl
      obtain ⟨a1, a2⟩ := hs h0 hl
      exact ⟨later_rst hb.reg a1 h0 hl, read_code hG h0 hl ⟨a1, a2⟩⟩
    · have h4 := h2.2 ⟨i, hi⟩
      simp only [T, ht, ENNReal.toNNReal_coe] at h4
      exact ⟨later_rst hb.reg (h4 h0 hl).1 h0 hl, read_code hG h0 hl (h4 h0 hl)⟩

end Rode

section Go
open MeasureTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N43_1Fin (tr)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads Carrier later later_rst)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol StS Match)
open IGBlueprint.Lib.N72_8Fin.Tlg (Smp exists_runs glue start_go inner_go contact_go)
open IGBlueprint.Lib.N72_8Fin.Rid (tr_cont tr_inj Good)

/-- A Borel set of samples which has full measure for every legal word. -/
def FullL (k : ℝ) (E : Set StS) : Prop := MeasurableSet E ∧ ∀ w : Word, w.legal → ∀ᵐ z ∂coupled k w, (w, z) ∈ E

theorem exists_smp {k : ℝ} (hk : ordinary k) {C : Set Sample} (hC : Carrier k C) :
    ∃ E : Set StS, FullL k E ∧ ∀ w X g, (w, (X, g)) ∈ E → Smp C k w X g := by
  obtain ⟨E₁, hE₁, hf₁, hT⟩ := exists_tested hk hC
  obtain ⟨E₂, hE₂, hf₂, hT₂⟩ := exists_rode (u := []) hk hC (fun i hi => absurd hi (by simp))
  have hm : Measurable fun p : Word × (Stage × HField) => ((p.1, ([] : WordLog)), p.2) := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  refine ⟨E₁ ∩ (fun p : Word × (Stage × HField) => ((p.1, ([] : WordLog)), p.2)) ⁻¹' E₂, ⟨hE₁.inter (hm hE₂), fun w hw => ?_⟩, fun w X g h => ⟨hT _ _ _ h.1, (hT₂ _ _ _ _ h.2).ae⟩⟩
  filter_upwards [hf₁ w hw, hf₂ w [] hw] with z a b using ⟨a, b⟩

theorem exists_both {k : ℝ} (hk : ordinary k) : ∃ C U : Set Sample, C ⊆ U ∧ N65_1Fin.MarkSet k U ∧ Carrier k C ∧ Rigid k C ∧ ∀ p ∈ C, Reads k p.1 p.2.2 := by
  obtain ⟨U, u1, u2, u3⟩ := exists_mark hk
  have hU : N65_1Fin.MarkSet k U := ⟨u1, u2, u3⟩
  obtain ⟨S, h1, h2, h3⟩ := rigidStep hk
  refine ⟨S ∩ U, U, inter_subset_right, hU, ⟨h1.1.inter hU.car.1, fun p hp => h1.2.1 p hp.1, fun w hw => ?_⟩, ?_, fun p hp => h3 p hp.1⟩
  · filter_upwards [h1.2.2 w hw, hU.car.2.2 w hw] with z a b using ⟨a, b⟩
  · intro w₁ w₂ c₁ c₂ g₁ g₂ a b
    exact h2 w₁ w₂ c₁ c₂ g₁ g₂ a.1 b.1

/-- **Two samples go on together.** -/
theorem localGo {k : ℝ} (hk : ordinary k) : ∃ E, FullL k E ∧
    (∀ w X g, (w, (X, g)) ∈ E → Reg w X ∧ 0 < X.life) ∧ ∀ w v X Y g h, (w, (X, g)) ∈ E → (v, (Y, h)) ∈ E → ∀ Φ a W J, Match k w v g h Φ a W J →
  ((0 : ℝ) ∈ J → Φ 0 = 0 → openingWord w = openingWord v → ∃ o ∈ Ioo (0 : ℝ) 1, ∃ σ, σ 0 = 0 ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc 0 o)) ∧
  ∀ o ∈ Ioo (0 : ℝ) 1, ∀ o₁ ∈ Ioo (0 : ℝ) o, ∀ σ, Fol Φ (W ∪ Complex.ofReal '' J) X Y σ (Icc o₁ o) →
    ∃ o₂ ∈ Ioo o 1, ∃ σ', EqOn σ' σ (Icc o₁ o) ∧ Fol Φ (W ∪ Complex.ofReal '' J) X Y σ' (Icc o₁ o₂) := by
  obtain ⟨C, U, hCU, hU, hC, hR, hrd⟩ := exists_both hk
  obtain ⟨E, hE, hS⟩ := exists_smp hk hC
  refine ⟨E, hE, fun w X g h => ⟨(hS _ _ _ h).base.reg, (hS _ _ _ h).base.life⟩, fun w v X Y g h hp hq Φ α W J M => ?_⟩
  have hX := hS _ _ _ hp
  have hY := hS _ _ _ hq
  refine ⟨fun h0 h00 ho => start_go hR hX hY M h0 h00 ho, fun o ho o₁ ho₁ σ hF => ?_⟩
  have rX := hX.base.reg
  have rY := hY.base.reg
  obtain ⟨τ, A, hr⟩ := N62_8Fin.stage_clock rX hX.base.life 0
  obtain ⟨τ', A', hr'⟩ := N62_8Fin.stage_clock rY hY.base.life 0
  obtain ⟨μ, a, R, hμ⟩ := exists_runs rX rY M.cont M.inj A A' hr hr' ho ho₁ hF
  refine glue rX rY M.cont M.inj A A' hr hr' ho ho₁ hF ?_
  rw [← hμ]
  rcases (R.run _ ⟨R.lt.le, le_rfl⟩).1 with h1 | ⟨x, hx, h1⟩
  · exact inner_go hR hrd hX hY R M.opn subset_union_left M.up M.diff (M.inj.mono subset_union_left) M.maps M.lift M.fld h1
  · exact contact_go hU hCU M hX hY R h1.symm hx

end Go

end CriticalFK.P225

import CriticalFK.P1980
import CriticalFK.P2119Law

/-! P2154. `P1980.Gap1_of` with a prescribed direction of the marked loop: the coin is independent of the ring word and of the two tapes (`P2119.coin_law`). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2154
open I01 S03 S08 S48 P656 P659 P1893 P1980
open P1302 (callers)
open P1596 (wordRuns codeSet)

variable {c : FiniteChartCode} {B : Blueprint} {W : Views}

theorem found_coin (H : Legal c B W) (hw : centralWindow B.runs.length B.runs.sum) (σ : Bool) :
    ∃ y D, Found c B W y D ∧ physicalDirection y.2.1 y.2.2 = σ := by
  choose Q U h1 h2 h3 h4 h5 using fun s => side_box H s
  obtain ⟨w₀, hw₀⟩ := word_of_runs B.runs
  have hP : (0 : ℝ) < 2 := two_pos
  let F : Bool → Set FanInput := fun s => {Q s} ×ˢ U s
  have hF : ∀ s, MeasurableSet (F s) := fun s => (measurableSet_singleton _).prod (h2 s)
  have hprob : IsProbabilityMeasure seedsLaw := seeds_probability
  have hfan : ∀ s, fanLaw (if s then B.runs.sum else B.runs.length) (F s) ≠ 0 := fun s => by
    change ((P480.crit _).prod seedsLaw) ({Q s} ×ˢ U s) ≠ 0
    rw [Measure.prod_prod]
    exact mul_ne_zero (P480.crit_pos (h1 s)) (h3 s)
  have hG := P2119.codes_measurable
  have hE := P1596.codeSet_measurable (k := B.runs.length) (l := B.runs.sum) (r := wordRuns w₀) hF
  have hT := P2119.coin_law hP
  let T : Set (P191.CutCode × (Bool × (Bool → Seeds))) := {q | (q.1, q.2.2) ∈ codeSet B.runs.length B.runs.sum (wordRuns w₀) F ∧ q.2.1 = σ}
  have hTm : MeasurableSet T := by
    refine MeasurableSet.inter ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hE) ?_
    exact (measurable_fst.comp measurable_snd) (measurableSet_singleton σ)
  have hpb : IsProbabilityMeasure fairBit := fairBit_probability
  have hpm : IsProbabilityMeasure (mixedCode 2) := mixedCode_probability P505.ring_law hP
  have m0 : ((mixedCode 2).prod (fairBit.prod (Measure.pi fun _ : Bool => seedsLaw))) T =
      ((mixedCode 2).prod (Measure.pi fun _ : Bool => seedsLaw)) (codeSet B.runs.length B.runs.sum (wordRuns w₀) F) * 2⁻¹ := by
    rw [Measure.prod_apply hTm, Measure.prod_apply hE, ← lintegral_mul_const _ (measurable_measure_prodMk_left hE)]
    refine lintegral_congr fun q => ?_
    have : Prod.mk q ⁻¹' T = {σ} ×ˢ (Prod.mk q ⁻¹' codeSet B.runs.length B.runs.sum (wordRuns w₀) F) := by
      ext z; simp only [T, mem_preimage, mem_ofPred_eq, mem_prod, mem_singleton_iff]; tauto
    rw [this, Measure.prod_prod, mul_comm]
    congr 1
    cases σ <;> simp [fairBit]
  have hm := Measure.map_apply (μ := pairLaw 2) hG hTm
  rw [hT, m0, P1920.code_mass_eq hP H.ring w₀ hF, ite_eq_left hw] at hm
  have hne : pairLaw 2 ((fun y => (readCode y, (physicalDirection y.2.1 y.2.2, P1920.tapes P505.ring_law y))) ⁻¹' T) ≠ 0 := by
    rw [← hm]
    refine mul_ne_zero ?_ (by simp)
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (codeIntensity_finite P505.ring_law hP).ne)
      (mul_ne_zero (ring_ne hP (by rw [hw₀]; exact H.ring)) (mul_ne_zero (hfan false) (hfan true)))
  obtain ⟨y, hy, hb, ha, hs⟩ : ∃ y, y ∈ (fun y => (readCode y, (physicalDirection y.2.1 y.2.2, P1920.tapes P505.ring_law y))) ⁻¹' T ∧
      (y.2.2.2 = false ∧ P1920.Aimed c y ∧ ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) := by
    by_contra hno
    exact hne (measure_mono_null (fun y hy hg => hno ⟨y, hy, hg⟩) (ae_iff.1 (P1920.good_ae c hP)))
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, hσ⟩ := hy
  dsimp only at g1 g2 g3
  obtain ⟨k1, k2⟩ := P1596.central_runs P505.ring_law y hb
  obtain ⟨D, hD, hg, hc⟩ := P1920.tapes_match P505.ring_law y hb
  have hQ : ∀ s, codeDisk (readCode y) s = Q s := fun s => (g3 s).1
  refine ⟨y, D, ⟨hb, ha, hs, k1.trans (g2.trans hw₀), ?_, hD, ?_, fun s => (hg s).2.1, fun s => (hg s).2.2, fun s hr => ?_⟩, hσ⟩
  · exact congrArg Prod.fst (k2.symm.trans g1)
  · rw [(hg false).1, hQ, h1]; exact H.ring
  · obtain ⟨J, hJ, S, twist, hM, hr1, hb1⟩ := hc s (by rw [hQ]; exact h4 s hr)
    exact ⟨_, _, S, twist, J.interior, hM, hr1, hb1, P952.interior_injective J, cap_located (D := codeDisk (readCode y) s) (P1118.joined_exact hJ),
      h5 s _ (g3 s).2 hr _ (hQ s) J hJ⟩

/-- **Every legal prescribed chart is the chart of a map**, whose marked loop has the direction σ. -/
theorem build_coin (H : Legal c B W) (hsel : Selects c B) (hw : centralWindow B.runs.length B.runs.sum) (σ : Bool) :
    ∃ y : PalmSample, y.2.2.2 = false ∧ P1920.Aimed c y ∧ (∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) ∧ Plays c B W y ∧ physicalDirection y.2.1 y.2.2 = σ := by
  obtain ⟨y, D, F, hσ⟩ := found_coin H hw σ
  refine ⟨y, F.bit, F.aimed, F.seeds, ⟨F.runs, fun a ha => ?_⟩, hσ⟩
  obtain ⟨d, h1, -, h2, h3, n, -⟩ := F.linked H hsel _ a ha rfl
  refine ⟨d, h1, h3, h2, n.fresh, n.code, n.slots, fun ht => ?_⟩
  rw [P965.targetAt, h1, Option.map_some, Option.getD_some, n.target ht]

end CriticalFK.P2154

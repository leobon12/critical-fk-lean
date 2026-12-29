import CriticalFK.P1755Link
import CriticalFK.P1159Base
import CriticalFK.P1159Nice
import CriticalFK.P1159Law
import CriticalFK.P1311Supply
import CriticalFK.P1177Final

/-! P1755: every sequence of scales has a subsequence along which copies of the maps converge to good trees, with balanced rings.
So charts with a gap and charts which are not linked have vanishing mass. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1755
open I01 S03 S48 S08 P659 P1153 P1160

/-- The proof is the one of `P1159.free_exists`, with the balance of the rings in addition. -/
theorem free_base (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      Measurable (fun y => (p.limit y).tree) ∧ ∀ᵐ y ∂p.law, P1374.Base p y ∧ ∀ A, Good (val (p.limit y) A) := by
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, E, H, a1, a2, a3, a4, a5, a6⟩ := P660.placed (X := fun _ _ _ _ _ => True)
    (B := P1311.SlicedUpTo) h h0 (fun d ε hε => (h3 Ω Z T Φ h h0 d ε hε).mono fun k h => P660.CoupledUpTo.mono le_rfl (fun _ _ h => P660.fullWith_of h) h)
    P1311.sliced_mono (fun ε hε => P1311.sliced_likely CriticalFK.P1177.Gap6_of hε) hP hPl
  let e : Y → Bool → S08.SphereClosureMap := fun y side => P660.shutOf (E y side)
  let R : P661.Raw Z Y := ⟨law, P ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (P1376.typical_ae h)
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hPl.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, typ] with y ⟨b1, _, b2, b3, _⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2.pair s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  refine ⟨s, hs, Y, i5, R.data Φ, rfl, a1, a2, P661.tree_measurable hN, ?_⟩
  filter_upwards [hc, P661.tree_version hN, typ, a6] with y h1 h2 h3 ⟨b1, _, _, _, b4⟩
  have hnode : ∀ A, Tendsto (fun j => finitePrimary ((R.data Φ).finite j y) ((R.data Φ).scale j) (pairAreaUnit ((R.data Φ).scale j)) A)
      atTop (𝓝 (((R.data Φ).limit y).tree A)) := fun A => by
    change Tendsto _ atTop (𝓝 (R.tree Φ y A))
    rw [h2 A]
    exact h1 A
  have hnice : ∀ A, P1159.Nice (val ((R.data Φ).limit y) A) := fun A => by
    have e0 : ((R.data Φ).limit y).perimeter [] = (R.q y).2.1 := by
      rw [perimeter_start]
      change P1311.start (R.tree Φ y []) = _
      rw [h2]
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start]
      change (R.q y).2.1 * Φ.size ((R.q y).2.2 false) [] * S07.perimeter (Φ.path ((R.q y).2.2 false) []) 0 = _
      rw [(h3.pair false).1.one]
      change (R.q y).2.1 * 1 * 1 = _
      ring
    have e1 : ((R.data Φ).limit y).tree A = R.node Φ A y := h2 A
    unfold val
    rw [e0, e1]
    exact P1159.fan_nice h3 b1 _ _ _ _
  have hring : RingBalance (R.data Φ) y := (P1311.slice_balance_of (p := R.data Φ) hsl b4.2.1).ring
  have hB := (P1159.SeqBase_of (R.data Φ).scale (fun j => (R.data Φ).finite j y) ((R.data Φ).limit y).tree (fun j => (R.data Φ).placement y j)
    (P1159.treeGood_of hnice) ⟨hsl, hnode, fun a ε hε => hring a ε hε⟩).1
  exact ⟨⟨hB.scale, hB.node, hB.ring, hB.life, hB.len, hB.blue, hB.req, hB.free⟩, fun A => (hnice A).good⟩

/-- Realized charts with a gap or with loose marks. -/
def Loose (c : FiniteChartCode) (P : ℝ) : Set (PalmSample × MosaicMarks) :=
  {z | c.Realized z.1 P z.2 ∧ ¬ (P1300.Linked (mosaicRequests c.key.requests) ∧ P1300.NoGap (finiteMosaicPieces z.1 P c.key.requests z.2))}

theorem loose_measurable (c : FiniteChartCode) (P : ℝ) : MeasurableSet (Loose c P) :=
  measurableSet_setOfPred.2 ((P1115.realized_measurable c P).and (measurable_const.and (P1300.noGap_measurable c P)).not)

/-- **Loose charts are rare.** -/
theorem loose_rare (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ)
    (hP : ∀ j, 0 < P j) (hPl : Tendsto P atTop atTop) :
    Tendsto (fun j => ((pairLaw (P j)).prod mosaicMarkLaw) {z | boundedChartMarks c bound z.2 ∧ z ∈ Loose c (P j)}) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨s, hs, Y, _, p, e0, pp, hf, mt, hae⟩ := free_base h1 h3 (P ∘ ns) (fun j => hP _) (hPl.comp hns)
  refine ⟨s, ?_⟩
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hB : MeasurableSet {z : Y × MosaicMarks | boundedChartMarks c bound z.2} :=
    measurableSet_setOfPred.2 ((P1115.bounded_measurable c bound).comp measurable_snd)
  have hB' : MeasurableSet {z : PalmSample × MosaicMarks | boundedChartMarks c bound z.2} :=
    measurableSet_setOfPred.2 ((P1115.bounded_measurable c bound).comp measurable_snd)
  set μ := (p.law.prod mosaicMarkLaw).restrict {z | boundedChartMarks c bound z.2} with hμ
  have hfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.restrict_apply_univ]
    have : {z : Y × MosaicMarks | boundedChartMarks c bound z.2} = univ ×ˢ {m | boundedChartMarks c bound m} := by ext; simp
    rw [this, Measure.prod_prod, measure_univ, one_mul]
    exact P1302.boundedMarks_finite c bound
  have hφ : ∀ j, Measurable (Prod.map (p.finite j) id : Y × MosaicMarks → PalmSample × MosaicMarks) :=
    fun j => (hf j).1.prodMap measurable_id
  set S : ℕ → Set (Y × MosaicMarks) := fun j => Prod.map (p.finite j) id ⁻¹' Loose c (p.scale j) with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j => hφ j (loose_measurable c _)
  have hae' : ∀ᵐ z ∂μ, ∃ _ : ℕ, ∀ᶠ j in atTop, z ∉ S j := by
    refine ae_restrict_of_ae ?_
    filter_upwards [quiet_ae mt (hae.mono fun ω h => h.2), Measure.quasiMeasurePreserving_fst.ae hae,
      Measure.quasiMeasurePreserving_snd.ae P1341.marks_apart] with z z1 z2 z3
    refine ⟨0, ?_⟩
    filter_upwards [noGap_ev z2.1 z2.2 z1 c, linked_ev z2.1 z2.2 z1 z3 c] with j q1 q2 q3
    exact q3.2 ⟨q2 q3.1, q1 q3.1⟩
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨-, hK⟩ := P1302.uniform_of_ae μ (fun _ => S) (fun _ => hSm) (fun _ _ => subset_rfl) hae' hε
  filter_upwards [hK] with j hj
  refine le_trans (le_of_eq ?_) hj
  have e1 : P (ns (s j)) = p.scale j := by rw [e0]; rfl
  have e2 : (pairLaw (p.scale j)).prod mosaicMarkLaw = (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) := by
    rw [← (hf j).2]
    conv_lhs => rw [← Measure.map_id (μ := mosaicMarkLaw)]
    exact Measure.map_prod_map _ _ (hf j).1 measurable_id
  have hset : {z : PalmSample × MosaicMarks | boundedChartMarks c bound z.2 ∧ z ∈ Loose c (p.scale j)} =
      {z | boundedChartMarks c bound z.2} ∩ Loose c (p.scale j) := rfl
  rw [e1, e2, hset, Measure.map_apply (hφ j) (hB'.inter (loose_measurable c _)), hμ, Measure.restrict_apply (hSm j), inter_comm]
  rfl

end CriticalFK.P1755
#print axioms CriticalFK.P1755.free_base
#print axioms CriticalFK.P1755.loose_rare

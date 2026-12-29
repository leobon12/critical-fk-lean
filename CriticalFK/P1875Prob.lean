import CriticalFK.P1875Fields
import CriticalFK.P1875Cond
import CriticalFK.P1466Marginal

/-! P1875: walls of zoomed fields, and the Borel sets of reads of the small place with their probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567 P1465

variable {Ω : Type} [MeasurableSpace Ω]

theorem aux_ae (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {p : S10.AuxiliaryField → Prop} (h : ∀ᵐ J ∂S10.auxiliaryLaw, p J) : ∀ᵐ ω ∂ordinaryFieldLaw x, p (ordinaryFields x ω).2 := by
  have h1 := (P1466.auxiliary_ac hC hU hx).ae_le h
  exact ae_of_ae_map (P545.ordinaryFields_measurable hx).aemeasurable (ae_of_ae_map measurable_snd.aemeasurable h1)

/-- Enclosure in the zoomed fields, read locally. -/
theorem zoom_walls (hW : P705.WallsLocal) (hC : S02.CLE4SphereLaw) (hU : S10.U6_1b) {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {K : Set ℂ} {A : Set (S10.LocalAuxiliaryField big)}
    (hA : ∀ᵐ J ∂S10.auxiliaryLaw, ∀ h : PlaneField, P705.Enclosed K big (h, J) ↔ S10.localField big J ∈ A) (z : ℂ) {a : ℂ} (ha : a ≠ 0)
    (τ : ℝ) : ∀ᵐ ω ∂ordinaryFieldLaw x, P705.Enclosed K big (zoomFields z a τ (ordinaryFields x ω)) ↔
      (S16.localFields big (zoomFields z a τ (ordinaryFields x ω))).2 ∈ A := by
  obtain ⟨h1, h2⟩ := hW.1 z a ha
  rw [← h2] at hA
  filter_upwards [aux_ae hC hU hx (ae_of_ae_map h1.aemeasurable hA)] with ω hω
  exact hω _

/-- Borel sets of reads of the small place, one for each bin, with a good datum on them and enough mass inside a wall. -/
theorem exists_sets [StandardBorelSpace Ω] {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) (x : OrdinaryExtractions Ω)
    [IsProbabilityMeasure (ordinaryFieldLaw x.val)] {r : CapShape} (hr : r.Geometry) (hr1 : r.scale = 1) {C : Fin r.bins → Set ℂ}
    (hC : ∀ k, IsCompact (C k) ∧ C k ⊆ r.V k) (c₁ : ℝ≥0) (a A' e : ℝ) {t p' : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (l : ℤ)
    {E : Set (S15.LocalPair near × PassageProfiles)} (hE : ∀ y ∈ E, ∃ v, Good ξ D r C (net r) c₁ a A' e 1 y.1.1 y.2.2 v)
    (hp : ENNReal.ofReal p' ≤ ordinaryFieldLaw x.val (H20.smallRead x.val ξ.val l t ⁻¹' E ∩ ordinaryFields x.val ⁻¹' H20.smallPlaceWall t))
    {A : Set (S10.LocalAuxiliaryField big)} (hA : ∀ᵐ ω ∂ordinaryFieldLaw x.val,
      P705.Enclosed (Metric.closedBall 10 (5 * t)) big (ordinaryFields x.val ω) ↔ (S16.localFields big (ordinaryFields x.val ω)).2 ∈ A) :
    ∃ S : Fin r.bins → Set (S15.LocalPair big × PassageProfiles), (∀ k, MeasurableSet (S k)) ∧
      (∀ k, ∀ y ∈ S k, ∃ v, v.1 = k ∧ Good ξ D r C (net r) c₁ a A' e t y.1.1 y.2.2 v) ∧
      ENNReal.ofReal p' ≤ ordinaryFieldLaw x.val (hits (ordinaryFields x.val) (S16.localFields big)
        (fun ω => P705.readTests (Metric.closedBall 10 (5 * t)) (ordinaryProfiles x.val ξ.val l ω.1)) Prod.snd A (⋃ k, S k)) := by
  have hx := x.2.1
  have := P589.localPair_standardBorel big
  have hread := tinyRead_measurable hx ξ.val l t
  have hG : MeasurableSet {q : (S15.LocalPair big × PassageProfiles) × Datum r.bins |
      Good ξ D r C (net r) c₁ a A' e t q.1.1.1 q.1.2.2 q.2} :=
    good_measurable hD (fun k => (hC k).1) (net_countable r) c₁ a A' e t
      (fun i => plc_le hr hr1 ht ht1 (by norm_num) i) (f := fun q : (S15.LocalPair big × PassageProfiles) × Datum r.bins => q.1.1.1)
      measurable_fst.fst.fst measurable_fst.snd.snd measurable_snd
  let ν : Measure (S15.LocalPair big × PassageProfiles) := (ordinaryFieldLaw x.val).map (tinyRead x.val ξ.val l t)
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  obtain ⟨G, hGm, hsel⟩ := exists_pick (Z := S15.LocalPair big × PassageProfiles)
    (P := fun z v => Good ξ D r C (net r) c₁ a A' e t z.1.1 z.2.2 v) hr.1.1 ν hG
  refine ⟨fun k => {y | Good ξ D r C (net r) c₁ a A' e t y.1.1 y.2.2 (G y) ∧ (G y).1 = k},
    fun k => (hG.preimage (measurable_id.prodMk hGm)).inter (hGm.fst (measurableSet_singleton k)), fun k y hy => ⟨G y, hy.2, hy.1⟩, ?_⟩
  refine hp.trans (measure_mono_ae ?_)
  filter_upwards [ae_of_ae_map hread.aemeasurable hsel, field_ae hx (small_ld hD hx hr hr1 ht ht1), hA] with ω h1 h2 h3 ⟨hω, wall, side, hw⟩
  obtain ⟨v, hv⟩ := hE _ hω
  exact ⟨h3.1 ⟨wall, side, hw⟩, mem_iUnion.2 ⟨_, h1 ⟨v, tiny_of_small hr hr1 hC ht ht1 h2 hv⟩, rfl⟩⟩

end CriticalFK.P1875

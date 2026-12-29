import CriticalFK.P548Metric
import CriticalFK.P548Fine
import CriticalFK.P526State
import CriticalFK.P02Weyl
import CriticalFK.P364Factor
import CriticalFK.I01StatementsMetric

/-! P548: from a rigid ordinary extraction to the readings of its profiles, and from the readings of the profiles of the
maps of area one to rigidity in a chart. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

theorem ordinaryChart_subset {q : WalkChart} (hq : OrdinaryChart q) : (q.1 : Set ℂ) ⊆ prototypeChart.1 := by
  have e : (S01.sampledPlaneWindow : Set ℂ) = ({0, 1} : Set ℂ)ᶜ := by
    change interior _ = _
    exact (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq
  intro z hz
  change z ∈ (S01.sampledPlaneWindow : Set ℂ)
  rw [e]
  rintro (h | h)
  · exact hq.2 0 ⟨z, subset_closure hz, by rw [h]; rfl⟩
  · exact hq.2 1 ⟨z, subset_closure hz, by rw [mem_singleton_iff.1 h]; rfl⟩

/-- The readings of the ordinary maps in every chart away from the marks. -/
theorem ordinary_reads (h9 : S01.P2_9) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type}
    [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {c : ℝ≥0} (hc : 0 < c)
    (h : (x.comparison ξ D).Rigid c) {q : WalkChart} (hq : OrdinaryChart q) :
    ∀ᵐ ω ∂x.law, Reads q.1 c (S02.localMetric ξ D q.1 (restrictField q.1 (x.field ω)))
      (prof (ordinaryStages x ω) (fun j => x.unit j * S18.weight ξ.val 0)) := by
  have hO := ordinaryChart_subset hq
  filter_upwards [(h 0).2.2 x.law rfl, ordinary_metric h9 hD hx hO, ordinary_fine hx] with ω h1 h2 h3
  have hT : ∀ j, 0 < x.unit j * S18.weight ξ.val 0 := fun j =>
    mul_pos (hx.2.2.1 j) (by unfold S18.weight; positivity)
  have hU : S17.UpperAt (det (ordinaryStages x ω) (fun j => x.unit j * S18.weight ξ.val 0) prototypeChart)
      (x.metric ξ D ω) c () := h1.1
  have hL : S17.LowerAt (det (ordinaryStages x ω) (fun j => x.unit j * S18.weight ξ.val 0) prototypeChart)
      (x.metric ξ D ω) c () := h1.2
  exact reads_of_rigid hT h3 h2.1 hc hU hL hO hq.1 h2.2

theorem det_walkLaws (s : Stages) (T : ℕ → ℝ) (q : WalkChart) : (det s T q).WalkLaws := by
  intro ω j w hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := (detIn_ordered s T q univ).1 ω j w ⟨hw, fun _ _ => trivial⟩
  exact ⟨h1, h2, fun a b hab hb => ⟨(h3 a b hab hb).1.1, (h3 a b hab hb).2⟩, h4.1, h5, h6, h7, h8⟩

/-- A comparison which holds from both sides with one factor determines both optima. -/
theorem rigidAt_of_ae {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type} [Nonempty O] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : S17.PassageData Ω O W} {d : Ω → P02.Distance O} {c : ℝ≥0} (hE : E.WalkLaws)
    (hd : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (d ω))
    (h : ∀ᵐ ω ∂μ, S17.UpperAt E (d ω) c ω ∧ S17.LowerAt E (d ω) c ω) : S18.RigidAt {μ} E d c := by
  refine ⟨le_antisymm (sInf_le ⟨c, rfl, ?_⟩) (le_sInf ?_), le_antisymm (sSup_le ?_) (le_sSup ⟨c, rfl, ?_⟩), ?_⟩
  · rintro ν rfl; exact h.mono fun _ h => h.1
  · rintro _ ⟨a, rfl, ha⟩
    obtain ⟨ω, h1, h2, h3⟩ := (hd.and (h.and (ha μ rfl))).exists
    exact_mod_cast P364.factor_le hE h1 h2.2 h3
  · rintro _ ⟨a, rfl, ha⟩
    obtain ⟨ω, h1, h2, h3⟩ := (hd.and (h.and (ha μ rfl))).exists
    exact_mod_cast P364.factor_le hE h1 h3 h2.1
  · rintro ν rfl; exact h.mono fun _ h => h.2
  · rintro ν rfl; exact h

/-- Readings of the maps of area one give rigidity in the chart. -/
theorem spatial_rigid (h9 : S01.P2_9) (hP : P8_5) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] {x : SpatialData Ω} (hx : IsCommonExtraction x) {c : ℝ≥0} {q : WalkChart}
    (hq : OrdinaryChart q)
    (h : ∀ᵐ ω ∂x.law, Reads q.1 c (S02.localMetric ξ D q.1 (restrictField q.1 (ST2.localField 2 (x.state ω).1)))
      (prof (spatialStages x ω) (b ∘ x.index))) :
    let z := localComparison x q ξ D
    S18.RigidAt (z.laws 0) (z.passage 0) (z.metric 0) c := by
  have hO : q.1 ≤ S01.sampledPlaneWindow := ordinaryChart_subset hq
  have hw : ∀ j, (b ∘ x.index) j * S18.weight ξ.val 0 = (b ∘ x.index) j := fun j => by
    rw [S18.weight_zero, mul_one]
  have : IsProbabilityMeasure x.law := hx.1.2.1
  have : Nonempty q.1 := ⟨q.2⟩
  have hM := (P02.L2_10_of.2 ξ D hD).1
  have hac := P46.sampledPlane_locallyAC P02.L2_10_of h9
  have hm : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      P02.IsLocalLengthMetric (S02.localMetric ξ D q.1 (restrictField q.1 (ST2.localField 2 s.1))) := by
    have h1 := hM.local_length _ _ _ (P02.locallyAC_restrict _ _ hac hO)
    simpa only [P02.restrictField_restrict hO le_top] using h1
  refine rigidAt_of_ae (μ := x.law) (fun ω j w hw => det_walkLaws (spatialStages x ω) (b ∘ x.index) q () j w hw)
    (P526.state_ae x hx hm) ?_
  filter_upwards [h, spatial_fine hP hx] with ω h1 h2
  have h3 := rigid_of_reads (T := b ∘ x.index) (fun j => b_pos _) h2 h1
  change S17.UpperAt (det (spatialStages x ω) (fun j => (b ∘ x.index) j * S18.weight ξ.val 0) q) _ c () ∧
    S17.LowerAt (det (spatialStages x ω) (fun j => (b ∘ x.index) j * S18.weight ξ.val 0) q) _ c ()
  rw [show (fun j => (b ∘ x.index) j * S18.weight ξ.val 0) = b ∘ x.index from funext hw]
  exact h3

end CriticalFK.P548

import CriticalFK.P1316Kernel
import CriticalFK.P1211Value
import CriticalFK.P1210
import CriticalFK.P1155

/-! P1316: fresh directions from the three records, and conditioning on a base event. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib
open scoped Classical ENNReal
namespace CriticalFK.P1316
open S10 P801 P1065 P1180 P1208

theorem fresh_of_zero {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {K g : Ω → PlaneField} {W : Ω → Window} {E : Set Ω}
    (hE : MeasurableSet E)
    (hc : ∀ φ : PlaneTest, ∫ ω in E, cis (K ω φ) ∂P =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points (W ω)) φ φ) ∂P)
    {θ : Dir} (hz : ∀ᵐ ω ∂P, ω ∈ E → ZBAdmissible (W ω) ∧
      tsupport θ.1 ⊆ points (W ω) ∧ g ω (lap θ) = 0) :
    Fresh P K θ (E.indicator fun _ => 1) := by
  intro t χ
  have key : ∀ φ : PlaneTest,
      ∫ ω, E.indicator (fun _ => (1 : ℂ)) ω * cis (K ω φ) ∂P =
        ∫ ω in E, charGaussian (g ω φ) (greenCov (points (W ω)) φ φ) ∂P := fun φ => by
    rw [← hc φ, ← integral_indicator hE]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ E <;> simp [hω]
  rw [key, key, ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_iff' hE).2 ?_)
  filter_upwards [hz] with ω hω hEω
  obtain ⟨ha, hs, hzero⟩ := hω hEω
  have hm : g ω (χ + t • lap θ) = g ω χ := by
    rw [map_add, map_smul, hzero, smul_zero, add_zero]
  show charGaussian (g ω (χ + t • lap θ)) _ = _
  rw [hm, green_add_lap ha hs]
  exact charGaussian_shift _ _ _ _ _

theorem harmonic_lap {W : Window} {v : ℂ → ℝ} (hv : Harmonic (points W) v)
    {θ : Dir} (hs : tsupport θ.1 ⊆ points W) : ∫ z, v z * lap θ z = 0 := by
  let u : Test W := ⟨θ.1, θ.2.1, θ.2.2.1, hs⟩
  have he : (lap θ : ℂ → ℝ) = N37_4Fin.lapT W u := lap_zsT u
  rw [he]
  exact P1155.lap_harm hv u

theorem base_admissible {d : Overlap} {P : Measure d.Ω} (H : IsBase d P) :
    ∀ᵐ ω ∂P, ZBAdmissible (d.U ω) :=
  H.valid.mono fun _ h => P206.side_admissible (h.1.1 _ h.2).1 d.side

theorem child_le_base {d : Overlap} {P : Measure d.Ω} (H : IsBase d P) :
    ∀ᵐ ω ∂P, d.childOpen ω ≤ d.U ω := by
  filter_upwards [H.layer] with ω h
  rw [h.1]
  exact P1210.childWindow_le _ _ _

theorem base_fresh {d : Overlap} {P : Measure d.Ω} (H : IsBase d P)
    {θ : Dir} {E : Set d.Ω} (hE : MeasurableSet[d.base] E)
    (hs : ∀ ω ∈ E, tsupport θ.1 ⊆ points (d.U ω)) :
    Fresh (mΩ := d.mΩ) P d.K θ (E.indicator fun _ => 1) := by
  let : MeasurableSpace d.Ω := d.mΩ
  have := H.probability
  refine fresh_of_record (c := fun ω => (d.wall ω).datum d.side)
    (H.full_base.le _ hE) (fun φ => H.full_base.cond E hE φ) ?_
  filter_upwards [base_admissible H, H.mean] with ω ha hm hω
  exact ⟨ha, hs ω hω, fun φ hφ => (hm φ hφ).1⟩

theorem child_fresh {d : Overlap} {P : Measure d.Ω} (H : IsBase d P)
    {θ : Dir} {E : Set d.Ω} (hE : MeasurableSet[d.child] E)
    (hs : ∀ ω ∈ E, tsupport θ.1 ⊆ points (d.childOpen ω)) :
    Fresh (mΩ := d.mΩ) P d.K θ (E.indicator fun _ => 1) := by
  let : MeasurableSpace d.Ω := d.mΩ
  have := H.probability
  refine fresh_of_zero (H.full_child.le _ hE) (fun φ => H.full_child.cond E hE φ) ?_
  filter_upwards [base_admissible H, child_le_base H, H.valid, H.layer, H.mean]
    with ω ha hl hv hL hm hω
  have hθ := hs ω hω
  refine ⟨N26_1Fin.adm_mono ha hl, hθ, ?_⟩
  rw [(hm (lap θ) ((tsupport_lap_sub hθ).trans hl)).2]
  refine harmonic_lap ?_ hθ
  rw [hL.1]
  exact P1211.value_harmonic hv.1 hv.2

theorem meeting_fresh {d : Overlap} {P : Measure d.Ω} {ℛ : MeasurableSpace d.Ω}
    {g : d.Ω → PlaneField} {v : d.Ω → ℂ → ℝ} (H : IsMeeting d P ℛ g v)
    {θ : Dir} {E : Set d.Ω} (hE : MeasurableSet[ℛ] E) (hG : E ⊆ d.G)
    (hs : ∀ ω ∈ E, tsupport θ.1 ⊆ points (d.U ω ⊓ d.V ω)) :
    Fresh (mΩ := d.mΩ) P d.K θ (E.indicator fun _ => 1) := by
  let : MeasurableSpace d.Ω := d.mΩ
  have := H.isBase.probability
  refine fresh_of_zero (mΩ := d.mΩ) (H.full.le _ hE)
    (fun φ => H.full.cond E hE hG φ) ?_
  filter_upwards [base_admissible H.isBase, H.mean] with ω ha hm hω
  have hθ := hs ω hω
  refine ⟨N26_1Fin.adm_mono ha inf_le_left, hθ, ?_⟩
  rw [(hm (hG hω)).2 (lap θ) (tsupport_lap_sub hθ)]
  exact harmonic_lap (hm (hG hω)).1 hθ

theorem ci_cond {Ω : Type} {J A B : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hJ : J ≤ mΩ) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (h : CondIndepEv J A B P) {D : Set Ω} (hD : MeasurableSet[J] D) :
    CondIndepEv J A B (ProbabilityTheory.cond P D) := by
  intro E F hE hF
  have hi : ∀ {S : Set Ω}, MeasurableSet S → Integrable (S.indicator fun _ => (1 : ℝ)) P :=
    fun hS => (integrable_const 1).indicator hS
  filter_upwards [(cond_ac D).ae_le (h E F hE hF),
    condExp_cond hJ hD (hi ((hA _ hE).inter (hB _ hF))),
    condExp_cond hJ hD (hi (hA _ hE)), condExp_cond hJ hD (hi (hB _ hF))]
    with ω h1 h2 h3 h4
  rw [← h2, h1, Pi.mul_apply, Pi.mul_apply, h3, h4]

end CriticalFK.P1316

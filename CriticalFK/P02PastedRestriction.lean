import CriticalFK.P02PastedRule
import CriticalFK.P02GermRestriction

/-! Deterministic restriction on the event of a certified disk basis. This
event controls all windows at once, including disconnected windows. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P02

variable {R : MetricRule} {C : PatchTests} (hC : PatchCertificates R C)

theorem pastedRule_chart_germ {U : Window} {η : Fld U}
    (hc : HasCertifiedCover C U η) {r : RationalDisk} (hr : ActiveDisk C η r)
    (x : diskWindow r) :
    ∃ N : Set (diskWindow r), IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, ∀ z ∈ N,
      pastedRule hC U η
        (⟨y, hr.2.1 (Metric.ball_subset_closedBall y.2)⟩,
         ⟨z, hr.2.1 (Metric.ball_subset_closedBall z.2)⟩) =
      R (diskWindow r) (restrictField (diskWindow r) η) (y, z) := by
  obtain ⟨N, hN, hx, he⟩ := (certifiedAtlas hC U η).locally_eq
    (chainDistance (certifiedRule R C) η) (certified_chain_potentials hC U η)
    (certified_chain_le_chart hC U η) ⟨r, hr⟩ x
  refine ⟨N, hN, hx, fun y hy z hz => ?_⟩
  rw [pastedRule_of_cover hC hc]
  exact he y hy z hz

theorem activeDisk_of_restrict {V U : Window} (hVU : V ≤ U) (η : Fld U)
    {r : RationalDisk} (hr : ActiveDisk C (restrictField V η) r) : ActiveDisk C η r := by
  refine ⟨hr.1, hr.2.1.trans hVU, ?_⟩
  simpa only [restrictField_restrict
    (show diskWindow r ≤ V from Metric.ball_subset_closedBall.trans hr.2.1) hVU]
    using hr.2.2

theorem pastedRule_restriction_germs {V U : Window} (hVU : V ≤ U) (η : Fld U)
    (hU : HasCertifiedCover C U η) (hV : HasCertifiedCover C V (restrictField V η))
    (x : V) : ∃ N ∈ 𝓝 x, ∀ y ∈ N, ∀ z ∈ N,
      pastedRule hC U η (⟨y, hVU y.2⟩, ⟨z, hVU z.2⟩) =
      pastedRule hC V (restrictField V η) (y, z) := by
  obtain ⟨r, hr, hx⟩ := hV x
  obtain ⟨N, hn, hxN, heN⟩ := pastedRule_chart_germ hC hU
    (activeDisk_of_restrict hVU η hr) ⟨x, hx⟩
  obtain ⟨L, hl, hxL, heL⟩ := pastedRule_chart_germ hC hV hr ⟨x, hx⟩
  let O : Set V := Subtype.val ⁻¹' (Subtype.val '' (N ∩ L) : Set ℂ)
  have ho : IsOpen O := ((diskWindow r).isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
    (hn.inter hl)).preimage continuous_subtype_val
  refine ⟨O, ho.mem_nhds ⟨⟨x, hx⟩, ⟨hxN, hxL⟩, rfl⟩, ?_⟩
  intro y hy z hz
  obtain ⟨y', hy', hyx⟩ := hy
  obtain ⟨z', hz', hzx⟩ := hz
  have eqU := heN y' hy'.1 z' hz'.1
  have eqV := heL y' hy'.2 z' hz'.2
  simp only [restrictField_restrict
    (show diskWindow r ≤ V from Metric.ball_subset_closedBall.trans hr.2.1) hVU] at eqV
  have ey : (⟨y', hr.2.1 (Metric.ball_subset_closedBall y'.2)⟩ : V) = y := Subtype.ext hyx
  have ez : (⟨z', hr.2.1 (Metric.ball_subset_closedBall z'.2)⟩ : V) = z := Subtype.ext hzx
  have eyU : (⟨y', hVU (hr.2.1 (Metric.ball_subset_closedBall y'.2))⟩ : U) =
      ⟨y, hVU y.2⟩ := Subtype.ext hyx
  have ezU : (⟨z', hVU (hr.2.1 (Metric.ball_subset_closedBall z'.2))⟩ : U) =
      ⟨z, hVU z.2⟩ := Subtype.ext hzx
  rw [ey, ez] at eqV
  rw [eyU, ezU] at eqU
  exact eqU.trans eqV.symm

theorem pastedRule_restriction {V U : Window} (hVU : V ≤ U) (η : Fld U)
    (hU : HasCertifiedCover C U η) (hV : HasCertifiedCover C V (restrictField V η))
    (x y : V) :
    internalDistance (pastedRule hC U η) {z | z.1 ∈ (V : Set ℂ)}
      ⟨x, hVU x.2⟩ ⟨y, hVU y.2⟩ = pastedRule hC V (restrictField V η) (x, y) :=
  internalDistance_eq_of_local hVU _ _ (pastedRule_geometry hC hU)
    (pastedRule_geometry hC hV) (pastedRule_restriction_germs hC hVU η hU hV) x y

theorem CertificateBasis.restrict {U : Window} {η : Fld U}
    (h : CertificateBasis (fun r => C (diskWindow r)) U η)
    {V : Window} (hVU : V ≤ U) :
    CertificateBasis (fun r => C (diskWindow r)) V (restrictField V η) := by
  intro W hWV x hx
  obtain ⟨r, hr, hxr, hc, ht⟩ := h W (hWV.trans hVU) x hx
  refine ⟨r, hr, hxr, hc, ?_⟩
  rwa [restrictField_restrict ((Metric.ball_subset_closedBall.trans hc).trans hWV) hVU]

theorem CertificateBasis.diskRestrictions {U : Window} {η : Fld U}
    (h : CertificateBasis (fun r => C (diskWindow r)) U η) :
    P46.DiskRestrictions (pastedRule hC) η (pastedRule hC U η) := by
  intro r hr hs x y
  exact (pastedRule_restriction hC (Metric.ball_subset_closedBall.trans hs) η
    h.self_cover (h.cover (Metric.ball_subset_closedBall.trans hs)) x y).symm

theorem pastedRule_simultaneous_pasting {U : Window} {η : Fld U}
    (h : CertificateBasis (fun r => C (diskWindow r)) U η)
    (V : Window) (hVU : V ≤ U) (x y : V) :
    pastedRule hC V (restrictField V η) (x, y) =
      chainDistance (pastedRule hC) (restrictField V η) x y := by
  rw [P46.chainDistance_eq_internal hVU (pastedRule hC) η (pastedRule hC U η)
    (pastedRule_geometry hC h.self_cover) (h.diskRestrictions hC)]
  exact (pastedRule_restriction hC hVU η h.self_cover (h.cover hVU) x y).symm

theorem ae_pastedRule_simultaneous_pasting {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Window) (h : Ω → Fld U)
    (hh : LocallyAC U P h) : ∀ᵐ ω ∂P, ∀ V : Window, V ≤ U → ∀ x y : V,
      pastedRule hC V (restrictField V (h ω)) (x, y) =
        chainDistance (pastedRule hC) (restrictField V (h ω)) x y := by
  filter_upwards [ae_certificateBasis hC.disks P U h hh] with ω hω V hVU x y
  exact pastedRule_simultaneous_pasting hC hω V hVU x y

end CriticalFK.P02

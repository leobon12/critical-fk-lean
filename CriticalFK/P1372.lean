import CriticalFK.P1317Plan
import CriticalFK.P1372Point

/-! P1372: **the other-side envelope** `P1317.Gap2`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1372
open S10 P801 P1018 P1065 P1246 P1209 P1317

variable {d : Overlap} {P : Measure d.Ω} {ℛ 𝒰 : MeasurableSpace d.Ω} {g g' : d.Ω → PlaneField}
  {v v' : d.Ω → ℂ → ℝ}

/-- Success, and the other side is bounded in the chart. -/
def good (d : Overlap) (k m : ℕ) : Set d.Ω :=
  d.G ∩ {ω | sid (rationalPoint k) (d.other ω) d.oside ≤ dsk m}

/-- The difference of the two recorded means. -/
def gapv (g g' : d.Ω → PlaneField) (p : d.Ω × ℂ) : ℝ :=
  P1187.value (g' p.1) p.2 - P1187.value (g p.1) p.2

theorem two (hm : IsMeeting d P ℛ g v) (hu : IsUnion d P ℛ 𝒰 g' v') (k m : ℕ) :
    @Two d.Ω k m ℛ 𝒰 d.mΩ P d.other d.oside (good d k m) (fun ω => d.U ω ⊓ d.V ω)
      (fun ω => d.childOpen ω ⊓ d.V ω) (fun φ ω => d.K ω φ) (fun φ ω => g' ω φ)
      (fun φ ω => g ω φ) v' v (gapv g g') := by
  have e := fun φ : PlaneTest => LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have hU : 𝒰 ≤ d.mΩ := @FullRecordOn.le _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hgm : Measurable[𝒰] g' := @FullRecordOn.gm _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hom : Measurable[𝒰] fun ω => d.childOpen ω ⊓ d.V ω :=
    @FullRecordOn.om _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hOU : ∀ᵐ ω ∂P, d.childOpen ω ≤ d.U ω := hm.isBase.layer.mono fun ω h => by
    rw [h.1]; exact P1210.childWindow_le _ _ _
  have mV' : @Measurable (d.Ω × ℂ) ℝ (@Prod.instMeasurableSpace _ _ d.mΩ _) _
      fun p => P1187.value (g' p.1) p.2 :=
    @P1187.measurable_value d.Ω d.mΩ ⊤ g' (hgm.mono hU le_rfl)
  refine @Two.mk d.Ω k m ℛ 𝒰 d.mΩ P _ _ _ _ _ _ _ _ _ _ _ hu.record_le hU
    (@MeasurableSet.inter _ ℛ _ _ (joint_success hm) (((measurable_sid _ _).comp hm.measurable_other)
      (Lib.N25_1.measurableSet_le_window (dsk m)))) hm.measurable_other (measurable_inter hm) hom
    (fun φ => (e φ).comp (joint_hm hm)) (fun φ => (e φ).comp hgm)
    (fun φ => (e φ).comp (joint_gm hm)) (@Measurable.sub _ _ _ _ _ (_) _ _ mV' (value_meas hm))
    ?_ (fun φ => ?_) (fun φ => ?_) ?_ ?_ ?_
  · filter_upwards [hm.valid, hOU] with ω h h' hω
    exact ⟨h hω.1, hω.2, inf_le_inf_right _ h', inf_le_right⟩
  · exact scalar_mono (law_J hm φ) le_rfl (inter_subset_inter_left _ inter_subset_left)
  · refine scalar_of_record hu.full (inter_subset_left.trans inter_subset_left) φ (W := d.other)
      (s := d.oside) ?_
    filter_upwards [hm.valid] with ω h hω
    exact ⟨h hω.1.1, inf_le_right, hω.2.trans fun _ k => k.2, rfl, rfl⟩
  · filter_upwards [hm.mean] with ω h hω using h hω.1
  · filter_upwards [hu.mean] with ω h hω using h hω.1
  · filter_upwards [value_mean hm, hu.mean, hOU] with ω h h' hO hω z hz
    exact congrArg₂ (· - ·) (P1187.value_eq le_top (h' hω.1).1 (h' hω.1).2 hz)
      (h hω.1 z ⟨hO hz.1, hz.2⟩)

/-- **The assigned gap.** -/
theorem Gap2_of : CriticalFK.P1317.Gap2 := by
  intro d P ℛ g v 𝒰 g' v' hm hb hu i k m
  have := hm.isBase.probability
  have T := two hm hu k m
  refine ⟨_, @Two.envelope d.Ω ℛ 𝒰 d.mΩ P k m _ _ _ _ _ _ _ _ _ _ _ this T
    ((rationalPoint i - rationalPoint k)⁻¹ + lft m), ?_⟩
  have hgm' : @Measurable _ _ d.mΩ _ g' :=
    (@FullRecordOn.gm _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full).mono
      (@FullRecordOn.le _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full) le_rfl
  filter_upwards [hb, hm.valid, hm.isBase.valid, hm.isBase.layer, hm.mean,
    @Two.read d.Ω k m ℛ 𝒰 d.mΩ P _ _ _ _ _ _ _ _ _ _ _ T]
    with ω hb hv hS hl hmean hr hG hK n X u hX hd a ε hε
  obtain ⟨b1, -, b3⟩ := hb hG
  have hD : ω ∈ good d k m := ⟨hG, hd⟩
  have mr : Measurable fun z => gapv g g' (ω, z) :=
    (@Measurable.of_uncurry_left _ _ _ d.mΩ _ _ (fun ω z => gapv g g' (ω, z))
      (@Two.mr d.Ω k m ℛ 𝒰 d.mΩ P _ _ _ _ _ _ _ _ _ _ _ T) ω)
  have hXv : X.Valid := (hS.1.1 X ⟨n, hX.1.1⟩).1
  have hc := control (k := k) (n := m) (Q := d.childOpen ω) (hS.1.1 _ hS.2).1 (hv hG) hXv hK hd
    (hl.1 ▸ child_le hX.1) (hl.1 ▸ P1210.childWindow_le _ _ _)
    (K := max |(d.wall ω).datum d.side| |(d.wall ω).datum d.side + d.gap ω|) (hmean hG).1
    (fun z hz => by
      obtain ⟨h1, h2⟩ := b1 z hz
      exact (abs_le_max_abs_abs h1 h2).trans (max_le abs_min_le_max_abs_abs abs_max_le_max_abs_abs))
    (hmean hG).2 b3 mr (hr hD) (P25.dn_pos a) (rationalPoint i) hε
  have e1 : WA k m (good d k m) d.other d.oside ω = sid (rationalPoint k) (d.other ω) d.oside :=
    ite_eq_left ⟨hD, hd⟩
  have e2 : ∀ A : d.Ω → Window, cut k (good d k m) A ω = ch (rationalPoint k) (A ω) :=
    fun A => ite_eq_left hD
  filter_upwards [hc] with j hj
  simp only [ravg, e1, e2]
  exact hj

#print axioms Gap2_of

end CriticalFK.P1372

import CriticalFK.P1373Near
import CriticalFK.P1317Plan

/-! P1373: **the union mean is bounded near the pole when a child side and the other side
both contain it** (`CriticalFK.P1317.Gap3`). The own window is the union `childOpen` of ALL
child cells, with the locally constant density `childValue`; no cell has to be selected. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1373
open S10 P801 P1018 P1065 P1074 P1246

variable {d : Overlap} {P : Measure d.Ω} {ℛ 𝒰 : MeasurableSpace d.Ω}
  {g' : d.Ω → PlaneField} {v' : d.Ω → ℂ → ℝ}

/-- The density of the child mean. -/
def cv (d : Overlap) (ω : d.Ω) : ℂ → ℝ :=
  childValue (d.system ω) (d.wall ω) d.side (d.heights ω) ((d.wall ω).datum d.side)

theorem childOpen_le (hb : IsBase d P) : ∀ᵐ ω ∂P, d.childOpen ω ≤ d.U ω := by
  filter_upwards [hb.layer] with ω h
  rw [h.1]
  exact P1210.childWindow_le _ _ _

theorem rep_child (hb : IsBase d P) : ∀ᵐ ω ∂P, Rep (d.childOpen ω)
    (fun φ => d.childMean ω φ) (cv d ω) (fun z => P1187.value (d.childMean ω) z) := by
  filter_upwards [hb.valid, hb.layer, hb.mean, childOpen_le hb] with ω hv hl hm hU
  have h1 : Harmonic (points (d.childOpen ω)) (cv d ω) := by
    rw [hl.1]; exact P1211.value_harmonic hv.1 hv.2
  have h2 : ∀ φ : PlaneTest, tsupport φ ⊆ points (d.childOpen ω) →
      d.childMean ω φ = ∫ z, cv d ω z * φ z := fun φ hφ => (hm φ (hφ.trans hU)).2
  exact ⟨h1, h2, fun z hz => P1187.value_eq le_top h1 h2 hz⟩

theorem rep_union (hu : IsUnion d P ℛ 𝒰 g' v') : ∀ᵐ ω ∂P, ω ∈ d.G →
    Rep (d.childOpen ω ⊓ d.V ω) (fun φ => g' ω φ) (v' ω) (fun z => P1187.value (g' ω) z) := by
  filter_upwards [hu.mean] with ω h hG
  exact ⟨(h hG).1, (h hG).2, fun z hz => P1187.value_eq le_top (h hG).1 (h hG).2 hz⟩

/-- The child record and the union record. -/
theorem dat (hb : IsBase d P) (hu : IsUnion d P ℛ 𝒰 g' v') :
    @Dat d.Ω d.child 𝒰 d.mΩ P d.childOpen (fun ω => d.childOpen ω ⊓ d.V ω) d.G
      (fun φ ω => d.K ω φ) (fun φ ω => d.childMean ω φ) (fun φ ω => g' ω φ) (cv d) v'
      (fun p => P1187.value (d.childMean p.1) p.2) (fun p => P1187.value (g' p.1) p.2) := by
  let : MeasurableSpace d.Ω := d.mΩ
  have e := fun φ : PlaneTest => LQGMetric.measurable_distOn_apply (U := (⊤ : Window)) φ
  have hc := hb.full_child
  have hle : 𝒰 ≤ d.mΩ := @FullRecordOn.le _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hgm : Measurable[𝒰] g' := @FullRecordOn.gm _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hom : Measurable[𝒰] fun ω => d.childOpen ω ⊓ d.V ω :=
    @FullRecordOn.om _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hG : MeasurableSet[𝒰] d.G := @FullRecordOn.success _ 𝒰 d.mΩ _ _ _ _ _ _ hu.full
  have hr : FullRecordOn d.child P ⊤ univ d.K d.childMean d.childOpen :=
    ⟨hc.le, hc.hm, hc.gm, hc.om, MeasurableSet.univ, hc.sub.mono fun _ h _ => h,
      fun E hE _ φ => hc.cond E hE φ⟩
  refine @Dat.mk d.Ω d.child 𝒰 d.mΩ P _ _ _ _ _ _ _ _ _ _ hu.child_le hle hc.om hom hG
    ?_ (ae_of_all _ fun _ _ => inf_le_left) (fun φ => (e φ).comp hc.hm)
    (fun φ => (e φ).comp hc.gm) (fun φ => (e φ).comp hgm)
    (@P1187.measurable_value d.Ω d.mΩ ⊤ _ (hc.gm.mono hc.le le_rfl))
    (@P1187.measurable_value d.Ω d.mΩ ⊤ _ (hgm.mono hle le_rfl))
    (fun φ => ?_) (fun φ => ?_) (rep_child hb) (rep_union hu)
  · filter_upwards [P1249.ae_wall_valid hb, childOpen_le hb] with ω h1 h2
    exact InteractingSLE.GFF.zbAdmissible_mono h2 (P206.side_admissible h1 d.side)
  · refine P1249.scalar_of_record hr (subset_univ _) φ (W := d.wall) (s := d.side) ?_
    filter_upwards [P1249.ae_wall_valid hb, childOpen_le hb] with ω h1 h2 hω
    exact ⟨h1, h2, Subset.trans hω h2, rfl, rfl⟩
  · refine P1249.scalar_of_record hu.full inter_subset_left φ (W := d.wall) (s := d.side) ?_
    filter_upwards [P1249.ae_wall_valid hb, childOpen_le hb] with ω h1 h2 hω
    exact ⟨h1, inf_le_left.trans h2, hω.2.trans fun _ k => h2 k.1, rfl, rfl⟩

/-- A punctured neighbourhood of the origin of the chart, from a side which contains the pole. -/
theorem near_pole {W : S10.Wall} (hW : W.Valid) {s : Side} (a : ℂ) (h : pole ∈ W.side s) :
    ∃ q : ℝ, 0 < q ∧ ball 0 q \ {0} ⊆ points (img a (sideWindow W s)) := by
  obtain ⟨q, hq, hs⟩ := Metric.isOpen_iff.1 (P1209.sid a W s).isOpen 0 (P1249.zero_mem hW a h)
  exact ⟨q, hq, fun w hw => ⟨hw.2, (P1209.match_sid a hW s w hw.2).1 (hs hw.1)⟩⟩

/-- **`P1317.Gap3`.** -/
theorem Gap3_of : CriticalFK.P1317.Gap3 := by
  intro d P ℛ g v 𝒰 g' v' hm hu
  have hb := hm.isBase
  have hP := hb.probability
  filter_upwards [@dat_bdd d.Ω _ _ d.mΩ P hP _ _ _ _ _ _ _ _ _ _ (dat hb hu), hb.valid,
    hb.layer, childOpen_le hb, hm.valid] with ω h hv hl hU hv₂ hG n X u hX hp hp₂
  have hW := (hv.1.1 _ hv.2).1
  have hXv := (hv.1.1 X ⟨n, hX.1⟩).1
  obtain ⟨k, m, hk⟩ := P1209.exists_index hW d.side
  have hXO : sideWindow X u ≤ d.childOpen ω := hl.1 ▸ P1317.child_le hX
  obtain ⟨q₁, hq₁, h₁⟩ := near_pole hXv (rationalPoint k) hp
  obtain ⟨q₂, hq₂, h₂⟩ := near_pole (hv₂ hG) (rationalPoint k) hp₂
  obtain ⟨R, B, hB⟩ := h hG k m (fun w hw => hk
      ((P1209.match_sid _ hW d.side w hw.1).2 (hU hw.2))) (min q₁ q₂) (lt_min hq₁ hq₂)
    fun w hw => ⟨hw.2, hXO (h₁ ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩).2,
      (h₂ ⟨ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩).2⟩
  set c := (d.wall ω).datum d.side
  refine ⟨R, B + (2 * heightGap + |c|), fun y hy => ?_⟩
  have h1 := hB y hy
  have h2 : |cv d ω y - c| ≤ 2 * heightGap := P1211.value_bound hl.2.2 y
  have h3 := abs_add_le (v' ω y - cv d ω y) (cv d ω y)
  have h4 := abs_add_le (cv d ω y - c) c
  rw [sub_add_cancel] at h3 h4
  linarith

end CriticalFK.P1373

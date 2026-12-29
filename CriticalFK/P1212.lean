import CriticalFK.P1212Trace
import CriticalFK.P1212Tools
import CriticalFK.P1065Plan

/-! P1212: **crosscuts on the sphere, for an other side which is not contained**
(`CriticalFK.P1065.Gap8`). The bad event is Borel in the joint record. After freezing the base
record the base wall is constant, and the bad event with a chosen sign is the success event of
a `P1081.SphereIntersection`, which is null. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1212
open S10 P801 P1065

/-- Under a frozen base record the base wall is constant. -/
theorem wall_const {d : Overlap} {P : Measure d.Ω} (hB : IsBase d P) (hf : Frozen d P) :
    ∃ W : S10.Wall, ∀ᵐ ω ∂P, d.wall ω = W := by
  have := hB.probability
  have := P206.wall_standardBorel
  have hle : d.base ≤ d.mΩ := hB.full_base.le
  refine exists_eventuallyEq_const_of_forall_separating (l := ae P) MeasurableSet fun S hS => ?_
  have hE : MeasurableSet[d.base] (d.wall ⁻¹' S) := hB.measurable_wall hS
  rcases hf _ hE with h | h
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h)
  · exact Or.inl ((prob_compl_eq_zero_iff (hle _ hE)).2 h)

section Core
variable {d : Overlap} {P : Measure d.Ω} {W : S10.Wall}

theorem res_apply (U : Window) (T : PlaneField) (φ : Test U) :
    restrictField U T φ = T (asTest ⊤ φ) := Lib.N2_3R.restrictField_apply le_top T φ

theorem coe_top {U : Window} (φ : Test U) : ⇑(asTest (⊤ : Window) φ) = ⇑φ :=
  Lib.N2_3.coe_asTest φ (fun _ _ => mem_univ _)

theorem measurable_res (hB : IsBase d P) (U : Window) :
    Measurable fun ω => restrictField U (d.K ω) :=
  (Lib.N25_2.measurable_restrictField le_top).comp hB.full_base.hm

/-- The field in the constant base side is a fresh Gaussian field. -/
theorem law_side (hB : IsBase d P) (hv : W.Valid) (hW : ∀ᵐ ω ∂P, d.wall ω = W) :
    P.map (fun ω => restrictField (sideWindow W d.side) (d.K ω)) =
      gffLaw (sideWindow W d.side) (fun _ => W.datum d.side) := by
  have := hB.probability
  have hU := P206.side_admissible hv d.side
  have hm : Measurable fun ω => restrictField (sideWindow W d.side) (d.K ω) :=
    (Lib.N25_2.measurable_restrictField le_top).comp hB.full_base.hm
  have h1 : IsProbabilityMeasure
      (P.map fun ω => restrictField (sideWindow W d.side) (d.K ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h2 : IsProbabilityMeasure
      (gffLaw (sideWindow W d.side) (fun _ => W.datum d.side)) :=
    Lib.N25_2.isProbabilityMeasure_gffLaw hU ((locallyIntegrable_const _).locallyIntegrableOn _)
  refine Lib.N37_4Fin.law_ext fun φ => ?_
  rw [P202.gff_char_const hU, integral_map hm.aemeasurable
    (P1183.meas_cis φ).aestronglyMeasurable]
  simp only [res_apply]
  have h3 := hB.full_base.cond univ (@MeasurableSet.univ _ d.base) (asTest ⊤ φ)
  simp only [Measure.restrict_univ] at h3
  rw [h3]
  have h4 : ∀ᵐ ω ∂P, charGaussian (d.baseMean ω (asTest ⊤ φ))
      (greenCov (points (d.U ω)) (asTest (⊤ : Window) φ) (asTest (⊤ : Window) φ)) =
      charGaussian (W.datum d.side * ∫ z, φ z)
        (greenCov (points (sideWindow W d.side)) φ φ) := by
    filter_upwards [hW, hB.mean] with ω h5 h6
    have h7 : d.U ω = sideWindow W d.side := by rw [Overlap.U, h5]
    have h8 := (h6 (asTest ⊤ φ) (by rw [coe_top, h7]; exact φ.tsupport_subset)).1
    rw [h8, h7, h5]
    simp only [mass, coe_top]
  rw [integral_congr_ae h4, integral_const]
  simp

/-- The bad event with a sign, inside the joint record, is null when the base is frozen. -/
theorem frozen_null (hF : S43.U6_1a) (hj : JointLocality) {ℛ : MeasurableSpace d.Ω}
    {g : d.Ω → PlaneField} {v : d.Ω → ℂ → ℝ} (hm : IsMeeting d P ℛ g v)
    (hb : MeetingBounds d P g v) (hf : Frozen d P) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {N : Set d.Ω} (hN : MeasurableSet[ℛ] N) (hNG : N ⊆ d.G)
    (h1 : ∀ ω ∈ N, 2 * heightGap ≤ σ * d.gap ω)
    (h2 : ∀ ω ∈ N, (d.wall ω, d.other ω) ∈ P1181.ArcSet d.side)
    (h3 : ∀ ω ∈ N, (d.wall ω, d.other ω) ∈ NotIn d.side d.oside) : P N = 0 := by
  have hB := hm.isBase
  have := hB.probability
  obtain ⟨W, hW⟩ := wall_const hB hf
  have hv : W.Valid := by
    obtain ⟨ω, h4, h5⟩ := (hW.and hB.valid).exists
    exact h4 ▸ (h5.1.1 _ h5.2).1
  have hle : ℛ ≤ d.mΩ := FullRecordOn.le (mΩ := d.mΩ) hm.full
  have hwall : Measurable[ℛ] d.wall := hB.measurable_wall.mono hm.base_le le_rfl
  let U₀ : Window := sideWindow W d.side
  let D : P1081.SphereSample :=
    { Ω := d.Ω
      mΩ := d.mΩ
      P := P
      probability := hB.probability
      wall := W
      valid := hv
      side := d.side
      c := W.datum d.side
      h := fun ω => restrictField U₀ (d.K ω)
      measurable_h := measurable_res hB U₀
      law_h := law_side hB hv hW }
  have hr : Measurable (restrictField U₀ : PlaneField → Fld U₀) :=
    Lib.N25_2.measurable_restrictField le_top
  let ℛ' : MeasurableSpace d.Ω := more ℛ N D.h
  have hRR : ℛ ≤ ℛ' := le_sup_left
  have hfail : Measurable[ℛ'] fun ω => if ω ∈ N then 0 else D.h ω :=
    measurable_iff_comap_le.2 le_sup_right
  have hR' : ℛ' ≤ d.mΩ := by
    refine sup_le hle (measurable_iff_comap_le.1 ?_)
    exact Measurable.ite (hle _ hN) measurable_const D.measurable_h
  have hgapm : Measurable[ℛ] d.gap := by
    have a1 : Measurable[ℛ] fun ω => (d.other ω).datum d.oside :=
      (P206.measurable_datum d.oside).comp hm.measurable_other
    have a2 : Measurable[ℛ] fun ω => (d.wall ω).datum d.side :=
      (P206.measurable_datum d.side).comp hwall
    have a3 : Measurable[ℛ] fun ω => (d.shifts ω : ℝ) * commonPeriod :=
      (measurable_from_top (f := fun k : ℤ => (k : ℝ) * commonPeriod)).comp hm.measurable_shifts
    exact (a1.add a3).sub a2
  have hO : ∀ {ω}, d.wall ω = W →
      d.U ω ⊓ d.V ω = U₀ ⊓ sideWindow (d.other ω) d.oside := fun {ω} h => by
    rw [Overlap.U, Overlap.V, h]
  have hWo : IsOpen (W.side d.side) := (P209.sides hv d.side).openA
  have hfull : FullRecordOn (mΩ := d.mΩ) ℛ' P U₀ N D.h (fun ω => restrictField U₀ (g ω))
      (fun ω => U₀ ⊓ sideWindow (d.other ω) d.oside) := by
    refine @FullRecordOn.mk _ ℛ' d.mΩ P U₀ N _ _ _ hR' D.measurable_h
      ((hr.comp (FullRecordOn.gm (mΩ := d.mΩ) hm.full)).mono hRR le_rfl)
      ((P201.meas_inf.comp (measurable_const.prodMk
        ((P206.measurable_sideWindow d.oside).comp hm.measurable_other))).mono hRR le_rfl)
      (hRR _ hN) (ae_of_all _ fun _ _ => inf_le_left) ?_
    intro E hE hEN φ
    have hE' : MeasurableSet[ℛ] E := more_inside hN hE hEN
    have h4 := FullRecordOn.cond (mΩ := d.mΩ) hm.full E hE' (hEN.trans hNG) (asTest ⊤ φ)
    refine Eq.trans ?_ (h4.trans ?_)
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      exact congrArg cis (res_apply U₀ (d.K ω) φ)
    · refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hW] with ω h5
      rw [hO h5, coe_top, ← res_apply U₀ (g ω) φ]
  let M : P1081.SphereIntersection D :=
    { record := ℛ'
      G := N
      other := d.other
      side := d.oside
      e := fun ω => W.datum d.side + d.gap ω
      g := fun ω => restrictField U₀ (g ω)
      v := v
      σ := σ
      sign := hσ
      measurable_other := hm.measurable_other.mono hRR le_rfl
      measurable_e := (hgapm.const_add _).mono hRR le_rfl
      full := hfull
      failure_record := hfail
      valid := hm.valid.mono fun ω h hω => h (hNG hω)
      mean := ?_
      bounds := ?_
      trace := ?_
      arc := ?_
      not_contained := ?_ }
  · exact P1212.intersection_null hF hj D M
  · filter_upwards [hW, hm.mean] with ω h5 h6 hω
    have h7 := h6 (hNG hω)
    rw [hO h5] at h7
    refine ⟨h7.1, fun φ hφ => ?_⟩
    have h8 := h7.2 (asTest ⊤ φ) (by rw [coe_top]; exact hφ)
    rw [coe_top] at h8
    exact (res_apply U₀ (g ω) φ).trans h8
  · filter_upwards [hW, hb] with ω h5 h6 hω
    have h7 := (h6 (hNG hω)).1
    have h8 := h1 ω hω
    have h9 := P201.gap_pos
    rw [hO h5, h5] at h7
    show 2 * heightGap ≤ σ * (W.datum d.side + d.gap ω - W.datum d.side) ∧ ∀ z ∈ _,
      0 ≤ σ * (v ω z - W.datum d.side) ∧
        σ * (v ω z - W.datum d.side) ≤ σ * (W.datum d.side + d.gap ω - W.datum d.side)
    refine ⟨by rwa [add_sub_cancel_left], fun z hz => ?_⟩
    obtain ⟨a1, a2⟩ := h7 z hz
    rcases hσ with rfl | rfl
    · rw [min_eq_left (by linarith)] at a1
      rw [max_eq_right (by linarith)] at a2
      constructor <;> linarith
    · rw [min_eq_right (by linarith)] at a1
      rw [max_eq_left (by linarith)] at a2
      constructor <;> linarith
  · filter_upwards [hW, hb] with ω h5 h6 hω
    have h7 := (h6 (hNG hω)).2.2
    rw [h5] at h7
    exact trace_side hWo (P206.points_side W d.side) h7
  · filter_upwards [hW, hm.valid] with ω h5 h6 hω
    have h7 := h2 ω hω
    rw [h5] at h7
    exact (P1181.arc_iff_loops hv (h6 (hNG hω)) d.side d.oside).2 h7
  · filter_upwards [hW, hm.valid] with ω h5 h6 hω
    have h7 := h3 ω hω
    rw [h5] at h7
    exact (notIn_iff hv (h6 (hNG hω)) d.side d.oside).1 h7

end Core

/-- **Crosscut exclusion for an other side which is not contained.** -/
theorem Gap8_of : CriticalFK.P1065.Gap8 := by
  intro hF hj _ hfr d P ℛ g v hm hb
  have hle : ℛ ≤ d.mΩ := FullRecordOn.le (mΩ := d.mΩ) hm.full
  have hB := hm.isBase
  have hwall : Measurable[ℛ] d.wall := hB.measurable_wall.mono hm.base_le le_rfl
  have hgapm : Measurable[ℛ] d.gap := by
    have a1 : Measurable[ℛ] fun ω => (d.other ω).datum d.oside :=
      (P206.measurable_datum d.oside).comp hm.measurable_other
    have a2 : Measurable[ℛ] fun ω => (d.wall ω).datum d.side :=
      (P206.measurable_datum d.side).comp hwall
    have a3 : Measurable[ℛ] fun ω => (d.shifts ω : ℝ) * commonPeriod :=
      (measurable_from_top (f := fun k : ℤ => (k : ℝ) * commonPeriod)).comp hm.measurable_shifts
    exact (a1.add a3).sub a2
  have hpair : Measurable[ℛ] fun ω => (d.wall ω, d.other ω) := hwall.prodMk hm.measurable_other
  let N : ℝ → Set d.Ω := fun σ => d.G ∩ {ω | 2 * heightGap ≤ σ * d.gap ω} ∩
    (fun ω => (d.wall ω, d.other ω)) ⁻¹' (P1181.ArcSet d.side ∩ NotIn d.side d.oside)
  have hNm : ∀ σ, MeasurableSet[ℛ] (N σ) := fun σ =>
    ((FullRecordOn.success (mΩ := d.mΩ) hm.full).inter (measurableSet_le measurable_const (hgapm.const_mul σ))).inter
      (hpair ((P1181.measurableSet_arcSet d.side).inter (measurableSet_notIn d.side d.oside)))
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → P (N σ) = 0 := by
    intro σ hσ
    by_contra hn
    obtain ⟨P', hm', hb', hf', hpos⟩ :=
      hfr d P ℛ g v hm hb (N σ) (hle _ (hNm σ)) (pos_iff_ne_zero.2 hn)
    exact hpos.ne' (frozen_null hF hj hm' hb' hf' hσ (hNm σ) (fun ω h => h.1.1)
      (fun ω h => h.1.2) (fun ω h => h.2.1) (fun ω h => h.2.2))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (key 1 (Or.inl rfl)),
    measure_eq_zero_iff_ae_notMem.1 (key (-1) (Or.inr rfl)), hB.valid, hm.valid]
    with ω h1 h2 h3 h4 hG hsub hgap hp
  have hW : (d.wall ω).Valid := (h3.1.1 _ h3.2).1
  have a1 := (P1181.arc_iff_loops hW (h4 hG) d.side d.oside).1 hp
  have a2 := (notIn_iff hW (h4 hG) d.side d.oside).2 hsub
  have hgap' : 2 * heightGap ≤ |d.gap ω| := hgap
  rcases le_total 0 (d.gap ω) with h | h
  · rw [abs_of_nonneg h] at hgap'
    exact h1 ⟨⟨hG, by simpa using hgap'⟩, a1, a2⟩
  · rw [abs_of_nonpos h] at hgap'
    exact h2 ⟨⟨hG, by simpa using hgap'⟩, a1, a2⟩

end CriticalFK.P1212

#print axioms CriticalFK.P1212.Gap8_of

import CriticalFK.P1208Rejoin

/-! P1208: the two records of an overlap experiment give ONE record on the intersection of the two
sides, for the statement repaired in `P1208Defs`. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open IGBlueprint LQGMetric LQGMetric.MarkovZB IGBlueprint.Lib
open scoped Real ENNReal InnerProductSpace
namespace CriticalFK.P1208
open S10 P1180 P801 P1065

theorem ne_zero_of_cond {Ω : Type} [mΩ : MeasurableSpace Ω] {M : Measure Ω} {A : Set Ω}
    (h : IsProbabilityMeasure (ProbabilityTheory.cond M A)) : M A ≠ 0 := fun h0 => by
  have h1 := h.measure_univ
  rw [cond_eq_zero_of_meas_eq_zero h0] at h1
  simp at h1

theorem base_side {d : Overlap} {P : Measure d.Ω} (hB : IsBase d P) :
    ∀ᵐ ω ∂P, ZBAdmissible (d.U ω) ∧ ∀ φ : PlaneTest, tsupport φ ⊆ points (d.U ω) →
      d.baseMean ω φ = (d.wall ω).datum d.side * mass φ := by
  filter_upwards [hB.valid, hB.mean] with ω h1 h2
  exact ⟨P206.side_admissible (h1.1.1 _ h1.2).1 d.side, fun φ hφ => (h2 φ hφ).1⟩

theorem other_side {d : Overlap} {M : Measure d.Ω} {g : d.Ω → PlaneField}
    (h : ∀ᵐ ω ∂M, ω ∈ d.G → (d.other ω).Valid ∧ ∀ φ : PlaneTest, tsupport φ ⊆ points (d.V ω) →
      g ω φ = (d.other ω).datum d.oside * mass φ) :
    ∀ᵐ ω ∂M, ω ∈ d.G → ZBAdmissible (d.V ω) ∧ ∀ φ : PlaneTest, tsupport φ ⊆ points (d.V ω) →
      g ω φ = (d.other ω).datum d.oside * mass φ := by
  filter_upwards [h] with ω h hω
  exact ⟨P206.side_admissible (h hω).1 d.oside, (h hω).2⟩

/-- The joint record of two sides, on a plain sample space. -/
theorem joint_record {Ω : Type} {base child 𝒪 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {M : Measure Ω} [IsProbabilityMeasure M] {r : ℝ} (hr : 0 < r) {K K' : Ω → PlaneField}
    {W : Ω → Window} {G A : Set Ω} {n : Ω → ℤ} (h0 : M A ≠ 0)
    (hA : MeasurableSet[base] A) (hbase : base ≤ child) (hchild : child ≤ mΩ) (h𝒪 : 𝒪 ≤ mΩ)
    (hK' : Measurable K') (hG : MeasurableSet[𝒪] G)
    (hlift : ∀ᵐ ω ∂M, K ω = shift (K' ω) ((n ω : ℝ) * r))
    (hci : CondIndepEv (MeasurableSpace.comap (fun ω => (reduceField r (K ω) : WPField r))
      inferInstance) (child ⊔ MeasurableSpace.comap K inferInstance)
      (𝒪 ⊔ MeasurableSpace.comap K' inferInstance) M)
    (F : FreshOn (two base 𝒪 n) (ProbabilityTheory.cond M A) K G W) :
    ∃ g : Ω → PlaneField,
      FullRecordOn (joint base 𝒪 n g G K) (ProbabilityTheory.cond M A) ⊤ G K g W ∧
      (∀ᵐ ω ∂ProbabilityTheory.cond M A, ω ∈ G → HarmonicDist (g ω) (points (W ω))) ∧
      CondIndepEv (MeasurableSpace.comap K inferInstance ⊔ base) child (joint base 𝒪 n g G K)
        (ProbabilityTheory.cond M A) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond M A) := cond_isProbabilityMeasure h0
  obtain ⟨g, hg, -, hchar⟩ := F.exists_mean
  have hf := joint_full F hg hchar
  have hJ : MeasurableSpace.comap (fun ω => (reduceField r (K ω) : WPField r)) inferInstance ≤
      MeasurableSpace.comap K inferInstance :=
    Measurable.comap_le (m₁ := MeasurableSpace.comap K inferInstance)
      ((N21_2Fin.measurable_reduce r).comp (comap_measurable K))
  exact ⟨g, hf, F.harmonic (hg.mono F.recd_le' le_rfl) hchar,
    ci_transfer F.hK.comap_le hchild (sup_le h𝒪 hK'.comap_le) hf.le hJ hbase hci
      (joint_clos hr F.hW hg hG hlift) hA⟩

/-- **The two records give one record on the intersection of the sides.** -/
theorem meeting (d : Overlap) (P : Measure d.Ω) (H : IsOverlap d P) :
    ∃ ℛ g v, IsMeeting d P ℛ g v := by
  obtain ⟨hB, -, hn, M, A, hM, hA, rfl, hlaw, hlift, H'⟩ := H
  have h0 := ne_zero_of_cond hB.probability
  have hb := base_side hB
  have hac := cond_ac (M := M) A
  have hc := hB.full_child.le
  obtain ⟨𝒪, g₂, hgen, hoth, F₂, -, hval, hci⟩ := H'
  have F := freshOn_two (mΩ := d.mΩ) commonPeriod_pos h0 hA hB.base_le hc hn hlaw hlift
    hB.full_base F₂ hb (other_side hval) hci
  obtain ⟨g, hf, hh, hi⟩ := joint_record (mΩ := d.mΩ) commonPeriod_pos h0 hA hB.base_le hc
    (FullRecordOn.le (mΩ := d.mΩ) F₂) (FullRecordOn.hm (mΩ := d.mΩ) F₂)
    (FullRecordOn.success (mΩ := d.mΩ) F₂) hlift hci F
  have r1 : two d.base 𝒪 d.shifts ≤ joint d.base 𝒪 d.shifts g d.G d.K := le_sup_left.trans le_sup_left
  exact ⟨joint d.base 𝒪 d.shifts g d.G d.K, g, dens g fun ω => d.U ω ⊓ d.V ω,
    { isBase := hB
      base_le := (le_sup_left.trans le_sup_left).trans r1
      generated := joint_cg hB.base_generated hgen
      measurable_other := hoth.mono ((le_sup_right.trans le_sup_left).trans r1) le_rfl
      measurable_shifts := (comap_measurable d.shifts).mono (le_sup_right.trans r1) le_rfl
      full := hf
      failure := (comap_measurable (failed d.G d.K)).mono le_sup_right le_rfl
      valid := Filter.Eventually.mono (hac.ae_le hval) fun ω h hω => (h hω).1
      mean := hh.mono fun ω h hω => dens_spec (h hω)
      independent := hi }⟩

/-- **The repaired form of `CriticalFK.P1065.Gap4`.** -/
theorem Gap4_repaired : CriticalFK.P1208.Gap4 := fun _ _ d P H => meeting d P H

end CriticalFK.P1208

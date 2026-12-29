import CriticalFK.P1187Records
import CriticalFK.P1187Nested

/-! P1187: the two pairs of scalar laws: left cell and right cell against the intersection.
On the right side the field `k` is `h` plus a shift which the record knows. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1187
open S10 P801 P1074

/-- The cell, and the empty window where it is not active. -/
def cellW {Ω : Type} (T : Ω → Hierarchy) (s : Address) (ω : Ω) : Window :=
  if (T ω).active s then nodeWindow (T ω) s else ⊥

/-- The intersection on the success event, and the empty window off it. -/
def capW {Ω : Type} (O : Window) (G : Set Ω) (T R : Ω → Hierarchy) (s t : Address)
    (ω : Ω) : Window :=
  if ω ∈ cellEvent O G T R s t then nodeWindow (T ω) s ⊓ nodeWindow (R ω) t else ⊥

theorem capW_le {Ω : Type} {O : Window} {G : Set Ω} {T R : Ω → Hierarchy} {s t : Address}
    (ω : Ω) : capW O G T R s t ω ≤ O := by
  unfold capW
  split_ifs with h
  · exact inf_le_left.trans h.2.2.2.1
  · exact bot_le

theorem measurable_cellW {Ω : Type} (T : Ω → Hierarchy) (s : Address) :
    Measurable[stateRecord T s] (cellW T s) :=
  Measurable.ite (P1131.measurableSet_active T s) (P1131.measurable_window T s) measurable_const

theorem mem_of_support {Ω : Type} {O : Window} {G : Set Ω} {T R : Ω → Hierarchy}
    {s t : Address} {U : Window} {φ : Test U} (h1 : ∫ z, φ z = 1) {ω : Ω}
    (h : tsupport φ ⊆ points (capW O G T R s t ω)) :
    ω ∈ testEvent O G T R s t φ ∧
      capW O G T R s t ω = nodeWindow (T ω) s ⊓ nodeWindow (R ω) t := by
  by_cases hω : ω ∈ cellEvent O G T R s t
  · have e : capW O G T R s t ω = nodeWindow (T ω) s ⊓ nodeWindow (R ω) t := ite_eq_left hω
    rw [e] at h
    exact ⟨⟨hω, h⟩, e⟩
  · exfalso
    have e : capW O G T R s t ω = ⊥ := ite_eq_right hω
    rw [e] at h
    have h2 : ∀ z, φ z = 0 := fun z => image_eq_zero_of_notMem_tsupport fun hz => h hz
    simp [h2] at h1

theorem scalar_empty {Ω : Type} {𝒜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) :
    ScalarLawOn 𝒜 P (∅ : Set Ω) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  intro E _ hE t
  rw [subset_empty_iff.1 hE]
  simp

variable {Ω : Type} {flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {U V O : Window} {h : Ω → Fld U} {k : Ω → Fld V}
  {T R : Ω → Hierarchy} {G : Set Ω} {s t : Address} {g : Ω → Fld U} {v : Ω → ℂ → ℝ}

theorem left_state_le : stateRecord T s ≤ jointCellRecord flags U V h k T R s t :=
  (stateRecord_le_cellRecord U h T s).trans (le_sup_right.trans le_sup_left)

theorem right_state_le : stateRecord R t ≤ jointCellRecord flags U V h k T R s t :=
  (stateRecord_le_cellRecord V k R t).trans le_sup_right

theorem measurableSet_support {W : Window} (φ : Test W) :
    MeasurableSet[stateRecord T s]
      {ω | (T ω).active s ∧ tsupport φ ⊆ points (nodeWindow (T ω) s)} :=
  (P1131.measurableSet_active T s).inter ((P1131.measurable_window T s)
    (Lib.N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact))

theorem pair_left (hk : CellScalars) (hU : S43.BoundedDisk U) (hOU : O ≤ U) {c : ℝ}
    (hp : HasFullGibbsLaw P U c h T)
    (hr : IntersectionRecord flags P U V O h k T R G s t g v) (φ : Test U)
    (h1 : ∫ z, φ z = 1) : ∃ (A C : Set Ω) (X X₂ m₀ m₂ v₀ v₂ : Ω → ℝ),
      Pair (stateRecord T s) (jointCellRecord flags U V h k T R s t) P (cellW T s)
        (capW O G T R s t) v (fun ω => -nodeHeight (T ω) s) φ A C X X₂ m₀ m₂ v₀ v₂ := by
  obtain ⟨q, hq, hqv, hql⟩ := hk Ω P U hU c h T hp s φ
  have e := LQGMetric.measurable_distOn_apply (U := U) φ
  refine ⟨_, testEvent O G T R s t φ, _, _, _, _, iv T R s t φ, q,
    { hA := measurableSet_support φ
      hC := measurableSet_testEvent hr φ
      hX := e.comp hr.1.hm
      hX2 := e.comp hr.1.hm
      hm0 := e.comp hr.1.gm
      hm2 := (P1131.measurable_height T s).mul_const _
      hv0 := measurable_iv hU.2 φ
      hv2 := hq
      n0 := ae_of_all _ fun ω _ => iv_nonneg hU.2 φ ω
      n2 := hqv.mono fun ω hω ha => (hω ha.1).2
      l0 := record_scalar hU.2 hOU hr φ
      l2 := hql
      agree := ?_ }⟩
  filter_upwards [hqv, hr.2] with ω hω hv hs
  obtain ⟨hC, hcap⟩ := mem_of_support h1 hs
  have hE := hC.1
  have eA : cellW T s ω = nodeWindow (T ω) s := ite_eq_left hE.2.1
  refine ⟨⟨hE.2.1, hC.2.trans inter_subset_left⟩, hC, rfl, ?_, ?_, ?_, ?_⟩
  · rw [eA]; exact hE.2.2.2.1.trans hOU
  · rw [eA]; exact (hω hE.2.1).1
  · rw [hcap]; exact iv_eq hOU hE
  · change g ω φ - nodeHeight (T ω) s * ∫ z, φ z = _
    rw [(hv hE).2 φ hC.2, h1]; ring

theorem pair_right (hk : CellScalars) (hU : S43.BoundedDisk U) (hV : S43.BoundedDisk V)
    (hOU : O ≤ U) (hOV : O ≤ V) {d : ℝ} (hp : HasFullGibbsLaw P V d k R)
    (hr : IntersectionRecord flags P U V O h k T R G s t g v) {N : Ω → ℤ}
    (hN : Measurable[jointCellRecord flags U V h k T R s t] N)
    (hNa : ∀ᵐ ω ∂P, ω ∈ G → ∃ a : AlignedRealLift U V O (h ω) (k ω), N ω = a.shift)
    (φ : Test U) (h1 : ∫ z, φ z = 1) : ∃ (A C : Set Ω) (X X₂ m₀ m₂ v₀ v₂ : Ω → ℝ),
      Pair (stateRecord R t) (jointCellRecord flags U V h k T R s t) P (cellW R t)
        (capW O G T R s t) v (fun ω => (N ω : ℝ) * commonPeriod - nodeHeight (R ω) t)
        φ A C X X₂ m₀ m₂ v₀ v₂ := by
  by_cases hφV : tsupport φ ⊆ points V
  swap
  · refine ⟨∅, ∅, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      { hA := @MeasurableSet.empty _ (stateRecord R t)
        hC := @MeasurableSet.empty _ (jointCellRecord flags U V h k T R s t)
        hX := measurable_const
        hX2 := measurable_const
        hm0 := measurable_const
        hm2 := measurable_const
        hv0 := measurable_const
        hv2 := measurable_const
        n0 := ae_of_all _ fun _ _ => le_rfl
        n2 := ae_of_all _ fun _ _ => le_rfl
        l0 := scalar_empty P
        l2 := scalar_empty P
        agree := ae_of_all _ fun ω hs => (hφV (hs.trans ((capW_le ω).trans hOV))).elim }⟩
  obtain ⟨q, hq, hqv, hql⟩ := hk Ω P V hV d k R hp t (asTest V φ)
  have hc : ⇑(asTest V φ) = ⇑φ := Lib.N2_3.coe_asTest φ hφV
  rw [hc] at hqv hql
  have hJ := hr.1.le
  have e := LQGMetric.measurable_distOn_apply (U := U) φ
  have hNr : Measurable[jointCellRecord flags U V h k T R s t] fun ω => (N ω : ℝ) :=
    (measurable_from_top (f := fun n : ℤ => (n : ℝ))).comp hN
  refine ⟨_, testEvent O G T R s t φ, _, _, _, _, iv T R s t φ, q,
    { hA := measurableSet_support φ
      hC := measurableSet_testEvent hr φ
      hX := (e.comp hr.1.hm).add ((hNr.mono hJ le_rfl).mul_const commonPeriod)
      hX2 := (LQGMetric.measurable_distOn_apply (asTest V φ)).comp hp.1
      hm0 := (e.comp hr.1.gm).add (hNr.mul_const commonPeriod)
      hm2 := (P1131.measurable_height R t).mul_const _
      hv0 := measurable_iv hU.2 φ
      hv2 := hq
      n0 := ae_of_all _ fun ω _ => iv_nonneg hU.2 φ ω
      n2 := hqv.mono fun ω hω ha => (hω ha.1).2
      l0 := P1131.scalarLaw_shift hJ (e.comp hr.1.hm) ((e.comp hr.1.gm).mono hJ le_rfl)
        ((measurable_iv hU.2 φ).mono hJ le_rfl) hN
        (ae_of_all _ fun ω _ => iv_nonneg hU.2 φ ω) (record_scalar hU.2 hOU hr φ) commonPeriod
      l2 := hql
      agree := ?_ }⟩
  filter_upwards [hqv, hr.2, hNa] with ω hω hv hNa hs
  obtain ⟨hC, hcap⟩ := mem_of_support h1 hs
  have hE := hC.1
  have eA : cellW R t ω = nodeWindow (R ω) t := ite_eq_left hE.2.2.1
  obtain ⟨a, ha⟩ := hNa hE.1
  refine ⟨⟨hE.2.2.1, hC.2.trans inter_subset_right⟩, hC, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := P1131.lift_apply a φ (hs.trans (capW_le ω))
    rw [h1, mul_one] at h2
    change h ω φ + (N ω : ℝ) * commonPeriod = k ω (asTest V φ)
    rw [h2, ha]
  · rw [eA]; exact hE.2.2.2.2.trans hOU
  · rw [eA]; exact (hω hE.2.2.1).1
  · rw [hcap]; exact iv_eq hOU hE
  · change g ω φ + (N ω : ℝ) * commonPeriod - nodeHeight (R ω) t * ∫ z, φ z = _
    rw [(hv hE).2 φ hC.2, h1]; ring

end CriticalFK.P1187

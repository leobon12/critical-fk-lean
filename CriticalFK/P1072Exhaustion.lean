import CriticalFK.P1072Records

/-! A fixed measurable exhaustion and the enlarged records used at finite stages. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1072
open S10 P801

def finiteApprox (n : ℕ) (W : Window) : Window :=
  P201.fu ((Finset.range n).filter fun i => P201.bl i ≤ W)

theorem finiteApprox_le (n : ℕ) (W : Window) : finiteApprox n W ≤ W := by
  intro z hz
  obtain ⟨i, hi, hz⟩ := P201.mem_fu.1 hz
  exact (Finset.mem_filter.1 hi).2 hz

theorem finiteApprox_mono (W : Window) : Monotone (fun n => finiteApprox n W) := by
  intro n m hnm z hz
  obtain ⟨i, hi, hz⟩ := P201.mem_fu.1 hz
  obtain ⟨hi, hW⟩ := Finset.mem_filter.1 hi
  exact P201.mem_fu.2 ⟨i, Finset.mem_filter.2
    ⟨Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hnm), hW⟩, hz⟩

theorem finiteApprox_union (W : Window) :
    ⋃ n, points (finiteApprox n W) = points W := by
  apply Subset.antisymm
  · exact iUnion_subset fun n => finiteApprox_le n W
  · intro z hz
    obtain ⟨i, hi, hW⟩ := P201.exists_bl W.isOpen hz
    exact mem_iUnion.2 ⟨i + 1, P201.mem_fu.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 i.lt_succ_self, hW⟩, hi⟩⟩

theorem finiteApprox_measurable (n : ℕ) : Measurable (finiteApprox n) := by
  have hm : Measurable (fun W : Window =>
      (Finset.range n).filter fun i => P201.bl i ≤ W) := by
    apply measurable_to_countable'
    intro s
    have he : {W : Window | (Finset.range n).filter (fun i => P201.bl i ≤ W) = s} =
        ⋂ i : ℕ, {W : Window | (i < n ∧ P201.bl i ≤ W) ↔ i ∈ s} := by
      ext W
      simp only [mem_ofPred_eq, mem_iInter, Finset.ext_iff,
        Finset.mem_filter, Finset.mem_range]
    change MeasurableSet {W : Window |
      (Finset.range n).filter (fun i => P201.bl i ≤ W) = s}
    rw [he]
    apply MeasurableSet.iInter
    intro i
    have hi : MeasurableSet {W : Window | i < n ∧ P201.bl i ≤ W} :=
      (MeasurableSet.const _).inter (P201.meas_wle measurable_const measurable_id)
    by_cases hs : i ∈ s
    · simpa only [hs, iff_true] using hi
    · simpa only [hs, iff_false, Set.compl_setOf] using hi.compl
  exact (measurable_of_countable (fun s : Finset ℕ => P201.fu s)).comp hm

theorem finiteApprox_green {U W : Window} (hU : Bornology.IsBounded (points U))
    (hW : W ≤ U) (φ : Test U) :
    Tendsto (fun n => greenCov (points (finiteApprox n W)) φ φ) atTop
      (𝓝 (greenCov (points W) φ φ)) := by
  have ht := P201.gv_iSup hU (finiteApprox_mono W)
    (fun n => (finiteApprox_le n W).trans hW) φ
  change Tendsto (fun n => greenCov (points (finiteApprox n W)) φ φ) atTop
    (𝓝 (greenCov (⋃ n, points (finiteApprox n W)) φ φ)) at ht
  rwa [finiteApprox_union] at ht

/-- The whole field is observed on failure, because the surviving window is empty. -/
def stageWindow {Ω : Type} (G : Set Ω) (W : Ω → Window) (n : ℕ) (ω : Ω) : Window :=
  if ω ∈ G then finiteApprox n (W ω) else ⊥

def windowExterior {Ω : Type} (U : Window) (h : Ω → Fld U)
    (W : Ω → Window) : MeasurableSpace Ω :=
  ⨆ φ : Test U, MeasurableSpace.comap
    (fun ω => if Disjoint (tsupport φ) (points (W ω)) then h ω φ else 0) inferInstance

def stageRecord {Ω : Type} (J : MeasurableSpace Ω) (U : Window)
    (G : Set Ω) (h : Ω → Fld U) (W : Ω → Window) (n : ℕ) : MeasurableSpace Ω :=
  J ⊔ windowExterior U h (stageWindow G W n)

theorem stageWindow_measurable {Ω : Type} [MeasurableSpace Ω]
    {G : Set Ω} {W : Ω → Window} (hG : MeasurableSet G) (hW : Measurable W) (n : ℕ) :
    Measurable (stageWindow G W n) :=
  Measurable.ite hG ((finiteApprox_measurable n).comp hW) measurable_const

theorem windowExterior_le {Ω : Type} [mΩ : MeasurableSpace Ω]
    {U : Window} {h : Ω → Fld U} {W : Ω → Window}
    (hh : Measurable h) (hW : Measurable W) : windowExterior U h W ≤ mΩ := by
  apply iSup_le
  intro φ
  apply Measurable.comap_le
  exact Measurable.ite
    (hW (measurableSet_disjoint_window (tsupport φ) (isClosed_tsupport φ)))
    ((LQGMetric.measurable_distOn_apply φ).comp hh) measurable_const

theorem stageRecord_le {Ω : Type} {J : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {U : Window} {G : Set Ω} {h : Ω → Fld U} {W : Ω → Window}
    (hJ : J ≤ mΩ) (hh : Measurable h) (hG : MeasurableSet[J] G)
    (hW : Measurable[J] W) (n : ℕ) : stageRecord J U G h W n ≤ mΩ :=
  sup_le hJ (windowExterior_le hh
    (stageWindow_measurable (hJ _ hG) (hW.mono hJ le_rfl) n))

end CriticalFK.P1072

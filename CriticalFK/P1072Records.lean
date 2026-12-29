import CriticalFK.P1072Outline
import CriticalFK.P201Dir

/-! Measurability of the exact records, including arbitrary junk tree values. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1072
open S10 P801

variable {Ω : Type}

theorem measurableSet_disjoint_window (K : Set ℂ) (hK : IsClosed K) :
    MeasurableSet {W : Window | Disjoint K (points W)} := by
  let V : Window := ⟨Kᶜ, hK.isOpen_compl⟩
  have he : {W : Window | Disjoint K (points W)} = {W : Window | W ≤ V} := by
    ext W
    exact ⟨fun h z hz hzK => Set.disjoint_left.1 h hzK hz,
      fun h => Set.disjoint_left.2 fun z hzK hz => h hz hzK⟩
  rw [he]
  exact P201.meas_wle measurable_id measurable_const

theorem cellRecord_le [mΩ : MeasurableSpace Ω] {U : Window}
    {h : Ω → Fld U} {T : Ω → Hierarchy} (hh : Measurable h) (hT : Measurable T)
    (s : Address) : cellRecord U h T s ≤ mΩ := by
  have hst : Measurable (fun ω => (T ω).state s) :=
    (measurable_pi_apply s).comp (measurable_fst.comp hT)
  have hac : Measurable (fun ω => (T ω).2.2 s) :=
    (measurable_pi_apply s).comp (measurable_snd.comp (measurable_snd.comp hT))
  have hW : Measurable (fun ω => nodeWindow (T ω) s) := measurable_fst.comp hst
  unfold cellRecord
  refine sup_le (sup_le (hst.prodMk hac).comap_le (iSup_le fun t => ?_))
    (iSup_le fun φ => ?_)
  · exact ((measurable_pi_apply t.1).comp
      (measurable_fst.comp (measurable_snd.comp hT))).comap_le
  · apply Measurable.comap_le
    exact Measurable.ite
      (hW (measurableSet_disjoint_window (tsupport φ) (isClosed_tsupport φ)))
      ((LQGMetric.measurable_distOn_apply φ).comp hh) measurable_const

theorem cell_state_measurable (U : Window) (h : Ω → Fld U)
    (T : Ω → Hierarchy) (s : Address) :
    Measurable[cellRecord U h T s] (fun ω => (T ω).state s) := by
  have hm : Measurable[MeasurableSpace.comap
      (fun ω => ((T ω).state s, (T ω).2.2 s)) inferInstance]
      (fun ω => (T ω).state s) := measurable_fst.comp
    (comap_measurable (fun ω => ((T ω).state s, (T ω).2.2 s)))
  exact hm.mono (le_sup_of_le_left le_sup_left) le_rfl

theorem cell_active_measurable (U : Window) (h : Ω → Fld U)
    (T : Ω → Hierarchy) (s : Address) :
    MeasurableSet[cellRecord U h T s] {ω | (T ω).active s} := by
  have hm : Measurable[MeasurableSpace.comap
      (fun ω => ((T ω).state s, (T ω).2.2 s)) inferInstance]
      (fun ω => (T ω).2.2 s) := measurable_snd.comp
    (comap_measurable (fun ω => ((T ω).state s, (T ω).2.2 s)))
  have hm' : Measurable[cellRecord U h T s] (fun ω => (T ω).2.2 s) :=
    hm.mono (le_sup_of_le_left le_sup_left) le_rfl
  exact hm' (measurableSet_singleton true)

theorem jointRecord_le {flags : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {U V : Window} {h : Ω → Fld U} {k : Ω → Fld V} {T R : Ω → Hierarchy}
    (hflags : flags ≤ mΩ) (hh : Measurable h) (hk : Measurable k)
    (hT : Measurable T) (hR : Measurable R) (s t : Address) :
    jointCellRecord flags U V h k T R s t ≤ mΩ :=
  sup_le (sup_le hflags (cellRecord_le hh hT s)) (cellRecord_le hk hR t)

theorem jointWindow_measurable (flags : MeasurableSpace Ω)
    (U V : Window) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
    (s t : Address) :
    Measurable[jointCellRecord flags U V h k T R s t]
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) := by
  have hl := (measurable_fst.comp (cell_state_measurable U h T s)).mono
    (show cellRecord U h T s ≤ jointCellRecord flags U V h k T R s t from
      le_sup_of_le_left le_sup_right) le_rfl
  have hr := (measurable_fst.comp (cell_state_measurable V k R t)).mono
    (show cellRecord V k R t ≤ jointCellRecord flags U V h k T R s t from
      le_sup_right) le_rfl
  exact P201.meas_inf.comp (hl.prodMk hr)

theorem cellEvent_measurable {flags : MeasurableSpace Ω}
    (U V O : Window) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
    {G : Set Ω} (hG : MeasurableSet[flags] G) (s t : Address) :
    MeasurableSet[jointCellRecord flags U V h k T R s t] (cellEvent O G T R s t) := by
  let J := jointCellRecord flags U V h k T R s t
  have hl : cellRecord U h T s ≤ J := le_sup_of_le_left le_sup_right
  have hr : cellRecord V k R t ≤ J := le_sup_right
  have hfl : flags ≤ J := le_sup_of_le_left le_sup_left
  have hwl : Measurable[J] (fun ω => nodeWindow (T ω) s) :=
    (measurable_fst.comp (cell_state_measurable U h T s)).mono hl le_rfl
  have hwr : Measurable[J] (fun ω => nodeWindow (R ω) t) :=
    (measurable_fst.comp (cell_state_measurable V k R t)).mono hr le_rfl
  exact (hfl _ hG).inter ((hl _ (cell_active_measurable U h T s)).inter
    ((hr _ (cell_active_measurable V k R t)).inter
      ((P201.meas_wle hwl measurable_const).inter
        (P201.meas_wle hwr measurable_const))))

/-- Containment uses only the aligned overlap on the retained event;
no geometric assertion about inactive or null exceptional tree values is needed. -/
theorem intersection_sub {𝒢 𝒦 flags : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} {U V O : Window} {c d : ℝ} {h : Ω → Fld U}
    {k : Ω → Fld V} {T R : Ω → Hierarchy} {G : Set Ω}
    (hp : AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G) (s t : Address) :
    ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      nodeWindow (T ω) s ⊓ nodeWindow (R ω) t ≤ U := by
  filter_upwards [hp.aligned] with ω ha he
  obtain ⟨a⟩ := ha he.1
  exact inf_le_left.trans (he.2.2.2.1.trans a.left_le)

end CriticalFK.P1072

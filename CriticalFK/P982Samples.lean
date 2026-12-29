import CriticalFK.P982Geometry
import CriticalFK.P474MixtureInputs

/-! The two deterministic labels live on the original input sample space. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P982
open S05 S07 P933

/-- The prescribed target can be reconstructed from the original split. -/
theorem input_remark {z : Split} (_hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c,
      freshMarked w.1.1 (z.1 / (z.1 + z.2)) = w.1 := by
  have := P474.field_prob c
  have h : ∀ᵐ d ∂J 2 z, freshMarked d.1 (z.1 / (z.1 + z.2)) = d := by
    have hs : MeasurableSet {d : MarkedD |
        S04.boundaryLabel d.1.1.2.2 d.1.2 (z.1 / (z.1 + z.2)) = d.2} :=
      measurableSet_eq_fun
        (((P474.measurable_mark _).comp measurable_fst).snd) measurable_snd
    change ∀ᵐ d ∂(K 2 (z.1 + z.2)).map
      (fun d => freshMarked d (z.1 / (z.1 + z.2))), _
    have hh := (ae_map_iff (μ := K 2 (z.1 + z.2))
      (P474.measurable_mark _).aemeasurable hs).2
      (ae_of_all _ (fun _ => rfl))
    exact hh.mono fun d hd => Prod.ext rfl hd
  exact Measure.quasiMeasurePreserving_fst.ae h

theorem pairCompatible_of : PairCompatible := by
  intro hl z hz c a u hu huz
  have := P474.signed_prob hz c
  let v := S44.sideLabel z a u
  let v₀ := z.1 / (z.1 + z.2)
  have hv : v ∈ Ioo (0 : ℝ) 1 := sideLabel_mem hz hu huz
  have hv₀ : v₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hz.1 (add_pos hz.1 hz.2),
      (div_lt_one (add_pos hz.1 hz.2)).2 (lt_add_of_pos_right _ hz.2)⟩
  let q : ℕ → ℝ := fun n => if n = 0 then v₀ else v
  have hq : ∀ᵐ q' ∂Measure.dirac q, ∀ n, 0 < q' n ∧ q' n < 1 := by
    apply (ae_dirac_iff (by
      simp only [ofPred_forall]
      apply MeasurableSet.iInter
      intro n
      exact (measurableSet_lt measurable_const (measurable_pi_apply n)).inter
        (measurableSet_lt (measurable_pi_apply n) measurable_const))).2
    intro n
    dsimp [q]
    split_ifs <;> assumption
  have h := (hl z hz c (Measure.dirac q) inferInstance hq).mono
    (fun w hw => (hw 0 1).1)
  rw [Measure.dirac_prod] at h
  have h' := ae_of_ae_map (measurable_const.prodMk measurable_id).aemeasurable h
  filter_upwards [h', input_remark hz c] with w hw he
  change CompatibleBranches (S44.branchInField (freshMarked w.1.1 v₀) c w.2)
    (S44.branchInField (freshMarked w.1.1 v) c w.2) at hw
  rw [he] at hw
  exact hw

theorem signed_clock (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    ∀ᵐ w ∂signedInputLaw z c, P112.Marks w.1 ∧
      P100.Fair (inputGeometry c w) ∧
      Continuous (quantumClock 2 w.1 (inputGeometry c w)) := by
  have hl := P474.finite_positive_lifetime h hz
  rw [← (ht.2.2 z hz c).2] at hl
  have hl' := ae_of_ae_map (ht.2.2 z hz c).1 hl
  filter_upwards [P474.signed_good ht h hz c, hl'] with w hw hlife
  have hM := hw.2.2.2.2.2.2.1
  have hI := hw.2.2.2.2.2.2.2
  have hT := hw.2.2.2.2.1
  have hL := P474.late_of_intrinsic hw.1 hw.2.1 hM hI hlife.1 hlife.2 hT
  exact ⟨hw.1, hw.2.1, P471.clock_continuous hM hI hL⟩

theorem redirect_regular (ht : S44.Q13_transport) (h : S44.P5_3)
    {z : Split} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (a : S07.Side) {u : ℝ} (hu : 0 < u) (huz : u < coordinate a z) :
    ∀ᵐ w ∂signedInputLaw z c, P112.Marks (redirectDisk z a u w) ∧
      P103.Tame (redirectGeometry z c a u w) := by
  let v := S44.sideLabel z a u
  have hv : v ∈ Ioo (0 : ℝ) 1 := sideLabel_mem hz hu huz
  have hz' : ((z.1 + z.2) * v, (z.1 + z.2) * (1 - v)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos (add_pos hz.1 hz.2) hv.1,
      mul_pos (add_pos hz.1 hz.2) (sub_pos.2 hv.2)⟩
  have H := P474.signed_good ht h hz' c
  rw [← P474.remark_split hz c v] at H
  exact (ae_of_ae_map (P474.measurable_remark v).aemeasurable H).mono
    fun _ hw => ⟨hw.1, hw.2.1.1⟩

theorem forkUnseparated_of : ForkUnseparated := by
  intro ht h z hz c a u hu huz
  filter_upwards [signed_clock ht h hz c, redirect_regular ht h hz c a hu huz]
    with w hw he
  intro t hc D H hH
  exact fork_unseparated D hw.1 hw.2.1 he.1 he.2 hc hw.2.2 hH

end CriticalFK.P982

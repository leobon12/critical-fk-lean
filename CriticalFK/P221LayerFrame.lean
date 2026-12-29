import CriticalFK.P211Transfer
import CriticalFK.P201Dir
import CriticalFK.P221RawTransfer

/-! Measurable layer geometry for both bounded and exterior Dirichlet
windows. No planar boundedness of the complementary cells is imposed. -/
noncomputable section
open MeasureTheory Set IGBlueprint Metric
open scoped Classical
namespace CriticalFK.P221
open S10

structure LayerFrame (V : Window) (A : Layer) (c : ℝ) : Prop where
  lab : ∀ i, CellIndex V A i → A.label i = c - heightGap ∨ A.label i = c + heightGap
  bdry : ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r →
    ¬ (closedBall (MoT.S05M2.rpt q) (r : ℝ) ∩ A.trace).Nonempty →
      closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points V ∨
        ∀ n, rationalPoint n ∈ closedBall (MoT.S05M2.rpt q) (r : ℝ) →
          rationalPoint n ∉ points V
  sub : ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r →
    (A.trace ∩ ball (MoT.S05M2.rpt q) (r : ℝ)).Nonempty →
      ∃ n, rationalPoint n ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧ rationalPoint n ∈ points V

theorem LayerFrame.frontier {V : Window} {A : Layer} {c : ℝ} (h : LayerFrame V A c) :
    frontier (points V) ⊆ A.trace := by
  intro z hz
  by_contra hzA
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 A.closed.isClosed.isOpen_compl z hzA
  obtain ⟨q, r, hr, hzq, hq⟩ := P211.exists_rat_ball (z := z) hε
  have h1 : ¬ (closedBall (MoT.S05M2.rpt q) (r : ℝ) ∩ A.trace).Nonempty := by
    rintro ⟨w, hw, hw'⟩; exact hb (hq hw) hw'
  rcases h.bdry q r hr h1 with h2 | h2
  · exact hz.2 (V.isOpen.interior_eq.symm ▸ h2 (ball_subset_closedBall hzq))
  · obtain ⟨w, hw, hwV⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ isOpen_ball hzq
    obtain ⟨n, hn⟩ := P211.exists_rat_mem (isOpen_ball.inter V.isOpen) ⟨w, hw, hwV⟩
    exact h2 n (ball_subset_closedBall hn.1) hn.2

theorem LayerFrame.closure {V : Window} {A : Layer} {c : ℝ} (h : LayerFrame V A c) :
    A.trace ⊆ closure (points V) := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, r, hr, hzq, hq⟩ := P211.exists_rat_ball (z := z) hε
  obtain ⟨n, hn, hnV⟩ := h.sub q r hr ⟨z, hz, hzq⟩
  refine ⟨_, hnV, ?_⟩
  rw [dist_comm]; exact hq (ball_subset_closedBall hn)

theorem measurableSet_layerFrame :
    MeasurableSet {x : (Window × Layer) × ℝ | LayerFrame x.1.1 x.1.2 x.2} := by
  have hV : Measurable fun x : (Window × Layer) × ℝ => x.1.1 := measurable_fst.comp measurable_fst
  have hA : Measurable fun x : (Window × Layer) × ℝ => x.1.2 := measurable_snd.comp measurable_fst
  have e : {x : (Window × Layer) × ℝ | LayerFrame x.1.1 x.1.2 x.2} =
      (⋂ i : ℕ, {x | CellIndex x.1.1 x.1.2 i →
        x.1.2.label i = x.2 - heightGap ∨ x.1.2.label i = x.2 + heightGap}) ∩
      (⋂ q : ℚ × ℚ, ⋂ r : ℚ, {x | 0 < r →
        ¬ (closedBall (MoT.S05M2.rpt q) (r : ℝ) ∩ x.1.2.trace).Nonempty →
          closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points x.1.1 ∨
            ∀ n, rationalPoint n ∈ closedBall (MoT.S05M2.rpt q) (r : ℝ) →
              rationalPoint n ∉ points x.1.1}) ∩
      (⋂ q : ℚ × ℚ, ⋂ r : ℚ, {x | 0 < r →
        (x.1.2.trace ∩ ball (MoT.S05M2.rpt q) (r : ℝ)).Nonempty →
          ∃ n, rationalPoint n ∈ ball (MoT.S05M2.rpt q) (r : ℝ) ∧
            rationalPoint n ∈ points x.1.1}) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.lab, h.bdry⟩, h.sub⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  refine ((MeasurableSet.iInter fun i => ?_).inter
    (MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => ?_)).inter
      (MeasurableSet.iInter fun q => MeasurableSet.iInter fun r => ?_)
  · have hl := (P202.measurable_label_apply i).comp hA
    refine (measurable_fst (P202.measurableSet_cellIndex i)).imp
      ((measurableSet_eq_fun hl ?_).union (measurableSet_eq_fun hl ?_)) <;> fun_prop
  · refine (MeasurableSet.const _).imp
      (MeasurableSet.imp (hA (P202.measurable_layer_hit_closedBall _ _)).compl ?_)
    refine (hV (MoT.S05M2.meas_sub (isCompact_closedBall _ _))).union ?_
    show MeasurableSet {x : (Window × Layer) × ℝ | ∀ n,
      rationalPoint n ∈ closedBall (MoT.S05M2.rpt q) (r : ℝ) →
        rationalPoint n ∉ points x.1.1}
    simp only [ofPred_forall]
    exact .iInter fun n => .iInter fun _ => (hV (P211.meas_mem_pt _)).compl
  · refine (MeasurableSet.const _).imp
      (MeasurableSet.imp (hA (P202.measurable_layer_hit isOpen_ball)) ?_)
    simp only [ofPred_exists]
    exact .iUnion fun n => (MeasurableSet.const _).inter (hV (P211.meas_mem_pt _))

theorem layerFrame_ae {V : Window} {c : ℝ} {F : Fld V → Layer}
    (hF : TwoValuedMap V c heightGap heightGap F) :
    ∀ᵐ T ∂gffLaw V (fun _ => c), LayerFrame V (F T) c := by
  have hp : AEMeasurable (fun T : Fld V => (T, F T)) (gffLaw V fun _ => c) :=
    (measurable_id.prodMk hF.1).aemeasurable
  filter_upwards [ae_of_ae_map hp hF.2.2.2.1] with T hT
  obtain ⟨hv, _, _, hl⟩ := hT
  refine ⟨hl, fun q r hr hn => ?_, fun q r hr hn => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨hc1, n, hn1, hn2⟩ := hc
    obtain ⟨w, hw, hwV⟩ := not_subset.1 hc1
    obtain ⟨u, hu, huf⟩ := P211.meets_frontier
      (convex_closedBall (MoT.S05M2.rpt q) (r : ℝ)).isPreconnected V.isOpen
        ⟨_, hn1, hn2⟩ ⟨w, hw, hwV⟩
    exact hn ⟨u, hu, hv.1 huf⟩
  · obtain ⟨w, hw, hwb⟩ := hn
    obtain ⟨u, hu, huV⟩ := mem_closure_iff.1 (hv.2.1 hw) _ isOpen_ball hwb
    exact P211.exists_rat_mem (isOpen_ball.inter V.isOpen) ⟨u, hu, huV⟩

theorem scalar_frame_meas (hs : TwoValuedFamilySpec twoValuedFamily) :
    ScalarPropertyMeas (fun E m h => LayerFrame E (halfLayer E m h) (m * heightGap)) := by
  intro U
  let f : Window × ℝ × Fld U → Window × ℝ × Fld U := fun y =>
    (y.1, y.2.1 * heightGap, y.2.2)
  have hf : Measurable f := by fun_prop
  have hm : MeasurableSet {y : Window × ℝ × Fld U |
      LayerFrame y.1 (P211.lay U heightGap heightGap (f y)) (y.2.1 * heightGap)} :=
    ((measurable_fst.prodMk ((P211.meas_lay hs U _ _).comp hf)).prodMk
      ((measurable_fst.comp measurable_snd).mul_const _)) measurableSet_layerFrame
  convert (measurable_fst (Lib.N25_1.measurableSet_le_window U)).inter hm using 1
  ext y
  exact and_congr_right fun hle => by
    change LayerFrame y.1 (halfLayer y.1 y.2.1 (restrictField y.1 y.2.2))
      (y.2.1 * heightGap) ↔
      LayerFrame y.1 (P211.lay U heightGap heightGap (f y)) (y.2.1 * heightGap)
    rw [show f y = (y.1, y.2.1 * heightGap, y.2.2) from rfl, P211.lay_of_le hle]
    rfl

theorem scalar_frame_ae (hs : TwoValuedFamilySpec twoValuedFamily) :
    ScalarPropertyAE (fun E m h => LayerFrame E (halfLayer E m h) (m * heightGap)) :=
  fun E hE m => layerFrame_ae
    (hs.1 E hE _ _ _ heightGap_pos heightGap_pos (by linarith [heightGap_pos]))

theorem scalar_dirichlet_meas : ScalarPropertyMeas (fun E _ _ => IsDirichletDomain E) :=
  fun U => (measurable_fst (Lib.N25_1.measurableSet_le_window U)).inter
    (measurable_fst P201.meas_dirichlet)

theorem scalar_dirichlet_ae : ScalarPropertyAE (fun E _ _ => IsDirichletDomain E) :=
  fun _ hE _ => ae_of_all _ fun _ => hE

end CriticalFK.P221

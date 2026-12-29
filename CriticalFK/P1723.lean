import CriticalFK.P1723Piece
import CriticalFK.P650Plan

/-! P1723: **`P650.Gap7`**: the nested loops in the random charts of the pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1723
open S44 (levelLaw cutConst)
open P650 (Smp law pc cht fld nst step dpt past Fits)

/-- The values of the chart of a piece on the dense sequence. -/
def vals (n : ℕ) (w : Smp) : ℕ → ℂ := fun i => (step w).shut n (dpt i)

theorem vals_ok {w : Smp} (h : ∀ n c, pc w n = some c → Fits w n c) (n : ℕ) : Vals dpt (vals n w) (cht w n) := by
  have k : MoT.Conf (cht w n) dWin dWin ∧ ContinuousOn (cht w n) (Metric.closedBall 0 1) := by
    cases hc : pc w n with
    | some c => exact ⟨(h n c hc).conf, (h n c hc).cont⟩
    | none =>
      have e : cht w n = id := by unfold P650.cht; rw [hc]
      rw [e]; exact ⟨⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩, continuousOn_id⟩
  refine ⟨k.1, k.2, fun i => ?_⟩
  show P650.shutOf (cht w n) (dpt i) = _
  unfold P650.shutOf
  rw [dite_eq_left k.2]; rfl

theorem dpt_dense : DenseRange dpt := @TopologicalSpace.denseRange_denseSeq S07.ClosedDisk _ _ ⟨⟨0, by simp⟩⟩

/-- The field of a piece is a free field which is independent of the chart. -/
theorem pair_law (hR : P650.Roots) (hC : P650.ChartsMeas) (hA : P650.FreshAll) (n : ℕ) (b : ℝ) :
    law.map (fun w => (vals n w, sg b (fld w n))) = (law.map (vals n)).prod (levelLaw b) := by
  have aP := P650.past_meas hR hC
  have aF : AEMeasurable P650.fld law := AEMeasurable.of_eval hC.1
  have pX : IsProbabilityMeasure (law.map past) := (Measure.isProbabilityMeasure_map_iff aP).2 inferInstance
  have m1 : Measurable fun p : (S07.CornerPath × (ℕ → S05.D)) × (ℕ → ℕ → ℂ) => p.2 n := (measurable_pi_apply n).comp measurable_snd
  have m2 : Measurable fun u : ℕ → Fld dWin => sg b (u n) := (P38.fieldHeightEquiv dWin b).measurable.comp (measurable_pi_apply n)
  have e2 : (Measure.infinitePi fun _ : ℕ => levelLaw 0).map (fun u : ℕ → Fld dWin => sg b (u n)) = levelLaw b := by
    have h := P38.gff_map_fieldHeightEquiv (U := dWin) (P201.adm P465.bd) 0 b
    rw [zero_add] at h
    have h0 : (Measure.infinitePi fun _ : ℕ => levelLaw 0).map (fun u : ℕ → Fld dWin => u n) = levelLaw 0 :=
      Measure.infinitePi_map_eval (fun _ : ℕ => levelLaw 0) n
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (congrArg (Measure.map (P38.fieldHeightEquiv dWin b)) h0)
    rw [Measure.map_map (P38.fieldHeightEquiv dWin b).measurable (measurable_pi_apply n)]; rfl
  have e1 : law.map (vals n) = (law.map past).map fun p => p.2 n := (AEMeasurable.map_map_of_aemeasurable m1.aemeasurable aP).symm
  have key := congrArg (Measure.map (Prod.map (fun p : (S07.CornerPath × (ℕ → S05.D)) × (ℕ → ℕ → ℂ) => p.2 n) fun u : ℕ → Fld dWin => sg b (u n))) hA
  rw [AEMeasurable.map_map_of_aemeasurable (m1.prodMap m2).aemeasurable (aP.prodMk aF), ← Measure.map_prod_map _ _ m1 m2, e2, ← e1] at key
  exact key

/-- An almost sure property of a free field holds for the field of every piece. -/
theorem fld_all (hR : P650.Roots) (hC : P650.ChartsMeas) (hA : P650.FreshAll) (n : ℕ) {p : Fld dWin → Prop} (h : ∀ᵐ k ∂levelLaw 0, p k) :
    ∀ᵐ w ∂law, p (fld w n) := by
  have aV : AEMeasurable (vals n) law := AEMeasurable.of_eval fun i => hC.2 n (dpt i)
  have pV : IsProbabilityMeasure (law.map (vals n)) := (Measure.isProbabilityMeasure_map_iff aV).2 inferInstance
  have e : law.map (fun w => fld w n) = levelLaw 0 := by
    have h1 := congrArg (Measure.map Prod.snd) (pair_law hR hC hA n 0)
    simp only [sg_zero] at h1
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (aV.prodMk (hC.1 n)), ← Measure.snd, Measure.snd_prod] at h1
    exact h1
  rw [← e] at h
  exact ae_of_ae_map (hC.1 n) h

theorem const_mem (c : S05.PinchDisk S05.D) : cutConst 0 c ∈ ({0, 0 - 2 * S10.heightGap, 0 + 2 * S10.heightGap} : Set ℝ) := by
  unfold S44.cutConst; split_ifs <;> simp

/-- **`P650.Gap7`.** -/
theorem Gap7_of : CriticalFK.P650.Gap7 := by
  intro hR hFit hC hA
  have hU : S43.U6_1a := P201.U6_1a_new
  have := P650.standard_smp
  have aJ : AEMeasurable (fun w : Smp => w.1.2.2) law := measurable_fst.snd.snd.aemeasurable
  have hne : Nonempty Smp := (inferInstance : IsProbabilityMeasure law).neZero |> fun _ => law.nonempty_of_neZero
  unfold P650.Nests
  refine ae_all_iff.2 fun n => ?_
  have aV : AEMeasurable (vals n) law := AEMeasurable.of_eval fun i => hC.2 n (dpt i)
  have pV : IsProbabilityMeasure (law.map (vals n)) := (Measure.isProbabilityMeasure_map_iff aV).2 inferInstance
  obtain ⟨f, hf, mf, hfe⟩ := family dpt_dense aV (ch := fun w => cht w n) (hFit.mono fun w hw => vals_ok hw n)
  -- the field in the chart is the fresh field and a constant
  have hT : ∀ᵐ w ∂law, ∀ c, pc w n = some c → pl (f (vals n w)) w.1.2.2 = sg (cutConst 0 c) (fld w n) := by
    filter_upwards [hFit, hfe] with w h1 h2 c hc
    have e : fld w n = pullAdd dWin (cht w n) (fun _ => -cutConst 0 c) w.1.2.2 := by unfold P650.fld; rw [hc]
    rw [e, pl_const (h1 n c hc).conf, sg_sg, neg_add_cancel, sg_zero, pl_congr h2]
  have hid : ∀ᵐ w ∂law, pc w n = none → EqOn (f (vals n w)) id (points dWin) := by
    filter_upwards [hfe] with w h2 hc
    have e : cht w n = id := by unfold P650.cht; rw [hc]
    rwa [e] at h2
  have hgood : ∀ b : ℝ, ∀ᵐ w ∂law, Good (f (vals n w)) b (fix b (pl (f (vals n w)) w.1.2.2) w.1.2.2 (fld w n)) := by
    intro b
    have mX : Measurable fun q : (ℕ → ℂ) × Fld dWin × Fld dWin => fix b (pl (f q.1) q.2.1) q.2.1 q.2.2 :=
      meas_fix b ((P475.meas_pull hf mf).comp (measurable_fst.prodMk measurable_snd.fst)) measurable_snd.fst measurable_snd.snd
    refine random hU hf mf aV (mX.comp_aemeasurable (aV.prodMk (aJ.prodMk (hC.1 n))))
      ((P38.fieldHeightEquiv dWin b).measurable.comp_aemeasurable (hC.1 n)) (pair_law hR hC hA n b) ?_
    filter_upwards [hT, hid] with w h1 h2
    refine pl_fix (hf _) b ?_
    cases hc : pc w n with
    | none => exact Or.inl (h2 hc)
    | some c => exact Or.inr ⟨_, h1 c hc⟩
  have hcount : ({0, 0 - 2 * S10.heightGap, 0 + 2 * S10.heightGap} : Set ℝ).Countable := (Set.toFinite _).countable
  filter_upwards [(ae_ball_iff hcount).2 fun b _ => hgood b, (ae_ball_iff hcount).2 fun b _ => fld_all hR hC hA n (P475.ae_shift hU b), hT, hfe, hFit,
    fld_all hR hC hA n (P650.nst_spec.2.2), fld_all hR hC hA n (P38.ae_childClosureInside hU.1 P465.dom_disk 0)] with w h1 h2 h3 h4 h5 h6 h7 c hc
  have k := h1 _ (const_mem c)
  rw [h3 c hc, fix_eq] at k
  exact piece (hf _) (h5 n c hc).conf h4 k (h3 c hc) (h2 _ (const_mem c)) h6.1 h7

end CriticalFK.P1723

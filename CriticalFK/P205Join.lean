import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N79_1RulBay

/-! P205: joining two curves is Borel, also where the ends do not match. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
namespace CriticalFK.P205

/-- A continuous curve can only follow the two halves if the ends match. -/
theorem join_match {a b : Curve} {p : RawCurve} (hp : ∀ u, p u = N1_1J.joinF a b u) :
    a.finish = b.start := by
  let g : ℝ → Sph := fun t => p (projIcc 0 1 zero_le_one t)
  have hg : Continuous g := p.continuous.comp continuous_projIcc
  have hgj : ∀ t ∈ Icc (0:ℝ) 1, g t = N1_1J.joinF a b t := fun t ht => by
    show p _ = _
    rw [projIcc_of_mem zero_le_one ht, hp]
  have h1 : Tendsto g (𝓝[>] (1/2)) (𝓝 (g (1/2))) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : g (1/2) = a.finish := by
    rw [hgj _ (by norm_num)]
    unfold N1_1J.joinF
    rw [ite_eq_left le_rfl]
    norm_num
    rfl
  have hc : Continuous fun t : ℝ => b.run (2 * t - 1) :=
    (N17_2Window.continuous_run b).comp (by fun_prop)
  have h3 : Tendsto (fun t : ℝ => b.run (2 * t - 1)) (𝓝[>] (1/2)) (𝓝 (b.run 0)) := by
    have h := hc.tendsto (1/2)
    have e : (2 : ℝ) * (1/2) - 1 = 0 := by norm_num
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h4 : g =ᶠ[𝓝[>] (1/2)] fun t : ℝ => b.run (2 * t - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (show (1/2 : ℝ) < 1 by norm_num)] with t ht
    rw [hgj t ⟨by linarith [ht.1], ht.2.le⟩]
    unfold N1_1J.joinF
    rw [ite_eq_right (not_le.2 ht.1)]
  rw [← h2]
  exact tendsto_nhds_unique h1 (h3.congr' h4.symm)

theorem join_mismatch {a b : Curve} (h : a.finish ≠ b.start) :
    a.join b = Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False) := by
  rw [N1_1J.join_eq]
  unfold Curve.ofFun
  congr 2
  funext p
  exact propext ⟨fun hp => h (join_match hp), False.elim⟩

theorem measurable_join : Measurable fun q : Curve × Curve => q.1.join q.2 := by
  classical
  let : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
  have : BorelSpace Sph := ⟨rfl⟩
  have hs : Measurable fun c : Curve => c.start := N1_1.measurable_run 0
  have hf : Measurable fun c : Curve => c.finish := N1_1.measurable_run 1
  have hS : MeasurableSet {q : Curve × Curve | q.1.finish = q.2.start} :=
    measurableSet_eq_fun (hf.comp measurable_fst) (hs.comp measurable_snd)
  have e : (fun q : Curve × Curve => q.1.join q.2) = fun q =>
      if q.1.finish = q.2.start then N1_1J.joinC q
      else Curve.ofRaw (Classical.epsilon fun _ : RawCurve => False) := by
    funext q
    split_ifs with h
    · exact (N1_1J.joinC_eq_join h).symm
    · exact join_mismatch h
  rw [e]
  exact Measurable.ite hS N1_1J.measurable_joinC measurable_const

end CriticalFK.P205

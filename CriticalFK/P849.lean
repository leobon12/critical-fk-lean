import CriticalFK.P849Time
import CriticalFK.P849Conv
import CriticalFK.P604Plan

/-! P849: `P604.Gap6`, the field `below γ l` converges in probability as `γ → 2`, for almost every height. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P849
open S49 P604

theorem ev_sub : ∀ᶠ γ in 𝓝[<] (2 : ℝ), S04.Subcritical γ := by
  have h : √(8 / 3 : ℝ) < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  filter_upwards [Ioo_mem_nhdsLT h] with γ hγ using hγ

theorem tendsto_Q : Tendsto Q (𝓝[<] (2 : ℝ)) (𝓝 (Q 2)) := by
  have h : ContinuousAt Q 2 := by
    unfold MoT.Q QuantumZipper.Qc
    fun_prop (disch := norm_num)
  exact h.tendsto.mono_left nhdsWithin_le_nhds

theorem tendsto_dr : Tendsto dr (𝓝[<] (2 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ev_sub.mono fun γ h => dr_pos h⟩
  have h := tendsto_Q.sub (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (2 : ℝ)) (s := Iio 2)))
  rw [Q_two, sub_self] at h
  exact h

/-- Almost surely, on a subsequence, the path does not come back late. -/
theorem late_subseq (M : ℝ) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] (0 : ℝ))) : ∃ ns : ℕ → ℕ, Tendsto ns atTop atTop ∧
    ∀ᵐ w ∂twoLaw, ∀ᶠ i in atTop, w ∉ late (a (ns i)) M (tm (a (ns i))) := by
  have h := (tendsto_late M).comp ha
  have h1 : ∀ i : ℕ, ∃ n ≥ i, twoLaw (late (a n) M (tm (a n))) ≤ (2⁻¹ : ℝ≥0∞) ^ i := fun i =>
    ((eventually_ge_atTop i).and (h.eventually (ge_mem_nhds (ENNReal.pow_pos (by simp) i)))).exists
  choose ns h2 h3 using h1
  refine ⟨ns, tendsto_atTop_mono h2 tendsto_id, ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h3))⟩
  rw [ENNReal.tsum_geometric]
  simp

/-- **`P604.Gap6`.** -/
theorem Gap6_of : P604.Gap6 := by
  intro hP hU _ l hl
  have hc := cont_rad hU
  have hL : ∀ (w : Two) (a b t : ℝ), |dfc a w t - dfc b w t| ≤ |a - b| * |t| := fun w a b t => hU.2.2.2.1 (w.1, w.2, 0) a b t
  refine ⟨fun γ hγ => ?_, fun φ => ?_⟩
  · exact below_meas hU measurable_endT (hP.1 γ hγ).1 measurable_fst (measurable_snd.comp measurable_snd)
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd) (Measure.quasiMeasurePreserving_fst.ae hc)
  filter_upwards [ae_height, ae_restrict_mem measurableSet_Ioi] with M hM hM0
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : Two × PField → Two) (twoLaw.prod halfLat) twoLaw := Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (Prod.snd : Two × PField → PField) (twoLaw.prod halfLat) halfLat := Measure.quasiMeasurePreserving_snd
  refine inMeasure_of_subseq ?_ fun u hu => ?_
  · filter_upwards [ev_sub] with γ hγ
    have h := below_meas (l := l) hU measurable_endT (hP.1 γ (Or.inl hγ)).1 (P := twoLaw.prod halfLat)
      (M := fun _ => M) measurable_fst measurable_const q2 (q1.ae hc)
    exact ((Lib.N2_3R.measurable_fld_iff.1 measurable_id φ).comp_aemeasurable h).aestronglyMeasurable
  obtain ⟨n1, h1, h2⟩ := (hP.2.1.comp hu).exists_seq_tendsto_ae
  have hu1 := hu.comp h1.tendsto_atTop
  obtain ⟨n2, h3, h4⟩ := late_subseq M (tendsto_dr.comp hu1)
  have hv := hu1.comp h3
  refine ⟨n1 ∘ n2, h1.tendsto_atTop.comp h3, ?_⟩
  have hup : ∀ᵐ w ∂twoLaw, P616.Up w := P616.ae_up
  filter_upwards [q1.ae hc, q1.ae hup, q1.ae hM, q1.ae h4, q2.ae h2, q2.ae (hP.1 2 (Or.inr rfl)).2] with x a1 a2 a3 a4 a5 a6
  have b1 := tendsto_endT a2 (fun a t => by have := hL x.1 a 0 t; rwa [sub_zero] at this) hM0 a3 (tendsto_dr.comp hv) a4
  have b2 : 0 < (perim 2 x.2).toReal := ENNReal.toReal_pos a6.1.ne' a6.2.ne
  have b0 : Tendsto (fun i => (perim (u (n1 (n2 i))) x.2).toReal) atTop (𝓝 (perim 2 x.2).toReal) := a5.comp h3
  have b3 := ((tendsto_const_nhds (x := l)).div b0 b2.ne').log (div_pos hl b2).ne'
  have b4 : Tendsto (fun i => 2 / u (n1 (n2 i))) atTop (𝓝 (2 / 2)) :=
    tendsto_const_nhds.div (hv.mono_right nhdsWithin_le_nhds) two_ne_zero
  have b5 : Tendsto (fun i => dr (u (n1 (n2 i)))) atTop (𝓝 (dr 2)) := by
    rw [dr_two]; exact (tendsto_dr.comp hv).mono_right nhdsWithin_le_nhds
  have b6 : Tendsto (fun i => Q (u (n1 (n2 i)))) atTop (𝓝 (Q 2)) := tendsto_Q.comp hv
  rw [← endT_zero, ← dr_two] at b1
  have b7 := ((rad_test a1 (hL x.1) φ).tendsto _).comp (((b4.mul b3).add_const M).prodMk_nhds (b5.prodMk_nhds (b1.prodMk_nhds b6)))
  simp only [below_eq, S03S2.add_app]
  exact b7.const_add _

end CriticalFK.P849

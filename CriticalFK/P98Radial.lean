import CriticalFK.P90Strip
import CriticalFK.P98Power
import MoT.S13WA

/-! P98: the radial path of the disk as a function of the drift: joint measurability and convergence. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise)

theorem drift_two : drift 2 = 0 := by unfold drift Q QuantumZipper.Qc; norm_num

theorem measurable_Q : Measurable Q := by
  unfold Q QuantumZipper.Qc
  exact (measurable_const.div measurable_id).add (measurable_id.div_const _)

theorem measurable_drift : Measurable drift := measurable_Q.sub measurable_id

theorem continuousAt_Q : ContinuousAt Q 2 := by
  unfold Q QuantumZipper.Qc
  exact (continuousAt_const.div continuousAt_id (by norm_num)).add (continuousAt_id.div_const _)

theorem Q_tendsto : Tendsto Q (𝓝[<] (2 : ℝ)) (𝓝 (Q 2)) := continuousAt_Q.tendsto.mono_left nhdsWithin_le_nhds

theorem drift_tendsto : Tendsto drift (𝓝[<] (2 : ℝ)) (𝓝 0) := by
  have h : ContinuousAt drift 2 := continuousAt_Q.sub continuousAt_id
  have := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 2))
  rwa [drift_two] at this

theorem measurable_hat_joint : Measurable fun p : ℝ × TwoSided × ℝ => hat 2 p.1 p.2.1 p.2.2 := by
  have h (i : Fin 3) : Measurable fun p : (ℝ × (Fin 3 → MoT.HalfPath)) × ℝ≥0 => p.1.2 i p.2 := by
    have hg : Measurable fun p : (ℝ × (Fin 3 → MoT.HalfPath)) × ℝ≥0 => (p.1.2 i, p.2) :=
      ((measurable_pi_apply i).comp measurable_fst.snd).prodMk measurable_snd
    exact measurable_eval_path.comp hg
  have ht : Measurable fun p : (ℝ × (Fin 3 → MoT.HalfPath)) × ℝ≥0 => (p.2 : ℝ) := measurable_coe_nnreal_real.comp measurable_snd
  have hc : Measurable fun p : (ℝ × (Fin 3 → MoT.HalfPath)) × ℝ≥0 => condPos 2 p.1.1 p.1.2 p.2 := by
    unfold condPos
    exact ((((((h 0).const_mul _).add (measurable_fst.fst.mul ht)).pow_const 2).add
      (((h 1).pow_const 2).const_mul 2)).add (((h 2).pow_const 2).const_mul 2)).sqrt
  have hs : Measurable fun p : ℝ × TwoSided × ℝ => p.2.2 := measurable_snd.snd
  unfold hat
  refine Measurable.ite (measurableSet_le measurable_const hs) ?_ ?_
  · exact (hc.comp ((measurable_fst.prodMk measurable_snd.fst.snd.snd).prodMk hs.real_toNNReal)).neg
  · exact (hc.comp ((measurable_fst.prodMk measurable_snd.fst.snd.fst).prodMk hs.neg.real_toNNReal)).neg

theorem hat_lip (a : ℝ) (b : TwoSided) (t : ℝ) : |hat 2 a b t - hat 2 0 b t| ≤ |a| * |t| := by
  have e : ∀ x y : ℝ, |(-x) - (-y)| = |x - y| := fun x y => by rw [neg_sub_neg, abs_sub_comm]
  unfold hat
  split_ifs with ht
  · rw [e]
    simpa only [Real.coe_toNNReal _ ht, abs_of_nonneg ht] using S13W.abs_condPos_sub (v := 2) zero_le_two a b.2.2 t.toNNReal
  · have ht' : 0 ≤ -t := by linarith
    rw [e]
    simpa only [Real.coe_toNNReal _ ht', abs_of_neg (lt_of_not_ge ht)] using
      S13W.abs_condPos_sub (v := 2) zero_le_two a b.2.1 (-t).toNNReal

instance : IsProbabilityMeasure stripNoiseLaw := by unfold stripNoiseLaw; infer_instance

theorem hat_continuous : ∀ᵐ ω ∂stripNoiseLaw, ∀ a, Continuous (hat 2 a ω.1) := by
  filter_upwards [SRO3.ae_good_sample latH] with ω hω a
  exact (SRO3.hat_good zero_le_two a hω).1

/-- A supremum with a deterministic bound which goes to zero. -/
theorem sup_small {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {K : Set ℂ} {w : ℝ → Ω → ℂ → ℝ} {c : ℝ → ℝ}
    (hc : Tendsto c (𝓝[<] (2 : ℝ)) (𝓝 0)) (h0 : ∀ γ, 0 ≤ c γ) (h : ∀ γ ω, ∀ z ∈ K, |w γ ω z| ≤ c γ) :
    S04.InProbability P (𝓝[<] (2 : ℝ)) (fun γ ω => S04.compactSup K (w γ ω)) (fun _ => 0) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.eventually (gt_mem_nhds hε)] with γ hγ
  symm
  convert measure_empty (μ := P)
  refine eq_empty_of_forall_notMem fun ω hω => ?_
  have h1 : S04.compactSup K (w γ ω) ≤ c γ := Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact h γ ω z hz) (h0 γ)
  have h2 : 0 ≤ S04.compactSup K (w γ ω) := Real.sSup_nonneg (by rintro _ ⟨z, hz, rfl⟩; exact abs_nonneg _)
  have h3 : ε < |S04.compactSup K (w γ ω) - 0| := hω
  rw [sub_zero, abs_of_nonneg h2] at h3
  linarith

theorem inProb_congr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {l : Filter ℝ} {X X' : ℝ → Ω → ℝ} {Y Y' : Ω → ℝ}
    (h : S04.InProbability P l X Y) (hX : ∀ᶠ t in l, X t =ᵐ[P] X' t) (hY : Y =ᵐ[P] Y') : S04.InProbability P l X' Y' :=
  inProb_iff.2 ((inProb_iff.1 h).congr' hX hY)

end CriticalFK.P98

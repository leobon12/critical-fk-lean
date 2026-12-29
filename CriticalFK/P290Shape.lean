import CriticalFK.P283Main
import CriticalFK.P291Bulk

/-! P290, 21: along a subsequence the disks converge for almost every noise: field, boundary measure, lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open CriticalFK.S04 (finiteVersion boundaryScale)
open CriticalFK.P283 (disc)
open CriticalFK.P99 (Conv)

/-- **Convergence of the disks**, for one sample. -/
structure Tr (γ : ℕ → ℝ) (h : ℕ → HField) (h₀ : HField) : Prop where
  conv : Conv h h₀
  disc : Tendsto (fun n => finiteVersion (P283.disc (γ n) (h n))) atTop (𝓝 (finiteVersion (P283.disc 2 h₀)))
  good : ∀ n, P285.Good (γ n) (h n)
  good₀ : P285.Good 2 h₀
  nice : P291.Nice h₀

theorem Tr.sub {γ : ℕ → ℝ} {h : ℕ → HField} {h₀ : HField} (H : Tr γ h h₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tr (fun n => γ (φ n)) (fun n => h (φ n)) h₀ :=
  ⟨fun ψ => (H.conv ψ).comp hφ, H.disc.comp hφ, fun n => H.good _, H.good₀, H.nice⟩

theorem Tr.len {γ : ℕ → ℝ} {h : ℕ → HField} {h₀ : HField} (H : Tr γ h h₀) (s : Side) : Tendsto (fun n => len (γ n) s (h n)) atTop (𝓝 (len 2 s h₀)) :=
  P283.len_tendsto H.good H.good₀ H.disc s

theorem shape_conv {θ : ℕ → ℝ} (hN : ∀ n, NearBelow (θ n)) (hθ : Tendsto θ atTop (𝓝 2)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ ω ∂noise, Tr (fun n => θ (ms n)) (fun n => beadShape (θ (ms n)) 2 ω) (beadShape 2 2 ω) := by
  have hW : BeadW (fun _ => (2 : ℝ)) := Or.inl rfl
  have hn : ∀ n, Near (θ n) := fun n => ⟨(hN n).1, (hN n).2.le⟩
  obtain ⟨g, hg, -, H⟩ := P283.pack P149.local_chaos 1
  obtain ⟨φ, hφ, h1⟩ := extraction_of_eventually_atTop (hθ.eventually (lt_mem_nhds hg.2))
  have hu : ∀ n, θ (φ n) ∈ Ioo g 2 := fun n => ⟨h1 n, (hN _).2⟩
  have hu2 : Tendsto (fun n => θ (φ n)) atTop (𝓝 2) := hθ.comp hφ.tendsto_atTop
  have hc : Tendsto (fun n => P283.dr (fun _ => 2) (θ (φ n))) atTop (𝓝 (P283.dr (fun _ => 2) 2)) := (P283.dr_cont hW).tendsto.comp hu2
  obtain ⟨ms, hms, h2⟩ := H _ hu hu2 _ _ (fun n => P283.dr_mem hW (hn _)) hc
  refine ⟨φ ∘ ms, hφ.comp hms, ?_⟩
  have hF : ∀ᵐ ω ∂S04.stripNoiseLaw, ∀ n, P283.Fine (θ (φ n)) (P283.dr (fun _ => 2) (θ (φ n))) ω := ae_all_iff.2 fun n =>
    P283.fine_ae hW (hn _) (h2.mono fun ω h => h.1 n)
  filter_upwards [h2, hF, P283.fine_ae hW P283.near_two (P283.fin_two hW), P98.hat_continuous, P291.nice_shape 2] with ω a b c e f
  have hbt : Tendsto (fun n => boundaryScale (θ (φ (ms n)))) atTop (𝓝 (boundaryScale 2)) :=
    P283.scale_within.comp (tendsto_nhdsWithin_iff.2 ⟨hu2.comp hms.tendsto_atTop, Eventually.of_forall fun n => (hn _).2⟩)
  have es : ∀ γ : ℝ, beadShape γ 2 ω = P283.hl (P283.dr (fun _ => 2) γ) γ ω := fun γ => P283.beadShape_eq γ 2 ω
  refine ⟨?_, ?_, fun n => ?_, ?_, f⟩
  · have := P99.conv_chg S06P9.conf_log (hu2.comp hms.tendsto_atTop) two_ne_zero (P283.st_conv e (hc.comp hms.tendsto_atTop))
    simp only [Function.comp_def, fun n => (b (ms n)).back, c.back] at this
    simp only [es]; exact this
  · simp only [es, P283.disc_hl, P283.fv_smul (P283.scale_pos P283.near_two), fun n => P283.fv_smul (P283.scale_pos (hn n))]
    exact ((continuous_real_toNNReal.tendsto _).comp hbt).smul a.2.2.2.2
  · rw [es]; exact (b (ms n)).len
  · rw [es]; exact c.len

theorem disc_shift (γ : ℝ) (h : HField) (c : ℝ) : P283.disc γ (shift h c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • P283.disc γ h := by
  unfold P283.disc
  rw [P285.lenM_shift, Measure.map_smul _ P283.meas_bdm.aemeasurable]

/-- The left length is prescribed. -/
theorem Tr.setLen {γ : ℕ → ℝ} (lim : Tendsto γ atTop (𝓝 2)) {h : ℕ → HField} {h₀ : HField} (H : Tr γ h h₀) {l : ℝ} (hl : 0 < l) :
    Tr γ (fun n => S41.setLen (γ n) .left l (h n)) (S41.setLen 2 .left l h₀) := by
  have hR : Tendsto (fun n => (S41.len (γ n) .left (h n)).toReal) atTop (𝓝 (S41.len 2 .left h₀).toReal) :=
    (ENNReal.tendsto_toReal (H.good₀ .left).2.ne).comp (H.len .left)
  have hp : 0 < (S41.len 2 .left h₀).toReal := ENNReal.toReal_pos (H.good₀ .left).1.ne' (H.good₀ .left).2.ne
  have hk : Tendsto (fun n => 2 / γ n * Real.log (l / (S41.len (γ n) .left (h n)).toReal)) atTop
      (𝓝 (2 / 2 * Real.log (l / (S41.len 2 .left h₀).toReal))) :=
    (tendsto_const_nhds.div lim two_ne_zero).mul ((tendsto_const_nhds.div hR hp.ne').log (div_pos hl hp).ne')
  have he : Tendsto (fun n => Real.exp (γ n / 2 * (2 / γ n * Real.log (l / (S41.len (γ n) .left (h n)).toReal)))) atTop
      (𝓝 (Real.exp (2 / 2 * (2 / 2 * Real.log (l / (S41.len 2 .left h₀).toReal))))) := (Real.continuous_exp.tendsto _).comp ((lim.div_const 2).mul hk)
  unfold S41.setLen
  refine ⟨fun φ => ?_, ?_, fun n => (H.good n).shift _, H.good₀.shift _, P291.nice_shift.2 H.nice⟩
  · simp only [P02.shift_apply]
    exact (H.conv φ).add (hk.mul_const _)
  · simp only [disc_shift, P283.fv_smul (Real.exp_pos _)]
    exact ((continuous_real_toNNReal.tendsto _).comp he).smul H.disc

end CriticalFK.P290

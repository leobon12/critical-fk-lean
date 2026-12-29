import CriticalFK.P459Two
import CriticalFK.P459Fam

/-! # P459, part 9: `Q11_corner` from one side -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P459
open S42

/-- A property of almost every bridge holds for both sides of almost every sample of `cornerMix`. -/
theorem ae_sides {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {μ : Measure SidePath} {M : ℝ × ℝ → Measure SidePath}
    (hm : Masses n1 n3 c) (hM : IsBridge n1 μ M) {k : ℝ≥0∞} (hk : k < ⊤) (h : PairLaw n1 M k) (P : Pt → Prop)
    (hP : ∀ᵐ q ∂bridgeLaw n1 M, P q) : ∀ᵐ q ∂cornerMix, ∀ s, P (smp s q) := by
  let E : Set Pt := toMeasurable (bridgeLaw n1 M) {q | ¬ P q}
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have h0 : bridgeLaw n1 M E = 0 := (measure_toMeasurable _).trans hP
  have hi : Measurable (E.indicator (1 : Pt → ℝ≥0∞)) := measurable_one.indicator hE
  obtain ⟨z1, z2⟩ := two_null hm.meas1 hM hE h0
  have l := (sides_law hm hM hk h (F := fun p => E.indicator 1 p.1) (hi.comp measurable_fst)).trans (by rw [z1, mul_zero])
  have r := (sides_law hm hM hk h (F := fun p => E.indicator 1 p.2) (hi.comp measurable_snd)).trans (by rw [z2, mul_zero])
  have l' := (lintegral_eq_zero_iff (hi.comp (measurable_smp .left))).1 l
  have r' := (lintegral_eq_zero_iff (hi.comp (measurable_smp .right))).1 r
  have out : ∀ x : Pt, E.indicator (1 : Pt → ℝ≥0∞) x = 0 → P x := fun x hx => by
    by_contra hc
    have : x ∈ E := subset_toMeasurable _ _ hc
    rw [indicator_of_mem this] at hx
    exact one_ne_zero hx
  filter_upwards [l', r'] with q h1 h2 s
  cases s
  exacts [out _ h1, out _ h2]

/-- **`Q11_corner` from one side**: `h4` is what `Q11_nest` and `Q11_shrink` give together. -/
theorem corner_core (h1 : Q11_masses) (h2 : Q11_bridge) (h3 : Q11_pair) (h5 : Q10_exist)
    (h4 : ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (μ : Measure SidePath) (M : ℝ × ℝ → Measure SidePath)
      (Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))), Masses n1 n3 c → IsCauchySide μ → Harmonic n1 μ → IsBridge n1 μ M →
      IsChainKernel n1 n3 Q → IsBeadKernel n3 B → ∃ N : (ℝ × ℝ) × SidePath → Nest,
        Family n1 Q B (bridgeLaw n1 M) (fun (_ : Unit) q => q.1.1) (fun q => q.1.2) (fun _ => N) ∧
        ∀ᵐ q ∂bridgeLaw n1 M, Canonical (N q) ∧ Fills (N q) ∧ Shrinks (N q) ∧ Traces (N q) (onLine q.2.val)) :
    Q11_corner := by
  obtain ⟨n1, n3, ⟨c, hm⟩, hh⟩ := h1
  obtain ⟨μ, hμ⟩ := exists_cauchySide
  have hH := hh μ hμ
  obtain ⟨M, hM⟩ := h2 n1 n3 c μ hm hμ hH
  obtain ⟨k, hk0, hk, hpair⟩ := h3 n1 n3 c μ M hm hμ hH hM
  have hP : PairLaw n1 M k := hpair
  obtain ⟨Q, B, hQ, hB⟩ := h5 n1 n3 c hm
  obtain ⟨N, hF, hN⟩ := h4 n1 n3 c μ M Q B hm hμ hH hM hQ hB
  have hNm : AEMeasurable N (bridgeLaw n1 M) := (measurable_pi_apply ()).comp_aemeasurable hF.meas.snd
  let N' : Pt → Nest := hNm.mk N
  have e : N =ᵐ[bridgeLaw n1 M] N' := hNm.ae_eq_mk
  have hF' : Family n1 Q B (bridgeLaw n1 M) (fun (_ : Unit) q => q.1.1) (fun q => q.1.2) (fun _ => N') := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hF.meas.congr (e.mono fun q hq => Prod.ext rfl (funext fun _ => hq))
    · filter_upwards [hF.top, e] with q h hq; rwa [← hq]
    · filter_upwards [hF.dead, e] with q h hq; rwa [← hq]
    · obtain ⟨d, d0, d1, hd⟩ := hF.root
      refine ⟨d, d0, d1, fun G F hG hf => (lintegral_congr_ae ?_).trans (hd G F hG hf)⟩
      filter_upwards [e] with q hq; simp only [hq]
    · intro n S hS f G hf hG
      refine (lintegral_congr_ae ?_).trans ((hF.step n S hS f G hf hG).trans (lintegral_congr_ae ?_))
      · filter_upwards [e] with q hq; simp only [hq]
      · filter_upwards [e] with q hq; simp only [hq]
  have hN' : ∀ᵐ q ∂bridgeLaw n1 M, Canonical (N' q) ∧ Fills (N' q) ∧ Shrinks (N' q) ∧ Traces (N' q) (onLine q.2.val) := by
    filter_upwards [hN, e] with q h hq; rwa [← hq]
  refine ⟨n1, n3, c, Q, B, fun s q => N' (smp s q), hm, hQ, hB, ?_, ?_⟩
  · exact family_two hm.meas1 hM hQ.meas hB.meas hNm.measurable_mk hF' hk0 hk (fun F hf => sides_law hm hM hk hP hf)
      (fun G g hG hg => two_prod hm.meas1 hM hG hg) (ae_sides hm hM hk hP)
  · filter_upwards [ae_sides hm hM hk hP _ hN'] with q hq s
    obtain ⟨a, b, c, d⟩ := hq s
    exact ⟨a, b, c, by rw [← onLine_sideOf]; exact d⟩

end CriticalFK.P459

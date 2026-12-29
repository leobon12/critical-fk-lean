import CriticalFK.F01DiskTransitions
import CriticalFK.F01NormalFamily
import CriticalFK.F01Diagonal

/-! A common subsequence of normalized disk charts, with univalent local limits. -/

noncomputable section
open Set Metric Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing.DiskExhaustion
variable {n : ℕ} {P : SidePairing n} {q : P.Space} {U : Set P.Space}
  (E : P.DiskExhaustion q U)

theorem exists_normalized_limits (S : P.Space ≃ₜ Sph) :
    ∃ (t : ℕ → ℕ) (f : ℕ → ℂ → ℂ), StrictMono t ∧ ∀ k,
      DifferentiableOn ℂ (f k) (ball 0 1) ∧ InjOn (f k) (ball 0 1) ∧
      f k 0 = 0 ∧ deriv (f k) 0 = (E.coefficient k)⁻¹ ∧
      TendstoLocallyUniformlyOn
        (fun m => E.normalizedTransition k (max k (t m))) (f k) atTop (ball 0 1) := by
  let Q (k : ℕ) (t : ℕ → ℕ) : Prop := ∃ f : ℂ → ℂ,
    TendstoLocallyUniformlyOn
      (fun m => E.normalizedTransition k (max k (t m))) f atTop (ball 0 1)
  have hsub : ∀ k t, Q k t → ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
      Q k (fun m => t (u m)) := by
    rintro k t ⟨f, hf⟩ u hu
    exact ⟨f, locallyUniform_subsequence hf hu⟩
  have heq : ∀ k t t' N, Q k t → (∀ m, N ≤ m → t' m = t m) → Q k t' := by
    rintro k t t' N ⟨f, hf⟩ he
    refine ⟨f, hf.congr_inseparable ?_⟩
    filter_upwards [eventually_ge_atTop N] with m hm z hz
    exact Inseparable.of_eq (by rw [he m hm])
  have hex : ∀ k, ∀ t : ℕ → ℕ, StrictMono t →
      ∃ t' : ℕ → ℕ, StrictMono t' ∧ Q k (fun m => t (t' m)) := by
    intro k t _
    obtain ⟨t', f, ht', _, hf⟩ := normalized_univalent_montel
      (fun m => E.normalizedTransition_differentiable S (Nat.le_max_left k (t m)))
      (fun m => E.normalizedTransition_injOn S (Nat.le_max_left k (t m)))
      (fun m => E.normalizedTransition_zero k (max k (t m)))
      (fun m => (E.normalizedTransition_hasDerivAt S (Nat.le_max_left k (t m))).deriv)
    exact ⟨t', ht', f, hf⟩
  obtain ⟨t, ht, hlim⟩ := diagonal_subsequence hsub heq hex
  choose f hf using hlim
  refine ⟨t, f, ht, fun k => ?_⟩
  have h := normalized_univalent_limit
    (fun m => E.normalizedTransition_differentiable S (Nat.le_max_left k (t m)))
    (fun m => E.normalizedTransition_injOn S (Nat.le_max_left k (t m)))
    (fun m => E.normalizedTransition_zero k (max k (t m)))
    (fun m => (E.normalizedTransition_hasDerivAt S (Nat.le_max_left k (t m))).deriv)
    (inv_ne_zero (E.coefficient_ne_zero S k)) (hf k)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hf k⟩

theorem normalized_tendsto_on_source {t : ℕ → ℕ} (ht : StrictMono t)
    {k : ℕ} {f : ℂ → ℂ}
    (hf : TendstoLocallyUniformlyOn
      (fun m => E.normalizedTransition k (max k (t m))) f atTop (ball 0 1))
    {x : P.Space} (hx : x ∈ (E.chart k).source) :
    Tendsto (fun m => E.normalized (t m) x) atTop (𝓝 (f (E.chart k x))) := by
  have hz : E.chart k x ∈ ball (0 : ℂ) 1 := by
    simpa only [E.target] using (E.chart k).map_source hx
  apply (hf.tendsto_at hz).congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  have hkm : k ≤ t m := hm.trans ht.le_apply
  simp only [max_eq_right hkm, normalizedTransition, (E.chart k).left_inv hx]

end CriticalFK.F01.SidePairing.DiskExhaustion

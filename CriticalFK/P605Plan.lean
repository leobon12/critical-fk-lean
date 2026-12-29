import CriticalFK.P605Modes
import CriticalFK.P605Tails
import CriticalFK.P605Meas

/-! A finite-height, fixed-collar decomposition of Q19a. Each estimate below has
an explicit finite measure; in particular the random dilation is never treated
as independent of the boundary length. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P605
open S49

/-- The logarithm of the perimeter is measurable from the outer collar and is
finite almost surely. Use locality of `S04.boundaryInitial`, positivity and
finiteness of critical boundary chaos, and the free-boundary Gaussian law
`P603.gauss_halfLat` (`P603Disk.lean`). This is solely a boundary GMC statement;
no interior mixing or radial limit is involved. -/
def Gap1 : Prop := ∃ b : Collar → ℝ, BoundaryFactor b

/-- Reconstruct the outer collar and inner punctured disk from their angular
modes by ONE measurable map. The folded mode `(a(t)+a(-t))/sqrt(2)` has
covariance `(exp(-n|t-s|)+exp(-n(t+s)))/n`, exactly the disk kernel.
Use `MoT.S03F3.Sys.exists_syn` (`S03F3G.lean`), `modes_plane` and
`P603.gauss_foldP` (`P603Disk.lean`); the inward tail uses time K-log|z|.
This is a law identification, with no mixing estimate. -/
def Gap2 : Prop := ∀ K : ℝ, 0 < K →
  ∃ Φ : ModePast × ModeTail → Collar × Fld (coreWin K), Measurable Φ ∧
    (∀ R : ℝ, K + 1 < R → (separatedModes (R - K)).map Φ = joint K R) ∧
    independentModes.map Φ = independent K

/-- Change from maximum-above-boundary M to absolute height h, then discard
the samples with M ≤ 0 or lastTime ≤ R. On the remainder the conformal chart
cocycle gives exactly `cutTest` applied to `(collar G, inner K R G)`.
Use translation invariance of Lebesgue measure, `MoT.S03F1` change-of-chart
identities, and measurable last passage of continuous paths (`Williams.W0`).
The discarded integral is at most twice `badMass`. -/
def Gap3 : Prop := ∀ b : Collar → ℝ, BoundaryFactor b →
  ∀ K m l R : ℝ, 0 < K → 0 < m → 0 < l → K < R →
  AEMeasurable (centredDisk K l) polarLaw ∧
  ∀ F : ℝ × Fld (coreWin K) → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) →
    (∀ x, m < |x.1| → F x = 0) →
    Close (2 * ∫⁻ p, F (centredDisk K l p) ∂polarLaw)
      (cutIntegral K m l R b F (joint K R)) (2 * badMass m l R b)

/-- The same cutoff on the independent sphere costs at most twice `badMass`.
Condition on the radial paths, collar and height. Dilation invariance of the
independent lateral field (`MoT.S03F3.symm_plane`) identifies its zoom with
`latCore`; adding the explicit radial regular distribution gives `twoEndedAt`.
Use product lintegrals and the finite height interval. -/
def Gap4 : Prop := ∀ b : Collar → ℝ, Measurable b →
  ∀ K m l R : ℝ, 0 < K → 0 < m → 0 < l → K < R →
  ∀ F : ℝ × Fld (coreWin K) → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) →
    (∀ x, m < |x.1| → F x = 0) →
    Close (cutIntegral K m l R b F (independent K))
      (∫⁻ p, F (centredSphere K p) ∂heightLaw) (2 * badMass m l R b)

/-- Measurable postprocessing contracts the bounded-test distance. For each
radial path and height use `cutTest`, which takes values in [0,1], in the
assumed test estimate; integrate and multiply by 2. The auxiliary measure
`radHeight m` has mass 2m. Joint measurability follows from measurable last
passage and `MoT.S05M6.measurable_chg_family`, restricted to nonnegative zooms.
No Gaussian or boundary theorem is needed. -/
def Gap5 : Prop := ∀ b : Collar → ℝ, Measurable b →
  ∀ K m l R δ : ℝ, 0 < K → 0 < m → 0 < l → K < R → 0 ≤ δ →
  TestClose (joint K R) (independent K) (ENNReal.ofReal δ) →
  ∀ F : ℝ × Fld (coreWin K) → ℝ≥0∞, Measurable F → (∀ x, F x ≤ 1) →
    Close (cutIntegral K m l R b F (joint K R))
      (cutIntegral K m l R b F (independent K)) (ENNReal.ofReal (4 * m * δ))

/-- Mixing of the explicit independent real OU modes, with the complete past
on [0,1] retained. Condition each folded mode on its value at 1; Gaussian
orthogonality makes future innovations independent of the entire past.
Apply `MoT.S06P6.gauss_tv_scale`, `mode_markov`, and `tv_modes`
(`S06P6B/C/E.lean`), with variance 1/n and two angular families; average the
summable initial-coefficient error. No fields or GMC enter. -/
def Gap6 : Prop := ∀ δ : ℝ, 0 < δ →
  ∃ u₀ > (1 : ℝ), ∀ u ≥ u₀,
    TestClose (separatedModes u) independentModes (ENNReal.ofReal δ)

theorem E1_sphere_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) : S49.E1_sphere := by
  intro K m ε hK hm hε
  obtain ⟨b, hb⟩ := h1
  have hδ : 0 < ε / (8 * m) := div_pos hε (by positivity)
  obtain ⟨Φ, hΦ, hΦj, hΦi⟩ := h2 K hK
  obtain ⟨u, hu, hmode⟩ := h6 (ε / (8 * m)) hδ
  let R := K + u
  have hR : K + 1 < R := by dsimp [R]; linarith
  have hmix := (hmode u le_rfl).map hΦ
  rw [show u = R - K by dsimp [R]; ring, hΦj R hR, hΦi] at hmix
  have hKR : K < R := by linarith
  obtain ⟨l₀, hl₀, hbad⟩ := badMass_small b hb.1 m R (ε / 8) (by positivity)
  refine ⟨l₀, hl₀, fun l hl => ?_⟩
  obtain ⟨hDm, hD⟩ := h3 b hb K m l R hK hm hl.1 hKR
  have hS := h4 b hb.1 K m l R hK hm hl.1 hKR
  refine ⟨hDm, (measurable_centredSphere K).aemeasurable, fun F hF hF1 hFs => ?_⟩
  have hM := h5 b hb.1 K m l R (ε / (8 * m)) hK hm hl.1 hKR hδ.le
    hmix F hF hF1
  have h := ((hD F hF hF1 hFs).trans hM).trans (hS F hF hF1 hFs)
  apply h.mono
  calc
    (2 * badMass m l R b + ENNReal.ofReal (4 * m * (ε / (8 * m)))) +
        2 * badMass m l R b ≤
        (2 * ENNReal.ofReal (ε / 8) + ENNReal.ofReal (4 * m * (ε / (8 * m)))) +
          2 * ENNReal.ofReal (ε / 8) := by
            gcongr <;> exact hbad l hl
    _ = ENNReal.ofReal ε := by
      rw [show 4 * m * (ε / (8 * m)) = ε / 2 by field_simp; ring]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end CriticalFK.P605

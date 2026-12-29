import CriticalFK.P466SceneMk
import CriticalFK.P466Full
import CriticalFK.P431Coupling
import IGBlueprint.Lib.N21_3Clopen

/-!
# One sample: the remaining domain in a chart

`Gd`: what is known for almost every sample: the path `η` with its driver `W`, the closed set `Λ`, the chart `F` of a component of the complement
of `Λ`, and the lift `Z` of the path after the time `T`. `cov_piece`: the Green form of the component. `Gd.ker`: the formula of the field given the
union (`CharAt`), read in the chart.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin IGBlueprint.Lib.N79_1RulWst IGBlueprint.Lib.ExtYu
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart InteractingSLE.Ito InteractingSLE.YuanCorollary13 InteractingSLE.LocalSets
open QuantumZipper (fwdHull fwdMap zeroGFFTestCov testMeasPos testMeasNeg dualCov dualNormSq zeroSpace)
open IGBlueprint.Lib.N29_8Fin (cap_strict Run runPath ck chr bR run_valid run_inj)
open InteractingSLE.MartChar.RealFlow

local notation "QH" => QuantumZipper.H

theorem dual_on {U : Set ℂ} (hU : IsOpen U) {μ μ' : Measure ℂ} (h : μ.restrict U = μ'.restrict U) :
    dualNormSq U (zeroSpace U) μ = dualNormSq U (zeroSpace U) μ' := by
  unfold dualNormSq
  refine iSup_congr fun f => iSup_congr fun hf => ?_
  have e : ∀ ν : Measure ℂ, ∫ x, f x ∂ν = ∫ x, f x ∂(ν.restrict U) := fun ν =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hf.1.2.2 h)).symm
  rw [e μ, e μ', h]

/-- The Green form of an open set depends on the test in this set only. -/
theorem cov_on {U : Set ℂ} (hU : IsOpen U) {φ φ' : ℂ → ℝ} (h : ∀ z ∈ U, φ z = φ' z) : zeroGFFTestCov U φ φ = zeroGFFTestCov U φ' φ' := by
  have hp : (testMeasPos φ).restrict U = (testMeasPos φ').restrict U := by
    unfold testMeasPos
    rw [restrict_withDensity hU.measurableSet, restrict_withDensity hU.measurableSet]
    exact withDensity_congr_ae ((ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ fun z hz => by simp only [h z hz]))
  have hn : (testMeasNeg φ).restrict U = (testMeasNeg φ').restrict U := by
    unfold testMeasNeg
    rw [restrict_withDensity hU.measurableSet, restrict_withDensity hU.measurableSet]
    exact withDensity_congr_ae ((ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ fun z hz => by simp only [h z hz]))
  have key : ∀ μ ν μ' ν' : Measure ℂ, μ.restrict U = μ'.restrict U → ν.restrict U = ν'.restrict U →
      dualCov U (zeroSpace U) μ ν = dualCov U (zeroSpace U) μ' ν' := fun μ ν μ' ν' h1 h2 => by
    unfold dualCov
    rw [dual_on hU h1, dual_on hU h2, dual_on hU (μ := μ + ν) (μ' := μ' + ν') (by rw [Measure.restrict_add, Measure.restrict_add, h1, h2])]
  unfold zeroGFFTestCov
  rw [key _ _ _ _ hp hp, key _ _ _ _ hp hn, key _ _ _ _ hn hp, key _ _ _ _ hn hn]

/-- **The Green form off a set, for a test in one component of a larger open set.** -/
theorem cov_piece {U D A : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hD : D = connectedComponentIn U z₀) (hA : IsOpen (U \ A)) {ψ : HTest}
    (hψ : tsupport ψ ⊆ D) : greenCov (U \ A) ψ ψ = greenCov (D \ A) ψ ψ := by
  have hDU : D ⊆ U := hD ▸ connectedComponentIn_subset _ _
  have hDo : IsOpen D := hD ▸ hU.connectedComponentIn
  have hUD : IsOpen (U \ D) := isOpen_diff_of_forall_connectedComponentIn_subset hU fun z hz => by
    rw [hD] at hz ⊢; rw [connectedComponentIn_eq hz]
  have e1 : D \ A = D ∩ (U \ A) := by ext z; simp only [Set.mem_sdiff, mem_inter_iff]; exact ⟨fun h => ⟨h.1, hDU h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hC : IsOpen (D \ A) := e1 ▸ hDo.inter hA
  have e2 : (U \ A) \ (D \ A) = (U \ D) ∩ (U \ A) := by ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto
  have hV : IsOpen ((U \ A) \ (D \ A)) := e2 ▸ hUD.inter hA
  have h0 : ∀ z ∈ U \ A, ψ z = (D \ A).indicator ψ z := fun z hz => by
    by_cases h : z ∈ D
    · rw [indicator_of_mem (show z ∈ D \ A from ⟨h, hz.2⟩)]
    · rw [indicator_of_notMem fun h' => h h'.1]; exact image_eq_zero_of_notMem_tsupport fun h' => h (hψ h')
  show zeroGFFTestCov _ _ _ = zeroGFFTestCov _ _ _
  rw [cov_on hA h0, cov_on hC fun z hz => h0 z ⟨hDU hz.1, hz.2⟩]
  exact IGBlueprint.Lib.N21_3.zeroGFFTestCov_eq_of_isClopen_general hC (sdiff_subset_sdiff_left hDU) hV fun z hz => indicator_of_notMem hz _

/-- One good sample. -/
structure Gd (Λ : Set ℂ) (m : ℂ → ℝ) (F : ℂ → ℂ) (T : ℝ≥0) (Z : ℝ → ℂ) (W : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ) : Prop where
  hW : Continuous W
  hW0 : W 0 = 0
  hη : Continuous η
  inj : Function.Injective η
  tr : IsLoewnerTrace (rpath W) (fun r => η r.toNNReal)
  gen : ∀ a b : ℝ≥0, a < b → ∃ r ∈ Ioo a b, η r ∈ QH
  hFd : DifferentiableOn ℂ F QH
  hFc : ContinuousOn F QuantumZipper.Hbar
  hFi : InjOn F QH
  thin : ∀ (p : ℂ) (a b : ℝ), a < b → ∃ x ∈ Ioo a b, F (x : ℂ) ≠ p
  comp : ∃ z₀ ∈ QH \ Λ, F '' QH = connectedComponentIn (QH \ Λ) z₀
  bdry : ∀ x : ℝ, x ≠ 0 → F x ∈ Λ ∪ {z : ℂ | z.im = 0}
  log : ∃ A, IsDerivLog F A QH
  hF0 : F 0 = η T
  hb : ∀ x : ℝ, F x ∉ F '' QH
  old : ∀ r ≤ T, η r ∉ F '' QH
  run : Run (Ioi (T : ℝ)) Z
  val : ∀ r : ℝ, (T : ℝ) < r → F (Z r) = η r.toNNReal
  mean : ∀ z ∈ QH, m (F z) = 0

namespace Gd
variable {Λ : Set ℂ} {m : ℂ → ℝ} {F : ℂ → ℂ} {T : ℝ≥0} {Z : ℝ → ℂ} {W : ℝ≥0 → ℝ} {η : ℝ≥0 → ℂ}

theorem maps (G : Gd Λ m F T Z W η) : MapsTo F QH (QH \ Λ) := fun z hz => by
  obtain ⟨z₀, -, he⟩ := G.comp
  have : F z ∈ F '' QH := mem_image_of_mem F hz
  rw [he] at this
  exact connectedComponentIn_subset _ _ this

theorem mapsH (G : Gd Λ m F T Z W η) : MapsTo F QH QH := fun z hz => (G.maps hz).1

/-- **The kernel read in the chart.** -/
theorem ker {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → HField} {w : Word} (hw : w.ordered)
    (hb0 : ∀ x ∉ forceJumpSet w.xL w.xR, forceBoundaryData 4 w.ρL w.ρR w.xL w.xR x = 0) (hJ : (forceJumpSet w.xL w.xR).Finite)
    {nL nR : ℕ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {ω : Ω} {t : ℝ≥0} (G : Gd Λ m F T Z (fun r => W r ω) η)
    (hchar : CharAt 4 ρL ρR W VL VR h t ω (fwdHull (fun r => W r.toNNReal ω) t) Λ m μ)
    {aL : Fin nL → ℝ} {aR : Fin nR → ℝ}
    (hVL : ∀ i, VL i t ω = -rightImg (fun r => -W r.toNNReal ω) (aL i) t) (haL : ∀ i, 0 ≤ aL i)
    (hVR : ∀ j, VR j t ω = rightImg (fun r => W r.toNNReal ω) (aR j) t) (haR : ∀ j, 0 ≤ aR j)
    (hTt : T < t) (hZ : Z t ∈ QH) {d : ℝ≥0 → ℝ} (hd : (runPath (Ioi (T : ℝ)) Z).driven d) {φ : HTest}
    (hφ : (runPath (Ioi (T : ℝ)) Z).survives φ (ck (Ioi (T : ℝ)) Z t).toNNReal) :
    ∫ ω', cis (fl F (h ω') φ) ∂μ = chr (runPath (Ioi (T : ℝ)) Z) 4 w (bR 4 w) d φ (ck (Ioi (T : ℝ)) Z t).toNNReal := by
  obtain ⟨A, hA⟩ := G.log
  obtain ⟨c, v, h1, h2, h3, S⟩ := mk_scn G.hW G.hW0 G.hη G.inj G.tr G.gen G.hFd G.hFc G.hFi G.thin G.comp G.bdry hA G.hF0 G.hb G.old G.run
    G.val hd hTt hZ
  have key := S.char_run (μ := μ) (h := h) hw h2 h1 rfl hchar hVL haL hVR haR hJ subset_rfl (fun x hx => by
    rw [hb0 x hx]
    exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz => (G.mean z hz).symm)) hφ
  simp only [cis_exp]
  rw [key]
  show charGaussian (∫ z, HalfPath.forceMean _ _ _ _ _ (v _) 0 z * φ z) _ = charGaussian (∫ z, HalfPath.forceMean _ _ _ _ _ (d _) 0 z * φ z) _
  rw [h3 _ h1]

end Gd
end CriticalFK.P466

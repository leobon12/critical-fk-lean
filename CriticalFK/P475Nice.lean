import CriticalFK.P475Good
import CriticalFK.P475Transfer
import CriticalFK.P475JointMeas

/-! P475: **functionals of the exploration which may be moved** between similar laws of the disk: measurable on the samples and equal for two
charts of a good input. For these the integral over a law similar to critical disks of random length is the integral over critical cuts. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap)
open S07 (freshMarked branchPath cutReadout)
open S44 (levelLaw critLaw signedSample cutLaw)
open P231 (mv gm)
open P463 (Smp)

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {μ : Measure S05.D} [IsFiniteMeasure μ]

/-- Allowed functionals: `G` is a property of the inputs under which the value does not depend on the chart. -/
structure Nice (G : S05.D → ℝ → Fld dWin → Prop) (Φ : S05.E → ℝ≥0∞) : Prop where
  le : ∀ e, Φ e ≤ 1
  meas : ∀ (Y : Type) [MeasurableSpace Y] (R : Smp Y), R.Full 2 → Measurable fun y => Φ (pinchRun 2 (R.D y) (R.G y))
  inv : ∀ d d' θ u J, Rel θ d d' → G d u J → G d' u (mv θ J) → Φ (br 0 d u J).exploration = Φ (br 0 d' u (mv θ J)).exploration

/-- Under a law of marked disks. -/
theorem Nice.ae (he : S44.CritMap_exists) {G : S05.D → ℝ → Fld dWin → Prop} {Φ : S05.E → ℝ≥0∞} (h : Nice G Φ) {ν : Measure MarkedD} [IsFiniteMeasure ν]
    (hν : ∀ᵐ d ∂ν, P112.Marks d) : AEMeasurable (fun p : Cs => Φ (pinchRun 2 p.1 p.2)) (ν.prod critLaw) :=
  cs_ae he (fun d g => Φ (pinchRun 2 d g)) h.meas hν

/-- The map from (disk, fraction, field) to the samples. -/
def tri (w : S05.D × (ℝ × Fld dWin)) : Cs := signedSample 0 (freshMarked w.1 w.2.1, w.2.2)

theorem tri_meas (hq : S44.Q13_transport) : Measurable tri :=
  (sample_meas hq 0).comp ((P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)

theorem tri_law (hq : S44.Q13_transport) (hρ : ∀ᵐ l ∂ρ, 0 < l) (hn : Near ρ μ) :
    MeasurePreserving tri (μ.prod (un.prod (levelLaw 0))) ((mkd μ).prod critLaw) := by
  refine ⟨tri_meas hq, ?_⟩
  have m0 : Measurable fun w : S05.D × (ℝ × Fld dWin) => ((freshMarked w.1 w.2.1, w.2.2) : MarkedD × Fld dWin) :=
    (P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  rw [show tri = signedSample 0 ∘ fun w : S05.D × (ℝ × Fld dWin) => ((freshMarked w.1 w.2.1, w.2.2) : MarkedD × Fld dWin) from rfl,
    ← Measure.map_map (sample_meas hq 0) m0, fresh_map, sample_law hq 0 _ (mkd_marks (hn.ok hρ))]

/-- **The integral of an allowed functional is the same for similar laws.** -/
theorem Nice.transfer (he : S44.CritMap_exists) (hq : S44.Q13_transport) (hρ : ∀ᵐ l ∂ρ, 0 < l) (hs : Sim ρ μ)
    {G : S05.D → ℝ → Fld dWin → Prop} {Φ : S05.E → ℝ≥0∞} (h : Nice G Φ)
    (hG : ∀ (κ : Measure S05.D) [IsFiniteMeasure κ], Near ρ κ → ∀ᵐ w ∂κ.prod (un.prod (levelLaw 0)), G w.1 w.2.1 w.2.2) :
    ∫⁻ p, Φ (cutReadout 2 p).exploration ∂(mkd μ).prod critLaw =
      ∫⁻ p, Φ (cutReadout 2 p).exploration ∂(mkd (ρ.bind (S05.K 2))).prod critLaw := by
  have key : ∀ (κ : Measure S05.D) [IsFiniteMeasure κ], Near ρ κ →
      AEMeasurable (fun w => Φ (br 0 w.1 w.2.1 w.2.2).exploration) (κ.prod (un.prod (levelLaw 0))) ∧
      ∫⁻ p, Φ (cutReadout 2 p).exploration ∂(mkd κ).prod critLaw =
        ∫⁻ w, Φ (br 0 w.1 w.2.1 w.2.2).exploration ∂κ.prod (un.prod (levelLaw 0)) := by
    intro κ _ hκ
    have hm := h.ae he (mkd_marks (hκ.ok hρ))
    have L := tri_law hq hρ hκ
    have h1 : AEMeasurable (fun p : Cs => Φ (cutReadout 2 p).exploration) ((κ.prod (un.prod (levelLaw 0))).map tri) := by
      rw [L.map_eq]; exact hm
    refine ⟨h1.comp_measurable L.measurable, ?_⟩
    rw [← L.map_eq]
    exact lintegral_map' h1 L.measurable.aemeasurable
  rw [(key μ hs.near).2, (key _ (near_mix hρ)).2]
  exact P475.transfer hρ hs 0 (Φ := fun w => Φ (br 0 w.1 w.2.1 w.2.2).exploration) hG (fun κ _ hκ => (key κ hκ).1) h.inv fun w => h.le _

/-- **Critical disks of random length are mixtures of critical cuts.** -/
theorem mix_lint (hρ : ∀ᵐ l ∂ρ, 0 < l) {H : Cs → ℝ≥0∞} (hH : AEMeasurable H ((mkd (ρ.bind (S05.K 2))).prod critLaw)) :
    ∫⁻ p, H p ∂(mkd (ρ.bind (S05.K 2))).prod critLaw = ∫⁻ q, ∫⁻ p, H p ∂cutLaw (sp q) ∂ρ.prod un := by
  rw [mix_eq hρ] at hH ⊢
  rw [Measure.lintegral_bind S44.measurable_cutLaw.aemeasurable hH]
  exact lintegral_map' ((Measure.aemeasurable_lintegral hH).comp_measurable S44.measurable_cutLaw) measurable_sp.aemeasurable

theorem mix_ae (hρ : ∀ᵐ l ∂ρ, 0 < l) : ∀ᵐ q ∂ρ.prod un, 0 < q.1 ∧ 0 < q.2 ∧ q.2 < 1 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ, Measure.quasiMeasurePreserving_snd.ae un_ae] with q a b using ⟨a, b.1, b.2⟩

end CriticalFK.P475

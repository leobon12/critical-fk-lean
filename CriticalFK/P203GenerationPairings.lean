import CriticalFK.P203GenerationRecovery

/-! The countable table of finite-generation scalar means already suffices
for reconstruction; no unused cell labels enter this table. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint

namespace CriticalFK.P203
open S10 P201

def generationPairings (U : Window) (c : ℝ) (h : Fld U) (n : ℕ) (j : ℕ × ℕ) : ℝ :=
  generationScalar U c (LQGMetric.distGen U j) n (generationLayer U c n h)

theorem measurable_generationPairings (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    Measurable (generationPairings U c) :=
  Measurable.of_eval fun n => Measurable.of_eval fun j =>
    (measurable_generationScalar hU.2 c (LQGMetric.distGen U j) n).comp
      (generationLayer_reveals hF hU c n).meas

theorem field_from_generationPairings (hF : S43.U6_1a)
    {U : Window} (hU : S43.BoundedDisk U) (c : ℝ) :
    ∃ R : (ℕ → ℕ × ℕ → ℝ) → Fld U, Measurable R ∧
      ∀ᵐ h ∂gffLaw U (fun _ => c), R (generationPairings U c h) = h := by
  let : StandardBorelSpace (Fld U) := LQGMetric.standardBorelSpace_distOn U
  let E : Fld U → (ℕ × ℕ → ℝ) := fun h j => h (LQGMetric.distGen U j)
  have hE := (Measurable.of_eval fun j => meas_ev (LQGMetric.distGen U j)).measurableEmbedding
    (LQGMetric.injective_distOn_pairings U)
  choose ns hns using fun j : ℕ × ℕ =>
    (generation_error_tendstoInMeasure hF hU c (LQGMetric.distGen U j)).exists_seq_tendsto_ae
  let F : (ℕ → ℕ × ℕ → ℝ) → (ℕ × ℕ → ℝ) :=
    fun A j => limUnder atTop fun i => A (ns j i) j
  have hF' : Measurable F := Measurable.of_eval fun j => measurable_limUnder fun i =>
    (measurable_pi_apply j).comp (measurable_pi_apply (ns j i))
  refine ⟨hE.invFun ∘ F, hE.measurable_invFun.comp hF', ?_⟩
  filter_upwards [ae_all_iff.2 (fun j => (hns j).2)] with h hh
  have he : F (generationPairings U c h) = E h := by
    funext j
    have hc : Tendsto (fun _ : ℕ => h (LQGMetric.distGen U j)) atTop
        (𝓝 (h (LQGMetric.distGen U j))) := tendsto_const_nhds
    have ht : Tendsto (fun i => generationPairings U c h (ns j i) j) atTop
        (𝓝 (h (LQGMetric.distGen U j))) := by
      simpa only [sub_sub_cancel, sub_zero, generationPairings] using hc.sub (hh j)
    exact ht.limUnder_eq
  change hE.invFun (F (generationPairings U c h)) = h
  rw [he]
  exact hE.leftInverse_invFun h

end CriticalFK.P203

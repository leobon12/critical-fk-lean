import CriticalFK.S09StatementsReservoir
import CriticalFK.P85Concentration

/-! U5.18b, pp. 83–84: integration over one fresh Boltzmann filling.
`ReservoirIdentity` and `ReservoirSubstitution`, with no hypothesis. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P188
open CriticalFK.S09

lemma measurable_sigmaMk (k : ℕ) :
    Measurable (fun D : S03.Disk k => (⟨k, D⟩ : Σ k, S03.Disk k)) :=
  measurable_of_countable _

lemma measurable_volume :
    Measurable (fun D : Σ k, S03.Disk k => S03.diskVolume D.2) := by
  intro s _
  refine MeasurableSpace.measurableSet_iInf.2 fun k => ?_
  exact MeasurableSet.of_discrete (α := S03.Disk k)

variable {O : Type*} [MeasurableSpace O]

/-- The kernel of the fresh filling is measurable in the outside data. -/
lemma measurable_kernel {p : O → ℕ} (hp : Measurable p) :
    Measurable (fun o => (S03.criticalDisk (p o)).map
      (fun D => ((o, ⟨p o, D⟩) : O × (Σ k, S03.Disk k)))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hm : Measurable (fun q : O × ℕ =>
      S03.criticalDisk q.2 {D | ((q.1, ⟨q.2, D⟩) : O × (Σ k, S03.Disk k)) ∈ s}) := by
    refine measurable_from_prod_countable_left fun k => ?_
    let g : O × S03.Disk k → O × (Σ k, S03.Disk k) := fun x => (x.1, ⟨k, x.2⟩)
    have hg : Measurable g :=
      measurable_fst.prodMk ((measurable_sigmaMk k).comp measurable_snd)
    have h : Measurable (fun o => S03.criticalDisk k (Prod.mk o ⁻¹' (g ⁻¹' s))) :=
      measurable_measure_prodMk_left (hg hs)
    exact h
  convert hm.comp (measurable_id.prodMk hp) using 2 with o
  exact Measure.map_apply (measurable_of_countable _) hs

lemma lintegral_outside (ρ : Measure O) {p : O → ℕ} (hp : Measurable p)
    {H : O × (Σ k, S03.Disk k) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x, H x ∂outsideFillings ρ p =
      ∫⁻ o, ∫⁻ D, H (o, ⟨p o, D⟩) ∂S03.criticalDisk (p o) ∂ρ := by
  rw [outsideFillings, Measure.lintegral_bind (measurable_kernel hp).aemeasurable hH.aemeasurable]
  exact lintegral_congr fun o => lintegral_map hH (measurable_of_countable _)

lemma measurable_multiplier {N : O → ℕ} (hN : Measurable N) (n : ℕ) :
    Measurable (exactVolumeMultiplier (outsideTotal N) n) := by
  have h : Measurable (outsideTotal N) :=
    (hN.comp measurable_fst).add (measurable_volume.comp measurable_snd)
  exact Measurable.ite (h (measurableSet_singleton (2 * n))) measurable_const measurable_const

omit [MeasurableSpace O] in
/-- The exact-volume multiplier integrated over the fresh filling. -/
lemma lintegral_multiplier (p N : O → ℕ) (n : ℕ) (o : O) :
    ∫⁻ D, exactVolumeMultiplier (outsideTotal N) n (o, ⟨p o, D⟩) ∂S03.criticalDisk (p o) =
      outsideDensity n p N o := by
  have hs : MeasurableSet {D : S03.Disk (p o) | (S03.diskVolume D : ℤ) = 2 * (n : ℤ) - N o} :=
    .of_discrete
  have : (fun D => exactVolumeMultiplier (outsideTotal N) n (o, ⟨p o, D⟩)) =
      {D : S03.Disk (p o) | (S03.diskVolume D : ℤ) = 2 * (n : ℤ) - N o}.indicator
        (fun _ => (n : ℝ≥0∞)) := by
    funext D
    simp only [exactVolumeMultiplier, outsideTotal, indicator_apply, mem_ofPred_eq]
    exact if_congr (by omega) rfl rfl
  rw [this, lintegral_indicator_const hs, outsideDensity, S03.volumeLaw,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  rfl

/-- A readout which on the exact-size event depends only on the outside data. -/
lemma lintegral_exact (ρ : Measure O) {p N : O → ℕ} (hp : Measurable p) (hN : Measurable N)
    (n : ℕ) {H : O × (Σ k, S03.Disk k) → ℝ≥0∞} {h : O → ℝ≥0∞} (hH : Measurable H)
    (hh : ∀ x, outsideTotal N x = 2 * n → H x = h x.1) :
    ∫⁻ x, exactVolumeMultiplier (outsideTotal N) n x * H x ∂outsideFillings ρ p =
      ∫⁻ o, outsideDensity n p N o * h o ∂ρ := by
  refine (lintegral_outside ρ hp ((measurable_multiplier hN n).mul hH)).trans ?_
  refine lintegral_congr fun o => ?_
  rw [← lintegral_multiplier, ← lintegral_mul_const _ (measurable_of_countable _)]
  refine lintegral_congr fun D => ?_
  simp only [Pi.mul_apply]
  by_cases hx : outsideTotal N (o, ⟨p o, D⟩) = 2 * n
  · rw [hh _ hx]
  · simp [exactVolumeMultiplier, hx]

/-- Exact outside-kernel identity. No hypothesis. -/
theorem ReservoirIdentity_of : CriticalFK.S09.ReservoirIdentity := by
  intro O _ ρ _ p N hp hN n
  ext s hs
  rw [Measure.map_apply measurable_fst hs, exactVolumeIntensity,
    withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs]
  have h := lintegral_exact ρ hp hN n (H := fun x => s.indicator 1 x.1) (h := s.indicator 1)
    ((measurable_one.indicator hs).comp measurable_fst) (fun _ _ => rfl)
  convert h using 2 with x o
  · funext x; by_cases hx : x.1 ∈ s <;> simp [hx]
  · funext o; by_cases ho : o ∈ s <;> simp [ho]

/-- Simultaneous ancestor substitution. No hypothesis. -/
theorem ReservoirSubstitution_of : CriticalFK.S09.ReservoirSubstitution := by
  intro O _ ρ _ p N hp hN n J hn contains a ha F hF
  have hv : Measurable (fun x : O × (Σ k, S03.Disk k) =>
      (S03.diskVolume x.2.2 : ℝ) / (2 * n)) :=
    ((measurable_from_top (f := fun m : ℕ => (m : ℝ))).comp
      (measurable_volume.comp measurable_snd)).div_const _
  refine lintegral_exact ρ hp hN n
    (H := fun x => F (x.1, fun j => a x.1 j + if contains j then
          (S03.diskVolume x.2.2 : ℝ) / (2 * n) else 0))
    (h := fun o => F (o, substituteAncestorMass contains (a o) ((N o : ℝ) / (2 * n))))
    (hF.comp (measurable_fst.prodMk (Measurable.of_eval fun j => ?_))) fun x hx => ?_
  · refine ((measurable_pi_apply j).comp (ha.comp measurable_fst)).add ?_
    by_cases hj : contains j = true
    · simpa [hj] using hv
    · simp [hj]
  · have hn' : (2 * (n : ℝ)) ≠ 0 := by positivity
    have hx' : (N x.1 : ℝ) + S03.diskVolume x.2.2 = 2 * n := by exact_mod_cast hx
    have : (S03.diskVolume x.2.2 : ℝ) / (2 * n) = 1 - (N x.1 : ℝ) / (2 * n) := by
      field_simp; linarith
    simp only [this]
    rfl

end CriticalFK.P188

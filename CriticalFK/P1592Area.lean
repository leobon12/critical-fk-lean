import CriticalFK.P1193Plan
import CriticalFK.P484Area
import CriticalFK.P481Cap

/-! P1592: the area of one entry: its limit law, and the area as a reading of the root node of a fresh entry. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open I01 P564 P1193

/-- `integral_map` for measurable functions. -/
theorem im {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : Measurable f) {g : Y → ℝ}
    (hg : Measurable g) : ∫ y, g y ∂μ.map f = ∫ x, g (f x) ∂μ := integral_map hf.aemeasurable hg.aestronglyMeasurable

/-- The area of an entry in units of `P`. -/
def area (P : ℝ) (v : S08.Filling × Seeds) : ℝ≥0∞ := ENNReal.ofReal (pairAreaUnit P * S03.diskVolume v.1.2)

theorem area_measurable (P : ℝ) : Measurable (area P) :=
  (Measurable.of_discrete (f := fun D : S08.Filling => ENNReal.ofReal (pairAreaUnit P * S03.diskVolume D.2))).comp measurable_fst

/-- Limit law of the area of a disk of length `r`. -/
def discLaw (r : ℝ) : Measure ℝ≥0∞ := areaLaw.map fun a => ENNReal.ofReal (r ^ 2) * a

theorem exp_prob : IsProbabilityMeasure S03.exponentialLaw := by
  have h := P484.volume_limit
  have h1 := h.2.1
  rw [← h.2.2.1] at h1
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).1 h1

instance areaLaw_prob : IsProbabilityMeasure areaLaw := by
  have := exp_prob
  unfold areaLaw
  exact prob_map this (by fun_prop)

instance discLaw_prob (r : ℝ) : IsProbabilityMeasure (discLaw r) :=
  prob_map areaLaw_prob (by fun_prop)

theorem unit_factor {n : ℕ} {P : ℝ} (hn : 2 ≤ n) (hP : 1 < P) :
    pairAreaUnit P = S03.v n * (8 / Real.pi ^ 2 * (F05.peelingTime n / F05.peelingTime P) ^ 2) := by
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  have h2 := Real.log_pos h1
  have h3 := Real.log_pos hP
  have h4 : (0 : ℝ) < n := by linarith
  have h5 : 0 < P := by linarith
  have := Real.pi_pos
  unfold pairAreaUnit S03.v F05.peelingTime
  field_simp

/-- **The area of a disk alone.** -/
theorem area_limit {P : ℕ → ℝ} {n : ℕ → ℕ} {r : ℝ} (hP : Tendsto P atTop atTop) (hr : 0 < r)
    (hn : Tendsto (fun j => (n j : ℝ) / P j) atTop (𝓝 r)) (g : ℝ≥0∞ →ᵇ ℝ) :
    Tendsto (fun j => ∫ v, g (area (P j) v) ∂freshDisk (some (n j))) atTop (𝓝 (∫ a, g a ∂discLaw r)) := by
  have h := P484.volume_limit
  have hnr : Tendsto (fun j => (n j : ℝ)) atTop atTop := by
    refine (hn.pos_mul_atTop hr hP).congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0] with j hj; field_simp
  have hn' : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 hnr
  have hn2 : ∀ᶠ j in atTop, 2 ≤ n j := hn'.eventually_ge_atTop 2
  have hpr : ∀ p x, IsProbabilityMeasure (S03.scaledVolumeLaw p x) := fun p x => by
    have := h.1 p
    unfold S03.scaledVolumeLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 this
  have hlim : S03.WeakLimit (fun j => S03.scaledVolumeLaw (n j) (S03.v (n j))) (S03.inverseExponentialLaw (Real.pi / Real.sqrt 8)) :=
    ⟨fun j => h.2.2.2.1 (n j), h.2.2.2.2.1, fun φ => (h.2.2.2.2.2 φ).comp hn'⟩
  have hratio := ((P661.clock_ratio hP hn2 hn).pow 2).const_mul (8 / Real.pi ^ 2)
  have := h.2.1
  have mg : Measurable fun x : ℝ => g (ENNReal.ofReal x) := g.continuous.measurable.comp ENNReal.measurable_ofReal
  have hW := P82.weakLimit_mul (r := fun j => 8 / Real.pi ^ 2 * (F05.peelingTime (n j) / F05.peelingTime (P j)) ^ 2)
    (η := fun j => S03.scaledVolumeLaw (n j) (pairAreaUnit (P j)))
    (fun j => hpr _ _) h.2.1 (fun j => have := hpr (n j) (pairAreaUnit (P j)); inferInstance) hlim hratio (by
      filter_upwards [hn2, hP.eventually_gt_atTop 1] with j a b
      unfold S03.scaledVolumeLaw
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      congr 1; funext D
      simp only [Function.comp_apply]
      rw [unit_factor a b]; ring)
  have h2 := hW.2.2 (g.compContinuous ⟨ENNReal.ofReal, ENNReal.continuous_ofReal⟩)
  have e1 : ∀ j, ∫ x, g (ENNReal.ofReal x) ∂S03.scaledVolumeLaw (n j) (pairAreaUnit (P j)) =
      ∫ v, g (area (P j) v) ∂freshDisk (some (n j)) := fun j => by
    have hs : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
    have h3 : (freshDisk (some (n j))).map Prod.fst = (S03.criticalDisk (n j)).map (Sigma.mk (n j) : S03.Disk (n j) → S08.Filling) := by
      change Measure.fst _ = _
      unfold freshDisk
      rw [Measure.fst_prod]
    have m1 : Measurable fun D : S08.Filling => g (ENNReal.ofReal (pairAreaUnit (P j) * S03.diskVolume D.2)) := .of_discrete
    have m2 := integral_map (μ := freshDisk (some (n j))) measurable_fst.aemeasurable m1.aestronglyMeasurable
    change _ = ∫ v : S08.Filling × Seeds, g (ENNReal.ofReal (pairAreaUnit (P j) * S03.diskVolume v.1.2)) ∂freshDisk (some (n j))
    rw [← m2, h3, integral_map (P484.measurable_mk _).aemeasurable m1.aestronglyMeasurable, S03.scaledVolumeLaw,
      im (measurable_of_countable _) mg]
  have e2 : ∫ a, g a ∂discLaw r = ∫ x, g (ENNReal.ofReal x)
      ∂(S03.inverseExponentialLaw (Real.pi / Real.sqrt 8)).map fun y => y * (8 / Real.pi ^ 2 * r ^ 2) := by
    rw [← h.2.2.1, Measure.map_map (by fun_prop) (by fun_prop)]
    unfold discLaw areaLaw
    rw [Measure.map_map (by fun_prop) (by fun_prop), im (by fun_prop) g.continuous.measurable, im (by fun_prop) mg]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [Function.comp_apply]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have := Real.pi_pos
    by_cases hu : u = 0
    · simp [hu]
    · field_simp
  rw [e2]
  exact h2.congr e1

/-! The area in the root node of a fresh entry. -/

/-- Area in the node at the root. -/
def rootArea (t : S12.PrimaryInput) : ℝ≥0∞ := Sum.elim (fun _ => 0) (fun x => x.2.2.2.2.2.1) (t [])

theorem rootArea_continuous : Continuous rootArea := by
  have h : Continuous (Sum.elim (fun _ => 0) (fun x : S12.PrimaryNode => x.2.2.2.2.2.1) : Unit ⊕ S12.PrimaryNode → ℝ≥0∞) :=
    continuous_const.sumElim (by fun_prop)
  exact h.comp (continuous_apply _)

theorem rootArea_fresh (P : ℝ) {m : EntryMode} (hm : m.1 = true) {D : S08.Filling} (hD : 0 < D.1) (u : Seeds) :
    rootArea (entryTree P D u m) = area P (D, u) := by
  obtain ⟨n, D⟩ := D
  obtain ⟨J, hJ, -⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨n, D⟩ hD).1
  unfold rootArea entryTree
  dsimp only
  rw [hJ]
  change ENNReal.ofReal (pairAreaUnit P * S03.diskVolume (entryCaller J (entryTape J u m) m).disk.filling.2) = _
  have : (entryCaller J (entryTape J u m) m).disk = J.interior := by simp [entryCaller, hm, freshCaller]
  rw [this]; rfl

theorem disk_size (n : ℕ) : ∀ᵐ v ∂freshDisk (some n), v.1.1 = n := by
  have hs : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have h3 : (freshDisk (some n)).map Prod.fst = (S03.criticalDisk n).map (Sigma.mk n : S03.Disk n → S08.Filling) := by
    change Measure.fst _ = _
    unfold freshDisk
    rw [Measure.fst_prod]
  refine ae_of_ae_map (p := fun D : S08.Filling => D.1 = n) measurable_fst.aemeasurable ?_
  rw [h3, ae_map_iff (P484.measurable_mk _).aemeasurable .of_discrete]
  exact .of_forall fun _ => rfl

end CriticalFK.P1592

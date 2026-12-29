import CriticalFK.P1243Pass

/-! Bounded local observables converge on every disk window: `P1166.Gap4`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1243
open S10 P203 P1084 P1166

/-- The counting Palm measure of any law of systems. -/
def camp {X : Type} [MeasurableSpace X] (P : Measure (X × WallSystem)) :
    Measure ((X × WallSystem) × S10.Wall) :=
  Measure.sum fun n : ℕ => (P.restrict {x | (x.2 n).isSome}).map fun x => (x, selectedWall x.2 n)

theorem camp_disk (p : Bool) (R : ℕ) : diskCampbell p R = camp (mixedDiskSamples p R) := rfl
theorem camp_sphere (Q : Measure WallSample) : wallCampbell Q = camp Q := rfl

theorem lintegral_window {X : Type} [MeasurableSpace X] (P : Measure (X × WallSystem))
    {B : Set S10.Wall} (hB : MeasurableSet B) {g : ST3.LoopCollection × S10.Wall → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ x in Prod.snd ⁻¹' B, g (unmarked x.1.2, x.2) ∂camp P =
      ∫⁻ x, total B g x.2 ∂P := by
  rw [← lintegral_indicator (hB.preimage measurable_snd)]
  exact lintegral_campbell P (measurable_obs hB hg)

theorem camp_window {X : Type} [MeasurableSpace X] (P : Measure (X × WallSystem))
    {B : Set S10.Wall} (hB : MeasurableSet B) :
    camp P (Prod.snd ⁻¹' B) = ∫⁻ x, wallCounting x.2 B ∂P := by
  have h := lintegral_window P hB (g := fun _ => 1) measurable_const
  rw [setLIntegral_one] at h
  rw [h]
  exact lintegral_congr fun x => cnt_indicator x.2 hB

theorem measurable_read {X β : Type} [MeasurableSpace X] [MeasurableSpace β]
    {g : ST3.LoopCollection × S10.Wall → β} (hg : Measurable g) :
    Measurable fun x : (X × WallSystem) × S10.Wall => g (unmarked x.1.2, x.2) :=
  hg.comp ((measurable_unmarked.comp measurable_fst.snd).prodMk measurable_snd)

/-- A real integral as a difference of two finite positive quantities. -/
theorem integral_shift {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Measurable f) (h1 : ∀ y, |f y| ≤ 1) :
    ∫ y, f y ∂μ = (∫⁻ y, ENNReal.ofReal (1 + f y) ∂μ).toReal - (μ univ).toReal := by
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ h1)
  have hm : Measurable fun y => 1 + f y := measurable_const.add hf
  rw [← integral_eq_lintegral_of_nonneg_ae (f := fun y => 1 + f y)
    (ae_of_all _ fun y => by have := abs_le.1 (h1 y); change (0 : ℝ) ≤ 1 + f y; linarith)
    hm.aestronglyMeasurable, integral_add (integrable_const _) hi]
  simp [Measure.real]

variable {p : Bool} {Q : Measure WallSample}

/-- Real observables. -/
theorem real_passage (hF : S43.U6_1a) (hg : SphereGeometry p Q) (hl : LocalDiskLimit p Q)
    (he : Enclosed Q) {B : Set S10.Wall} (hB : DiskWindow p B) {n : ℕ}
    (hBn : ∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1))
    {f : ST3.LoopCollection × S10.Wall → ℝ} (hf : Measurable f) (h1 : ∀ x, |f x| ≤ 1)
    (hloc : LocalObs n f) :
    Tendsto (fun R => ∫ x in Prod.snd ⁻¹' B, f (unmarked x.1.2, x.2) ∂diskCampbell p R) atTop
      (𝓝 (∫ x in Prod.snd ⁻¹' B, f (unmarked x.1.2, x.2) ∂wallCampbell Q)) := by
  have hcount := count_tendsto hF hg hl hB
  have hQfin : camp Q (Prod.snd ⁻¹' B) < ∞ := sphereWindow_finite hF hg hl hB
  have hRfin (R : ℕ) : camp (mixedDiskSamples p R) (Prod.snd ⁻¹' B) < ∞ := by
    rw [camp_window _ hB.measurable, ← diskPalm_apply hF p R hB.measurable]
    exact diskPalm_finite hF hB R
  let a : ST3.LoopCollection × S10.Wall → ℝ≥0∞ := fun x => ENNReal.ofReal (1 + f x)
  let b : ST3.LoopCollection × S10.Wall → ℝ≥0∞ := fun x => ENNReal.ofReal (1 - f x)
  have ham : Measurable a := ENNReal.measurable_ofReal.comp (measurable_const.add hf)
  have hbm : Measurable b := ENNReal.measurable_ofReal.comp (measurable_const.sub hf)
  have hsum {X : Type} [MeasurableSpace X] (P : Measure (X × WallSystem)) :
      ∫⁻ x, total B a x.2 ∂P + ∫⁻ x, total B b x.2 ∂P = 2 * ∫⁻ x, wallCounting x.2 B ∂P := by
    rw [← lintegral_window P hB.measurable ham, ← lintegral_window P hB.measurable hbm,
      ← camp_window P hB.measurable, ← setLIntegral_const,
      ← lintegral_add_left (measurable_read ham)]
    refine lintegral_congr fun x => ?_
    have h := abs_le.1 (h1 (unmarked x.1.2, x.2))
    dsimp only [a, b]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    norm_num
  have hQ2 : 2 * ∫⁻ x, wallCounting x.2 B ∂Q ≠ ∞ := by
    rw [← camp_window Q hB.measurable]
    exact ENNReal.mul_ne_top (by norm_num) hQfin.ne
  have hlim := tendsto_of_sum (fun R => hsum (mixedDiskSamples p R)) (hsum Q)
    (ENNReal.Tendsto.const_mul hcount (Or.inr (by norm_num))) hQ2
    (total_lowerLimit hF hg hl he hB.measurable hBn ham (hloc.comp fun t => ENNReal.ofReal (1 + t)))
    (total_lowerLimit hF hg hl he hB.measurable hBn hbm (hloc.comp fun t => ENNReal.ofReal (1 - t)))
  have hfin : ∫⁻ x, total B a x.2 ∂Q ≠ ∞ := fun h => hQ2 (by rw [← hsum Q, h, top_add])
  have hval {X : Type} [MeasurableSpace X] (P : Measure (X × WallSystem))
      (hP : camp P (Prod.snd ⁻¹' B) < ∞) :
      ∫ x in Prod.snd ⁻¹' B, f (unmarked x.1.2, x.2) ∂camp P =
        (∫⁻ x, total B a x.2 ∂P).toReal - (∫⁻ x, wallCounting x.2 B ∂P).toReal := by
    have : IsFiniteMeasure ((camp P).restrict (Prod.snd ⁻¹' B)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    rw [integral_shift _ (measurable_read hf) fun x => h1 _, Measure.restrict_apply_univ, camp_window P hB.measurable,
      ← lintegral_window P hB.measurable ham]
  simp only [camp_disk, camp_sphere]
  rw [hval Q hQfin]
  simp only [fun R => hval (mixedDiskSamples p R) (hRfin R)]
  refine ((ENNReal.tendsto_toReal hfin).comp hlim).sub ((ENNReal.tendsto_toReal ?_).comp hcount)
  rw [← camp_window Q hB.measurable]
  exact hQfin.ne

theorem Gap4_of : CriticalFK.P1166.Gap4 := by
  intro hF p Q hg hl he B hB n hBn D hD hD1 hloc
  have hDl : LocalObs n D := hloc
  have hre := real_passage hF hg hl he hB hBn (Complex.measurable_re.comp hD)
    (fun x => (Complex.abs_re_le_norm _).trans (hD1 x)) (hDl.comp Complex.re)
  have him := real_passage hF hg hl he hB hBn (Complex.measurable_im.comp hD)
    (fun x => (Complex.abs_im_le_norm _).trans (hD1 x)) (hDl.comp Complex.im)
  have hval {X : Type} [MeasurableSpace X] (P : Measure (X × WallSystem))
      (hP : camp P (Prod.snd ⁻¹' B) < ∞) :
      ∫ x in Prod.snd ⁻¹' B, D (unmarked x.1.2, x.2) ∂camp P =
        ((∫ x in Prod.snd ⁻¹' B, (D (unmarked x.1.2, x.2)).re ∂camp P : ℝ) : ℂ) +
        ((∫ x in Prod.snd ⁻¹' B, (D (unmarked x.1.2, x.2)).im ∂camp P : ℝ) : ℂ) * Complex.I := by
    have : IsFiniteMeasure ((camp P).restrict (Prod.snd ⁻¹' B)) :=
      ⟨by rwa [Measure.restrict_apply_univ]⟩
    have hi : Integrable (fun x : (X × WallSystem) × S10.Wall => D (unmarked x.1.2, x.2))
        ((camp P).restrict (Prod.snd ⁻¹' B)) :=
      (integrable_const (1 : ℝ)).mono' (measurable_read hD).aestronglyMeasurable
        (ae_of_all _ fun x => hD1 _)
    exact (integral_re_add_im hi).symm
  have hRfin (R : ℕ) : camp (mixedDiskSamples p R) (Prod.snd ⁻¹' B) < ∞ := by
    rw [camp_window _ hB.measurable, ← diskPalm_apply hF p R hB.measurable]
    exact diskPalm_finite hF hB R
  rw [camp_sphere, hval Q (sphereWindow_finite hF hg hl hB)]
  simp only [camp_disk, fun R => hval (mixedDiskSamples p R) (hRfin R)]
  exact ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const _)

#print axioms Gap4_of
end CriticalFK.P1243

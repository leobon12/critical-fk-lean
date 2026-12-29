import CriticalFK.P1166Defs
import CriticalFK.P203MixedValidity

/-! The two disk Palm measures have the same wall marginal; both are carried
by valid walls. Integrals of functions of the wall may be moved between them. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

/-- Truncation to the closed unit disk, to have bounded weights on all walls. -/
def cut (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then z else 0

theorem measurable_cut : Measurable cut :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

theorem norm_cut (z : ℂ) : ‖cut z‖ ≤ 1 := by
  unfold cut
  split_ifs with h
  · exact h
  · simp

theorem cut_eq {z : ℂ} (h : ‖z‖ ≤ 1) : cut z = z := ite_eq_left h

theorem measurableSet_slot {X : Type*} [MeasurableSpace X] (n : ℕ) :
    MeasurableSet {x : X × WallSystem | (x.2 n).isSome} :=
  (measurableSet_wallSlot n).preimage measurable_snd

theorem measurable_slotGraph {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable fun x : X × WallSystem => (x, selectedWall x.2 n) :=
  measurable_id.prodMk ((measurable_selectedWall n).comp measurable_snd)

theorem diskCampbell_apply (p : Bool) (R : ℕ) {B : Set S10.Wall} (hB : MeasurableSet B) :
    diskCampbell p R (Prod.snd ⁻¹' B) = ∫⁻ x, wallCounting x.2 B ∂mixedDiskSamples p R := by
  have h1 (x : Fld (fieldBall R) × WallSystem) : wallCounting x.2 B =
      ∑' n : ℕ, {x : Fld (fieldBall R) × WallSystem |
        (x.2 n).isSome ∧ selectedWall x.2 n ∈ B}.indicator 1 x := by
    simp only [wallCounting, Measure.sum_apply _ hB]
    refine tsum_congr fun n => ?_
    by_cases hn : (x.2 n).isSome <;>
      simp [hn, Measure.dirac_apply' _ hB, indicator_apply]
  have hm (n : ℕ) : MeasurableSet {x : Fld (fieldBall R) × WallSystem |
      (x.2 n).isSome ∧ selectedWall x.2 n ∈ B} :=
    (measurableSet_slot n).inter
      (hB.preimage ((measurable_selectedWall n).comp measurable_snd))
  simp_rw [h1]
  rw [lintegral_tsum fun n => ((measurable_one.indicator (hm n))).aemeasurable, diskCampbell,
    Measure.sum_apply _ (hB.preimage measurable_snd)]
  refine tsum_congr fun n => ?_
  rw [lintegral_indicator_one (hm n), Measure.map_apply (measurable_slotGraph n)
    (hB.preimage measurable_snd), Measure.restrict_apply
    ((hB.preimage measurable_snd).preimage (measurable_slotGraph n)), inter_comm]
  rfl

theorem diskMarginal (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    (diskPalm p R).map Prod.snd = (diskCampbell p R).map Prod.snd := by
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply measurable_snd hB, Measure.map_apply measurable_snd hB,
    diskPalm_apply hF p R hB, diskCampbell_apply p R hB]

/-- Functions of the wall have the same integral for both disk measures. -/
theorem integral_marginal (hF : S43.U6_1a) (p : Bool) (R : ℕ) {B : Set S10.Wall}
    (hB : MeasurableSet B) {f : S10.Wall → ℂ} (hf : Measurable f) :
    ∫ x in Prod.snd ⁻¹' B, f x.2 ∂diskPalm p R =
      ∫ x in Prod.snd ⁻¹' B, f x.2 ∂diskCampbell p R := by
  rw [← setIntegral_map hB hf.aestronglyMeasurable measurable_snd.aemeasurable,
    ← setIntegral_map hB hf.aestronglyMeasurable measurable_snd.aemeasurable, diskMarginal hF]

theorem ae_diskCampbell_valid (hF : S43.U6_1a) (p : Bool) (R : ℕ) :
    ∀ᵐ x ∂diskCampbell p R, x.2.Valid := by
  let := P206.wall_standardBorel
  unfold diskCampbell
  rw [Measure.ae_sum_iff]
  intro n
  rw [(P208.measurableEmbedding_graph (f := fun x : Fld (fieldBall R) × WallSystem =>
    selectedWall x.2 n) ((measurable_selectedWall n).comp measurable_snd)).ae_map_iff,
    ae_restrict_iff' (measurableSet_slot n)]
  filter_upwards [mixedDiskSamples_valid hF p R] with x hx hn
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hn
  have h1 : selectedWall x.2 n = W := by rw [selectedWall, hW, Option.getD_some]
  change (selectedWall x.2 n).Valid
  rw [h1]
  exact (hx.1 W ⟨n, hW⟩).1

/-- Borel properties of the wall pass from one disk measure to the other. -/
theorem ae_diskPalm_of (hF : S43.U6_1a) (p : Bool) (R : ℕ) {A : Set S10.Wall}
    (hA : MeasurableSet A) (h : ∀ᵐ x ∂diskCampbell p R, x.2 ∈ A) :
    ∀ᵐ x ∂diskPalm p R, x.2 ∈ A := by
  have h2 : ∀ᵐ W ∂(diskCampbell p R).map Prod.snd, W ∈ A :=
    (ae_map_iff measurable_snd.aemeasurable hA).2 h
  rw [← diskMarginal hF] at h2
  exact ae_of_ae_map measurable_snd.aemeasurable h2

theorem ae_wallCampbell_valid {p : Bool} {Q : Measure WallSample}
    (hv : ∀ᵐ x ∂Q, ValidSystem p x.2) : ∀ᵐ x ∂wallCampbell Q, x.2.Valid :=
  (P208.ae_wallCampbell_iff _ _).2 (hv.mono fun _ hx W hW => (hx.1 W hW).1)

/-- Centred character of the zero-boundary field on one side. -/
def zeroChar (s : Side) (χ : PlaneTest) (W : S10.Wall) : ℂ :=
  charGaussian 0 (greenCov (points (sideWindow W s)) χ χ)

theorem measurable_zeroChar (s : Side) (χ : PlaneTest) : Measurable (zeroChar s χ) := by
  have h := P206.measurable_side_character s χ 0
  simp only [mul_zero] at h
  exact h

theorem norm_zeroChar {s : Side} {χ : PlaneTest} {W : S10.Wall} (hW : W.Valid)
    (hs : tsupport χ ⊆ points (sideWindow W s)) : ‖zeroChar s χ W‖ ≤ 1 :=
  P202.norm_charGaussian_le _ (P209.var_nonneg hW hs)

/-- The deterministic phase of the level. -/
def levelPhase (s : Side) (χ : PlaneTest) (W : S10.Wall) : ℂ := cis (W.datum s * mass χ)

theorem measurable_levelPhase (s : Side) (χ : PlaneTest) : Measurable (levelPhase s χ) :=
  Lib.N27_1Fin.cis_cont.measurable.comp ((P206.measurable_datum s).mul_const _)

theorem norm_levelPhase (s : Side) (χ : PlaneTest) (W : S10.Wall) : ‖levelPhase s χ W‖ = 1 :=
  Lib.N27_1Fin.norm_cis_one _

theorem sideCharacter_eq (s : Side) (χ : PlaneTest) (W : S10.Wall) :
    sideCharacter s χ W = levelPhase s χ W * zeroChar s χ W := by
  unfold sideCharacter levelPhase zeroChar charGaussian cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_cancel (s : Side) (χ : PlaneTest) (W : S10.Wall) :
    starRingEnd ℂ (levelPhase s χ W) * levelPhase s χ W = 1 := by
  rw [Complex.conj_mul', norm_levelPhase]
  norm_num

end CriticalFK.P1166

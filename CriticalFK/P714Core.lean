import CriticalFK.P493PlanDefs
import CriticalFK.P492FlagCount
import CriticalFK.P492AreaScale

/-! The integral over the full flags of a piece, as a sum over its crossed darts. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P714
open S48 P493 P492

theorem spot_continuous {D : S08.Filling} (J : I01.JoinedDisk D.1 D.2)
    (t : ST1.Flag (ST4.size J.index)) : Continuous (spot J t) :=
  P84.inclusion_continuous _ t

theorem place_continuous {D : S08.Filling} (H : Frame D)
    (t : ST1.Flag (ST4.size H.cap.index)) : Continuous (fun p => H.place (spot H.cap t p)) :=
  H.place.continuous.comp (spot_continuous H.cap t)

theorem planCore_eq {D : S08.Filling} (H : Frame D) {P : Piece D} (hP : DartEmbedding P) :
    planCore H P = ENNReal.ofReal (areaUnit D.1 / 2) •
      ∑ a : CrossDart P.filling,
        ST1.triangleArea.map (fun p => H.place (spot H.cap (diskFlag H (pieceCross hP a)) p)) := by
  unfold planCore
  congr 1
  rw [← Finset.sum_filter]
  have hinj : Function.Injective fun a => diskFlag H (pieceCross hP a) :=
    (diskFlag_injective H).comp (pieceCross_injective hP)
  have hs : (Finset.univ.filter fun t : ST1.Flag (ST4.size H.cap.index) =>
      ∃ a, H.cap.darts (.inl t) = .inl (.inl (P.dart a))) =
      Finset.univ.image fun a => diskFlag H (pieceCross hP a) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨a, ha⟩
      have hc : S03.diskCrossed P.filling.2 a := by
        have h := (H.exact.2.2.2.1 (.inl t)).1 ⟨t, rfl⟩
        rw [ha] at h
        exact (hP.2 a).2 h
      refine ⟨⟨a, hc⟩, ?_⟩
      apply Sum.inl_injective
      apply H.cap.darts.injective
      rw [diskFlag_spec, ha]
      rfl
    · rintro ⟨a, rfl⟩
      exact ⟨a.val, diskFlag_spec H (pieceCross hP a)⟩
  rw [hs, Finset.sum_image (fun a _ b _ h => hinj h)]

theorem planCore_finite {D : S08.Filling} (H : Frame D) (P : Piece D) :
    IsFiniteMeasure (planCore H P) := by
  unfold planCore
  have : IsFiniteMeasure (∑ t : ST1.Flag (ST4.size H.cap.index),
      if ∃ a, H.cap.darts (.inl t) = .inl (.inl (P.dart a)) then
        ST1.triangleArea.map (fun p => H.place (spot H.cap t p)) else 0) := by
    refine ⟨?_⟩
    rw [Measure.finsetSum_apply]
    apply ENNReal.sum_lt_top.2
    intro t _
    split_ifs
    · exact measure_lt_top _ _
    · simp
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem planCoreAt_finite {D : S08.Filling} (H : Frame D) (l : List (Piece D)) (i : ℕ) :
    IsFiniteMeasure (planCoreAt H l i) := by
  unfold planCoreAt
  cases l[i]? with
  | none => simp only [Option.elim_none]; infer_instance
  | some P => exact planCore_finite H P

theorem integral_planCore {D : S08.Filling} (H : Frame D) {P : Piece D} (hP : DartEmbedding P)
    {f : ST3.Sphere → ℝ} (hf : Continuous f) :
    ∫ z, f z ∂planCore H P = areaUnit D.1 / 2 * ∑ a : CrossDart P.filling,
      ∫ p, f (H.place (spot H.cap (diskFlag H (pieceCross hP a)) p)) ∂ST1.triangleArea := by
  obtain ⟨C, hC⟩ := (isCompact_univ (X := ST3.Sphere)).exists_bound_of_continuousOn hf.continuousOn
  have hU : 0 ≤ areaUnit D.1 := by unfold areaUnit S03.v; positivity
  rw [planCore_eq H hP, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    integral_finsetSum_measure]
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    exact integral_map (place_continuous H _).aemeasurable hf.aestronglyMeasurable
  · intro a _
    exact Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => hC x trivial)

/-- The flag of a crossed dart in the frame of the piece and in the frame of the parent. -/
theorem sameFlag {D : S08.Filling} (H : Frame D) {P : Piece D} (hP : DartEmbedding P)
    (F : Frame P.filling) (a : CrossDart P.filling) :
    SameFlag H.cap P F.cap (diskFlag F a) (diskFlag H (pieceCross hP a)) :=
  ⟨a.val, diskFlag_spec F a, diskFlag_spec H (pieceCross hP a)⟩

theorem diskFlag_mem (hCap : CapSphere) {D : S08.Filling} (F : Frame D) (a : CrossDart D)
    (p : ST1.Triangle) : F.place (spot F.cap (diskFlag F a) p) ∈ closedDisc :=
  P493.frame_dart_side hCap F a.val ⟨_, by rw [diskFlag_cell]; exact ⟨p, rfl⟩, rfl⟩

/-- Pointwise closeness on corresponding flags compares the two cores, in their own units. -/
theorem core_compare {D : S08.Filling} (H : Frame D) {P : Piece D} (hP : DartEmbedding P)
    (F : Frame P.filling) {f g : ST3.Sphere → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hu : 0 < areaUnit P.filling.1) {η : ℝ}
    (h : ∀ a p, |f (H.place (spot H.cap (diskFlag H (pieceCross hP a)) p)) -
      g (F.place (spot F.cap (diskFlag F a) p))| ≤ η) :
    |∫ z, f z ∂planCore H P - areaUnit D.1 / areaUnit P.filling.1 *
        ∫ z, g z ∂planCore F (wholePiece P.filling)| ≤
      S03.diskVolume P.filling.2 * areaUnit D.1 * η := by
  have hU : 0 ≤ areaUnit D.1 := by unfold areaUnit S03.v; positivity
  rw [integral_planCore H hP hf, integral_planCore F (whole_dartEmbedding _) hg]
  have hi {E : S08.Filling} (K : Frame E) (t) {q : ST3.Sphere → ℝ} (hq : Continuous q) :
      Integrable (fun p => q (K.place (spot K.cap t p))) ST1.triangleArea := by
    obtain ⟨C, hC⟩ := (isCompact_univ (X := ST3.Sphere)).exists_bound_of_continuousOn hq.continuousOn
    exact Integrable.of_bound (hq.comp (place_continuous K t)).aestronglyMeasurable C
      (Eventually.of_forall fun x => hC _ trivial)
  have hs : |∑ a : CrossDart P.filling,
      (∫ p, f (H.place (spot H.cap (diskFlag H (pieceCross hP a)) p)) ∂ST1.triangleArea -
        ∫ p, g (F.place (spot F.cap (diskFlag F a) p)) ∂ST1.triangleArea)| ≤
      2 * S03.diskVolume P.filling.2 * η := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _a : CrossDart P.filling, η := by
        apply Finset.sum_le_sum
        intro a _
        rw [← integral_sub (hi H _ hf) (hi F _ hg)]
        have hh := norm_integral_le_of_norm_le_const (μ := ST1.triangleArea)
          (f := fun p => f (H.place (spot H.cap (diskFlag H (pieceCross hP a)) p)) -
            g (F.place (spot F.cap (diskFlag F a) p))) (C := η)
          (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact h a p)
        simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hh
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, crossDart_card, nsmul_eq_mul]
        push_cast
        ring
  rw [Finset.sum_sub_distrib] at hs
  have he : areaUnit D.1 / 2 * (∑ a : CrossDart P.filling,
        ∫ p, f (H.place (spot H.cap (diskFlag H (pieceCross hP a)) p)) ∂ST1.triangleArea) -
      areaUnit D.1 / areaUnit P.filling.1 * (areaUnit P.filling.1 / 2 *
        ∑ a : CrossDart P.filling, ∫ p, g (F.place (spot F.cap (diskFlag F a) p)) ∂ST1.triangleArea) =
      areaUnit D.1 / 2 * ((∑ a : CrossDart P.filling,
        ∫ p, f (H.place (spot H.cap (diskFlag H (pieceCross hP a)) p)) ∂ST1.triangleArea) -
        ∑ a : CrossDart P.filling, ∫ p, g (F.place (spot F.cap (diskFlag F a) p)) ∂ST1.triangleArea) := by
    field_simp
  change |areaUnit D.1 / 2 * _ - areaUnit D.1 / areaUnit P.filling.1 * (areaUnit P.filling.1 / 2 *
    ∑ a : CrossDart P.filling, ∫ p, g (F.place (spot F.cap (diskFlag F a) p)) ∂ST1.triangleArea)| ≤ _
  rw [he, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ areaUnit D.1 / 2 * (2 * S03.diskVolume P.filling.2 * η) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

#print axioms core_compare
end CriticalFK.P714

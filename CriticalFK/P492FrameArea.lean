import CriticalFK.P492FrameSide
import CriticalFK.P492FlagCount
import CriticalFK.P191AreaMarks

/-! Area bounds obtained by counting complete flags of embedded pieces. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48

theorem areaUnit_nonneg (k : ℕ) : 0 ≤ areaUnit k := by
  unfold areaUnit S03.v
  positivity

theorem closedDisc_closed : IsClosed closedDisc :=
  ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed

theorem frame_area_apply {D : S08.Filling} (F : Frame D) {S : Set ST3.Sphere}
    (hS : MeasurableSet S) :
    F.area S = ENNReal.ofReal (areaUnit D.1 / 2) *
      ∑ t : ST1.Flag (ST4.size F.cap.index), ST1.triangleArea
        ((fun p => F.place (spot F.cap t p)) ⁻¹' (S ∩ closedDisc)) := by
  rw [Frame.area, Measure.restrict_apply hS, Measure.smul_apply, smul_eq_mul,
    S09.placedArea, Measure.map_apply F.place.measurable (hS.inter closedDisc_closed.measurableSet),
    P84.area_apply _ (F.place.measurable (hS.inter closedDisc_closed.measurableSet))]
  change ENNReal.ofReal (2 * (ST4.size F.cap.index : ℝ) * areaUnit D.1) *
    ((4 * (ST4.size F.cap.index : ℝ≥0∞))⁻¹ * _) = _
  rw [← mul_assoc]
  congr 1
  have hn : (ST4.size F.cap.index : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ST4.size F.cap.index).pos.ne'
  have hr : (ST4.size F.cap.index : ℝ≥0∞) ≠ ⊤ := by simp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp only [ENNReal.ofReal_ofNat]
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr hn)]
  calc
    2 * (ST4.size F.cap.index : ℝ≥0∞) * ENNReal.ofReal (areaUnit D.1) *
        (4⁻¹ * (ST4.size F.cap.index : ℝ≥0∞)⁻¹) =
      (2 * 4⁻¹) * ENNReal.ofReal (areaUnit D.1) *
        ((ST4.size F.cap.index : ℝ≥0∞) * (ST4.size F.cap.index : ℝ≥0∞)⁻¹) := by ac_rfl
    _ = ENNReal.ofReal (areaUnit D.1) / 2 := by
      rw [ENNReal.mul_inv_cancel hn hr, mul_one]
      have he : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
        rw [show (4 : ℝ≥0∞) = 2 * 2 from by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      rw [he, div_eq_mul_inv, mul_comm]

theorem frame_area_lower_flags {D : S08.Filling} (F : Frame D)
    {I : Type*} [Fintype I] (f : I → ST1.Flag (ST4.size F.cap.index))
    (hf : Function.Injective f) {S : Set ST3.Sphere} (hS : MeasurableSet S)
    (h : ∀ i p, F.place (spot F.cap (f i) p) ∈ S ∩ closedDisc) :
    ENNReal.ofReal ((Fintype.card I : ℝ) * (areaUnit D.1 / 2)) ≤ F.area S := by
  rw [frame_area_apply F hS, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, mul_comm]
  apply mul_le_mul_right
  have he (i : I) : ((fun p => F.place (spot F.cap (f i) p)) ⁻¹' (S ∩ closedDisc)) = univ :=
    eq_univ_of_forall (h i)
  calc
    (Fintype.card I : ℝ≥0∞) = ∑ i : I, ST1.triangleArea
        ((fun p => F.place (spot F.cap (f i) p)) ⁻¹' (S ∩ closedDisc)) := by simp [he]
    _ ≤ _ := Finset.sum_le_sum_of_injOn f (fun _ _ _ _ h => hf h)
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => bot_le)

theorem frame_area_lower_piece (hcap : S48.CapSphere) {D : S08.Filling} (F : Frame D)
    {P : Piece D} (hP : DartEmbedding P) {S : Set ST3.Sphere} (hS : MeasurableSet S)
    (h : ∀ a, F.place '' dartCell F.cap (P.dart a) ⊆ S) :
    ENNReal.ofReal ((S03.diskVolume P.filling.2 : ℝ) * areaUnit D.1) ≤ F.area S := by
  have hh := frame_area_lower_flags F (diskFlag F ∘ pieceCross hP)
    ((diskFlag_injective F).comp (pieceCross_injective hP)) hS
    (fun a p => ?_)
  · have he : (Fintype.card (CrossDart P.filling) : ℝ) * (areaUnit D.1 / 2) =
        (S03.diskVolume P.filling.2 : ℝ) * areaUnit D.1 := by
      rw [crossDart_card]
      push_cast
      ring
    rwa [he] at hh
  · have hz : F.place (spot F.cap (diskFlag F (pieceCross hP a)) p) ∈
        F.place '' dartCell F.cap (P.dart a.val) := by
      refine ⟨_, ?_, rfl⟩
      change spot F.cap (diskFlag F (pieceCross hP a)) p ∈ dartCell F.cap (pieceCross hP a).val
      rw [diskFlag_cell F (pieceCross hP a)]
      exact mem_range_self p
    exact ⟨h a.val hz, frame_dart_closed hcap F _ hz⟩

theorem frame_area_upper {D : S08.Filling} (F : Frame D) :
    F.area univ ≤ ENNReal.ofReal (((S03.diskVolume D.2 : ℝ) + D.1) * areaUnit D.1) := by
  rw [frame_area_apply F MeasurableSet.univ]
  have hc : (Fintype.card (ST1.Flag (ST4.size F.cap.index)) : ℝ) =
      2 * ((S03.diskVolume D.2 : ℝ) + D.1) := by
    rw [P84.flag_card, cap_flag_card F]
    push_cast
    ring
  calc
    _ ≤ ENNReal.ofReal (areaUnit D.1 / 2) *
        (Fintype.card (ST1.Flag (ST4.size F.cap.index)) : ℝ≥0∞) := by
      apply mul_le_mul_right
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun (t : ST1.Flag (ST4.size F.cap.index)) _ =>
        (show ST1.triangleArea ((fun p => F.place (spot F.cap t p)) ⁻¹' (univ ∩ closedDisc)) ≤ (1 : ℝ≥0∞) from prob_le_one))
    _ = _ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (div_nonneg (areaUnit_nonneg _) (by norm_num)), hc]
      congr 1
      ring

theorem frame_area_lower_family (hcap : S48.CapSphere) {D : S08.Filling} (F : Frame D)
    {I : Type*} [Fintype I] (P : I → Piece D) (hP : ∀ i, DartEmbedding (P i))
    (hd : Pairwise fun i j => Disjoint (range (P i).dart) (range (P j).dart))
    {S : Set ST3.Sphere} (hS : MeasurableSet S)
    (h : ∀ i a, F.place '' dartCell F.cap ((P i).dart a) ⊆ S) :
    ENNReal.ofReal (∑ i, (S03.diskVolume (P i).filling.2 : ℝ) * areaUnit D.1) ≤ F.area S := by
  let f : (Σ i, CrossDart (P i).filling) → ST1.Flag (ST4.size F.cap.index) :=
    fun a => diskFlag F (pieceCross (hP a.1) a.2)
  have hf : Function.Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    have he' := congrArg Subtype.val ((diskFlag_injective F) he)
    have hij : i = j := by
      by_contra hn
      exact Set.disjoint_left.1 (hd hn) ⟨a.val, rfl⟩ ⟨b.val, he'.symm⟩
    subst j
    have hab : a = b := Subtype.ext ((hP i).1 he')
    subst b
    rfl
  have hh := frame_area_lower_flags F f hf hS (fun a p => ?_)
  · have he : (Fintype.card (Σ i, CrossDart (P i).filling) : ℝ) * (areaUnit D.1 / 2) =
        ∑ i, (S03.diskVolume (P i).filling.2 : ℝ) * areaUnit D.1 := by
      rw [Fintype.card_sigma, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [crossDart_card]
      push_cast
      ring
    rwa [he] at hh
  · have hz : F.place (spot F.cap (f a) p) ∈ F.place '' dartCell F.cap ((P a.1).dart a.2.val) := by
      refine ⟨_, ?_, rfl⟩
      change spot F.cap (diskFlag F (pieceCross (hP a.1) a.2)) p ∈
        dartCell F.cap (pieceCross (hP a.1) a.2).val
      rw [diskFlag_cell]
      exact mem_range_self p
    exact ⟨h a.1 a.2.val hz, frame_dart_closed hcap F _ hz⟩

#print axioms frame_area_lower_family
#print axioms frame_area_lower_piece
#print axioms frame_area_upper
end CriticalFK.P492

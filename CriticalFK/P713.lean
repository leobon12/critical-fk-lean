import CriticalFK.P713Darts
import CriticalFK.P493Plan
import CriticalFK.P493FrameSide
import CriticalFK.P84Labels

/-! `P493.Gap3`: exact masses of the full flags of the pieces, and the bound of the
whole area by the flags of the disk and of the ring. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P713
open S48 P493

variable {D : S08.Filling}

/-- The normalized area of one flag on the sphere. -/
def flagMass (H : Frame D) (t : ST1.Flag (ST4.size H.cap.index)) : Measure ST3.Sphere :=
  ST1.triangleArea.map (fun p => H.place (spot H.cap t p))

theorem place_measurable (H : Frame D) (t : ST1.Flag (ST4.size H.cap.index)) :
    Measurable (fun p => H.place (spot H.cap t p)) :=
  (H.place.continuous.comp (P84.inclusion_continuous _ t)).measurable

/-- The flags of a set, each with half an area unit. -/
def flagsArea (H : Frame D) (A : Finset (ST1.Flag (ST4.size H.cap.index))) :
    Measure ST3.Sphere :=
  ENNReal.ofReal (areaUnit D.1 / 2) • ∑ t ∈ A, flagMass H t

theorem flagsArea_apply (H : Frame D) (A : Finset (ST1.Flag (ST4.size H.cap.index)))
    (S : Set ST3.Sphere) :
    flagsArea H A S = ENNReal.ofReal (areaUnit D.1 / 2) * ∑ t ∈ A, flagMass H t S := by
  rw [flagsArea, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]

theorem flagsArea_univ (H : Frame D) (A : Finset (ST1.Flag (ST4.size H.cap.index)))
    {m : ℕ} (hA : A.card = 2 * m) :
    flagsArea H A univ = ENNReal.ofReal (m * areaUnit D.1) := by
  have h1 : ∀ t, flagMass H t univ = 1 := fun t => by
    rw [flagMass, Measure.map_apply (place_measurable H t) MeasurableSet.univ, preimage_univ,
      measure_univ]
  rw [flagsArea_apply, Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_const, hA, nsmul_one,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring

theorem area_eq (H : Frame D) :
    H.area = (flagsArea H Finset.univ).restrict closedDisc := by
  unfold Frame.area
  congr 1
  ext S hS
  have hN : ((ST4.size H.cap.index : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ST4.size H.cap.index).ne_zero
  have hc : ENNReal.ofReal (2 * ((ST4.size H.cap.index : ℕ) : ℝ) * areaUnit D.1) =
      ENNReal.ofReal (areaUnit D.1 / 2) * (4 * ((ST4.size H.cap.index : ℕ) : ℝ≥0∞)) := by
    rw [show (4 * ((ST4.size H.cap.index : ℕ) : ℝ≥0∞)) =
        ENNReal.ofReal (4 * ((ST4.size H.cap.index : ℕ) : ℝ)) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; norm_num,
      ← ENNReal.ofReal_mul' (by positivity)]
    congr 1; ring
  rw [Measure.smul_apply, smul_eq_mul, S09.placedArea,
    Measure.map_apply H.place.continuous.measurable hS,
    P84.area_apply _ (H.place.continuous.measurable hS), flagsArea_apply]
  change ENNReal.ofReal (2 * ((ST4.size H.cap.index : ℕ) : ℝ) * areaUnit D.1) * _ = _
  rw [hc, mul_assoc]
  congr 1
  rw [← mul_assoc]
  erw [ENNReal.mul_inv_cancel (mul_ne_zero (by norm_num) hN) (by finiteness), one_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [flagMass, Measure.map_apply (place_measurable H t) hS]
  rfl

/-- The flag belongs to a crossed dart of the disk itself. -/
def Inner (H : Frame D) (t : ST1.Flag (ST4.size H.cap.index)) : Prop :=
  ∃ a, H.cap.darts (.inl t) = .inl (.inl a)

theorem inner_outside (hCap : CapSphere) (H : Frame D) {t : ST1.Flag (ST4.size H.cap.index)}
    (ht : Inner H t) : flagMass H t closedDiscᶜ = 0 := by
  obtain ⟨a, ha⟩ := ht
  have hs : H.cap.darts.symm (.inl (.inl a)) = .inl t := by
    rw [← ha, Equiv.symm_apply_apply]
  have hc : dartCell H.cap a = range (spot H.cap t) := by
    unfold dartCell; rw [hs]
  have hd : MeasurableSet closedDisc :=
    ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.measurableSet
  rw [flagMass, Measure.map_apply (place_measurable H t) hd.compl]
  convert measure_empty (μ := ST1.triangleArea)
  refine eq_empty_of_forall_notMem fun p hp => hp ?_
  exact frame_dart_side hCap H a (mem_image_of_mem _ (hc ▸ mem_range_self p))

theorem flagsArea_le (hCap : CapSphere) (H : Frame D)
    {A : Finset (ST1.Flag (ST4.size H.cap.index))} (hA : ∀ t ∈ A, Inner H t) :
    flagsArea H A ≤ H.area := by
  have h0 : flagsArea H A closedDiscᶜ = 0 := by
    rw [flagsArea_apply, Finset.sum_eq_zero fun t ht => inner_outside hCap H (hA t ht), mul_zero]
  rw [area_eq, ← Measure.restrict_eq_self_of_ae_mem (μ := flagsArea H A) (s := closedDisc)
    (by rw [ae_iff]; exact h0)]
  refine Measure.restrict_mono le_rfl (Measure.le_iff.mpr fun S _ => ?_)
  rw [flagsArea_apply, flagsArea_apply]
  exact mul_le_mul_right (Finset.sum_le_sum_of_subset (Finset.subset_univ A)) _

/-- The flags of a piece. -/
def pieceFlags (H : Frame D) (P : Piece D) : Finset (ST1.Flag (ST4.size H.cap.index)) :=
  Finset.univ.filter fun t => ∃ a, H.cap.darts (.inl t) = .inl (.inl (P.dart a))

theorem planCore_eq (H : Frame D) (P : Piece D) :
    planCore H P = flagsArea H (pieceFlags H P) := by
  unfold planCore flagsArea pieceFlags
  rw [Finset.sum_filter]
  rfl

theorem pieceFlags_inner (H : Frame D) (P : Piece D) : ∀ t ∈ pieceFlags H P, Inner H t := by
  intro t ht
  obtain ⟨a, ha⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨_, ha⟩

theorem pieceFlags_card (H : Frame D) {P : Piece D} (hP : Good P) :
    (pieceFlags H P).card = 2 * S03.diskVolume P.filling.2 := by
  have h0 : Nat.card (pieceFlags H P : Set (ST1.Flag (ST4.size H.cap.index))) =
      (pieceFlags H P).card := by simp
  rw [← P84.crossed_card, ← h0]
  have hx := H.exact.2.2.2.1
  have hd : ∀ d : {d // S03.diskCrossed P.filling.2 d},
      ∃ t, H.cap.darts (.inl t) = .inl (.inl (P.dart d.1)) := by
    intro d
    obtain ⟨t, ht⟩ := (hx (H.cap.darts.symm (.inl (.inl (P.dart d.1))))).mpr (by
      rw [Equiv.apply_symm_apply]; exact (hP.2 d.1).mp d.2)
    exact ⟨t, by rw [← ht, Equiv.apply_symm_apply]⟩
  choose f hf using hd
  refine (Nat.card_congr (Equiv.ofBijective
    (fun d => (⟨f d, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, d.1, hf d⟩)⟩ : (pieceFlags H P : Set _))) ⟨?_, ?_⟩)).symm
  · intro d d' hdd
    have h1 : f d = f d' := congrArg Subtype.val hdd
    have h2 := (hf d).symm.trans ((congrArg (fun u => H.cap.darts (.inl u)) h1).trans (hf d'))
    exact Subtype.ext (hP.1 (Sum.inl.inj (Sum.inl.inj h2)))
  · rintro ⟨t, ht⟩
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have hc : S03.diskCrossed P.filling.2 a := by
      have := (hx (.inl t)).mp ⟨t, rfl⟩
      rw [ha] at this
      exact (hP.2 a).mpr this
    refine ⟨⟨a, hc⟩, Subtype.ext ?_⟩
    exact Sum.inl.inj (H.cap.darts.injective ((hf _).trans ha.symm))

theorem pieceFlags_disjoint (H : Frame D) {P Q : Piece D} (h : Apart P Q) :
    Disjoint (pieceFlags H P) (pieceFlags H Q) := by
  refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
  obtain ⟨a, ha⟩ := (Finset.mem_filter.mp h1).2
  obtain ⟨b, hb⟩ := (Finset.mem_filter.mp h2).2
  exact h a b (Sum.inl.inj (Sum.inl.inj (ha.symm.trans hb)))

theorem planCore_univ (H : Frame D) {P : Piece D} (hP : Good P) :
    planCore H P univ = ENNReal.ofReal (S03.diskVolume P.filling.2 * areaUnit D.1) := by
  rw [planCore_eq, flagsArea_univ H _ (pieceFlags_card H hP)]

/-- All flags: those of the disk and two at each ring link. -/
theorem flags_card_le (H : Frame D) :
    Fintype.card (ST1.Flag (ST4.size H.cap.index)) ≤ 2 * (S03.diskVolume D.2 + D.1) := by
  have hs : (Finset.univ : Finset (ST1.Flag (ST4.size H.cap.index))) ⊆
      pieceFlags H (wholePiece D) ∪ Finset.univ.filter
        fun t => ∃ y, H.cap.darts (.inl t) = .inr y := by
    intro t _
    rw [Finset.mem_union, pieceFlags, Finset.mem_filter, Finset.mem_filter]
    rcases hy : H.cap.darts (.inl t) with (a | a) | y
    · exact Or.inl ⟨Finset.mem_univ _, a, rfl⟩
    · exact Fin.elim0 a
    · exact Or.inr ⟨Finset.mem_univ _, y, rfl⟩
  have h2 : (Finset.univ.filter fun t : ST1.Flag (ST4.size H.cap.index) =>
      ∃ y, H.cap.darts (.inl t) = .inr y).card ≤ 2 * D.1 := by
    have h3 : ((Finset.univ : Finset (Fin (D.1 + 0) × Bool)).map
        ⟨_, Sum.inr_injective (α := S03.DiskDart D.2 ⊕ S03.DiskDart S03.pointDisk)⟩).card =
        2 * D.1 := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]; ring
    rw [← h3]
    refine Finset.card_le_card_of_injOn (fun t => H.cap.darts (.inl t)) ?_
      (fun t _ t' _ h => Sum.inl.inj (H.cap.darts.injective h))
    intro t ht
    obtain ⟨y, hy⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, Finset.mem_univ _, hy.symm⟩)
  have h4 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  rw [pieceFlags_card H (good_whole D), Finset.card_univ] at h4
  change _ ≤ 2 * S03.diskVolume D.2 + _ at h4
  omega

theorem area_univ_le (H : Frame D) :
    H.area univ ≤ ENNReal.ofReal ((S03.diskVolume D.2 + D.1 : ℕ) * areaUnit D.1) := by
  have h4 : (Finset.univ : Finset (ST1.Flag (ST4.size H.cap.index))).card =
      2 * (2 * (ST4.size H.cap.index : ℕ)) := by
    rw [Finset.card_univ, P84.flag_card]; ring
  have hle : 2 * (ST4.size H.cap.index : ℕ) ≤ S03.diskVolume D.2 + D.1 := by
    have := flags_card_le H
    rw [P84.flag_card] at this; omega
  rw [area_eq]
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [flagsArea_univ H _ h4, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  exact mul_le_mul_left (by exact_mod_cast hle) _

/-- The flags of the piece number `i`; none if there is no such piece. -/
def flagsAt (H : Frame D) (l : List (Piece D)) (i : ℕ) :
    Finset (ST1.Flag (ST4.size H.cap.index)) :=
  (l[i]?).elim ∅ (pieceFlags H)

theorem planCoreAt_eq (H : Frame D) (l : List (Piece D)) (i : ℕ) :
    planCoreAt H l i = flagsArea H (flagsAt H l i) := by
  unfold planCoreAt flagsAt
  cases l[i]? with
  | none => simp [flagsArea]
  | some P => exact planCore_eq H P

theorem flagsAt_disjoint (H : Frame D) {l : List (Piece D)} (hl : l.Pairwise Apart)
    {i j : ℕ} (hij : i < j) : Disjoint (flagsAt H l i) (flagsAt H l j) := by
  unfold flagsAt
  cases hi : l[i]? with
  | none => exact Finset.disjoint_empty_left _
  | some P =>
    cases hj : l[j]? with
    | none => exact Finset.disjoint_empty_right _
    | some Q =>
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      exact pieceFlags_disjoint H (List.pairwise_iff_getElem.mp hl i j h1 h2 hij)

theorem sum_cores (H : Frame D) {l : List (Piece D)} (hl : l.Pairwise Apart) (I : Finset ℕ) :
    ∑ i ∈ I, planCoreAt H l i = flagsArea H (I.biUnion (flagsAt H l)) := by
  have hd : (I : Set ℕ).PairwiseDisjoint (flagsAt H l) := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact flagsAt_disjoint H hl h
    · exact (flagsAt_disjoint H hl h).symm
  rw [Finset.sum_congr rfl fun i _ => planCoreAt_eq H l i]
  unfold flagsArea
  rw [Finset.sum_biUnion hd, Finset.smul_sum]

theorem flagsAt_inner (H : Frame D) (l : List (Piece D)) (i : ℕ) :
    ∀ t ∈ flagsAt H l i, Inner H t := by
  unfold flagsAt
  cases l[i]? with
  | none => intro t ht; exact absurd ht (Finset.notMem_empty t)
  | some P => exact pieceFlags_inner H P

theorem Gap3_of : CriticalFK.P493.Gap3 := by
  intro hCap
  refine ⟨fun D H => ⟨?_, planCore_univ H (good_whole D), area_univ_le H⟩, ?_⟩
  · rw [planCore_eq]
    exact flagsArea_le hCap H (pieceFlags_inner H _)
  · intro x b w l hx H
    obtain ⟨h1, h2⟩ := run_good hx.2.2.1 (good_whole x.1)
    refine ⟨fun I => ?_, fun i P hi => ?_⟩
    · rw [sum_cores H h2]
      refine flagsArea_le hCap H fun t ht => ?_
      obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp ht
      exact flagsAt_inner H l i t hi
    · have : planCoreAt H l i = planCore H P := by unfold planCoreAt; rw [hi]; rfl
      rw [this]
      exact planCore_univ H (h1 P (List.mem_of_getElem? hi)).1

#print axioms Gap3_of
end CriticalFK.P713

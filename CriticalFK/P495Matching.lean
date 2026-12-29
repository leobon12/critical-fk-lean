import CriticalFK.P495Pairs
import CriticalFK.P352

/-! P495: finite truncation of a disk loop matching before changing length units. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P495
open S48 ST3

theorem range_matching {I J X Y : Type*} (e : I ≃ J) (f : I → X) (g : J → Y)
    (hf : Function.Injective f) (hg : Function.Injective g) {P : X → Y → Prop}
    (h : ∀ i, P (f i) (g (e i))) :
    ∃ b : range f ≃ range g, ∀ i, P i.val (b i).val := by
  let u := Equiv.ofInjective f hf
  let v := Equiv.ofInjective g hg
  refine ⟨u.symm.trans (e.trans v), fun i => ?_⟩
  have hi : f (u.symm i) = i.val := congrArg Subtype.val (u.apply_symm_apply i)
  change P i.val (g (e (u.symm i)))
  rw [← hi]
  exact h _

theorem loopsNear_trim {D : S08.Filling} {F : Frame D} {y : LoopDisk}
    {δ ρ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (h : LoopsNear δ ∅ F y) :
    ∃ (A : Set (S09.SourceLoop (capSample F.cap))) (B : Set (Occurrence y.2)) (e : A ≃ B),
      capLoop F.cap ∉ A ∧ B.Finite ∧
      (∀ i : A, dLoop (loopOf (F.tour i.val)) (occurrenceLoop (e i).val) < δ ∧
        |(S03.bluePerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
          cutLength y.1.1 (occurrenceLoop (e i).val)| < δ ∧
        |(S03.redPerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
          cutLength y.1.1 (occurrenceLoop (e i).val)| < δ ∧
        ρ < (occurrenceLoop (e i).val).diameter) ∧
      (∀ i, i ∉ A → i ≠ capLoop F.cap → (loopOf (F.tour i)).diameter < ρ + 2 * δ) ∧
      ∀ j, j ∉ B → (occurrenceLoop j).diameter < ρ + 2 * δ := by
  obtain ⟨A, B, e, hA, he, hu, hv⟩ := h
  let T := {j : B // ρ < (occurrenceLoop j.val).diameter}
  let f : T → S09.SourceLoop (capSample F.cap) := fun j => (e.symm j.val).val
  let g : T → Occurrence y.2 := fun j => j.val.val
  have hf : Function.Injective f := fun i j hij =>
    Subtype.ext (e.symm.injective (Subtype.ext hij))
  have hg : Function.Injective g := fun i j hij => Subtype.ext (Subtype.ext hij)
  obtain ⟨b, hb⟩ := range_matching (Equiv.refl T) f g hf hg
    (P := fun i j => dLoop (loopOf (F.tour i)) (occurrenceLoop j) < δ ∧
      |(S03.bluePerimeter (ST1.representative F.cap.sample.1) i : ℝ) / D.1 -
        cutLength y.1.1 (occurrenceLoop j)| < δ ∧
      |(S03.redPerimeter (ST1.representative F.cap.sample.1) i : ℝ) / D.1 -
        cutLength y.1.1 (occurrenceLoop j)| < δ ∧ ρ < (occurrenceLoop j).diameter)
    (fun j => by
      have hj := he (e.symm j.val)
      rw [e.apply_symm_apply] at hj
      exact ⟨hj.1, hj.2.1, hj.2.2, j.property⟩)
  refine ⟨range f, range g, b, ?_, ?_, hb, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    exact hA (hj ▸ (e.symm j.val).property)
  · exact (finite_large_occurrences y.2 ρ hρ).subset (by rintro _ ⟨j, rfl⟩; exact j.property)
  · intro i hi hne
    by_cases hiA : i ∈ A
    · have hd : (occurrenceLoop (e ⟨i, hiA⟩).val).diameter ≤ ρ := by
        by_contra hn
        apply hi
        refine ⟨⟨e ⟨i, hiA⟩, lt_of_not_ge hn⟩, ?_⟩
        exact congrArg Subtype.val (e.symm_apply_apply ⟨i, hiA⟩)
      have hl := (abs_le.mp (diameter_lipschitz (loopOf (F.tour i))
        (occurrenceLoop (e ⟨i, hiA⟩).val))).2
      have he' := (he ⟨i, hiA⟩).1
      linarith
    · have hs := (hu i hiA hne).resolve_right InsideOne.empty
      linarith
  · intro j hj
    by_cases hjB : j ∈ B
    · have hd : (occurrenceLoop j).diameter ≤ ρ := by
        by_contra hn
        exact hj ⟨⟨⟨j, hjB⟩, lt_of_not_ge hn⟩, rfl⟩
      linarith
    · have hs := (hv j hjB).resolve_right InsideOne.empty
      linarith

theorem lengths_bounded_on_large (y : LoopDisk) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K > 0, ∀ j : Occurrence y.2, ρ < (occurrenceLoop j).diameter →
      |cutLength y.1.1 (occurrenceLoop j)| ≤ K := by
  obtain ⟨K, hK⟩ := ((finite_large_occurrences y.2 ρ hρ).image
    (fun j => |cutLength y.1.1 (occurrenceLoop j)|)).bddAbove
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun j hj => ?_⟩
  exact (hK (mem_image_of_mem _ hj)).trans (le_max_left _ _)

#print axioms range_matching
#print axioms loopsNear_trim
#print axioms lengths_bounded_on_large
#print axioms P352.dLoop_map_le
#print axioms P352.diameter_map_le
end CriticalFK.P495
